/-
  Neary–Woods の U_{9,3} が任意の bi-tag 系を模倣することの一般証明（第 2 部・主定理）。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126。
  * bi-tag 系: Definition 2.2（p. 110）と Definition 2.3（計算の 1 ステップと停止）。
  * U_{9,3} の符号化: Definition 3.1 の式 (3)・(4)（p. 112）、Table 1–3 の U_{9,3} の行（pp. 112–113）。
  * U_{9,3} の表: Table 4（p. 114）。機械語レベルの補題は `NW93Core.lean`。

  主定理 `u93_simulates`: 任意の（有効な）bi-tag 系 B と任意の整形語 w について、
  U_{9,3} を式 (3) の初期配置から動かすと
  (1) B が w から停止すれば U_{9,3} も停止し、停止配置は B の停止語から明示式 `fin` で決まる、
  (2) U_{9,3} が停止すれば B も停止し、停止配置はその停止語の `fin` である、
  (3) B が停止しない ⇔ U_{9,3} が停止しない。
  また B の 1 ステップごとに U_{9,3} は表現 `rep` から表現 `rep` へ 1 ステップ以上で進む（`step_sim`）。

  bi-tag 系そのものの万能性（Lemma 2.1・2.2・Theorem 2.1: 1 テープ TM → 時計回り TM → bi-tag 系）は
  Lean の外に置く（Morita の CTSH の万能性を外に置いたのと同じ扱い）。

  仮定について（原典との差）:
  * 語の整形条件 `WF`: 原典の配置 A*(AE ∪ EA)A*（E の記号がちょうど 1 個）に加えて
    **A の記号が 2 個以上**を課す。A が 1 個の語 e_j a_i（j ≠ h）では U_{9,3} は
    符号化された語の右端の外（空白）を読んで模倣が崩れる（シミュレータで確認。docs/16）。
    Lemma 2.2 の構成で生じる語（時計回り TM のテープ = 2 個以上のマス）はこの条件を満たす。
  * `Valid`: q = |A| ≥ 1、h = |E| ≥ 2（停止記号以外の E の記号が 1 個以上）。h = 1 だと
    e_1 a_1 の索引が左の領域の群の個数とちょうど一致し、停止を検出できない。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW93Core

namespace UTM.NW93

open URTM URTM.KState URTM.CTSH.Sim
open Sy St

/-! ## 1. bi-tag 系（Neary–Woods 2009, Def. 2.2・2.3） -/

/-- bi-tag 系の記号。`a i`（i = 1..q）が A、`e j`（j = 1..h）が E。e_h が停止記号。 -/
inductive BSym where
  | a (i : Nat)
  | e (j : Nat)
  deriving DecidableEq, Repr

/-- 規則 P(e, a) の右辺: `ae k m` = a_k e_m ∈ AE、`aae v k m` = a_v a_k e_m ∈ AAE。 -/
inductive Prod where
  | ae (k m : Nat)
  | aae (v k m : Nat)
  deriving DecidableEq, Repr

def Prod.out : Prod → List BSym
  | .ae k m => [.a k, .e m]
  | .aae v k m => [.a v, .a k, .e m]

/-- bi-tag 系 (A, E, e_h, P)。A = {a_1..a_q}、E = {e_1..e_h}、停止記号 e_h。
    P(a) = a は固定（Def. 2.2）なので、P(e_j, a_i)（j < h）だけを持つ。 -/
structure BTS where
  q : Nat
  h : Nat
  P : Nat → Nat → Prod

def okA (B : BTS) (i : Nat) : Prop := 1 ≤ i ∧ i ≤ B.q
def okE (B : BTS) (j : Nat) : Prop := 1 ≤ j ∧ j ≤ B.h

def Prod.ok (B : BTS) : Prod → Prop
  | .ae k m => okA B k ∧ okE B m
  | .aae v k m => okA B v ∧ okA B k ∧ okE B m

/-- 有効な bi-tag 系: q ≥ 1、h ≥ 2、P(e_j, a_i)（1 ≤ j < h、1 ≤ i ≤ q）の右辺の記号が範囲内。 -/
def BTS.Valid (B : BTS) : Prop :=
  1 ≤ B.q ∧ 2 ≤ B.h ∧ ∀ j i, 1 ≤ j → j < B.h → okA B i → (B.P j i).ok B

/-- 計算の 1 ステップ（Def. 2.3）:
    (i) a s′ ⊢ s′ P(a) = s′ a、(ii) e a s′ ⊢ s′ P(e, a)。P は (E − {e_h}) × A 上だけで定義。 -/
inductive BStep (B : BTS) : List BSym → List BSym → Prop
  | rot (i : Nat) (s : List BSym) : BStep B (.a i :: s) (s ++ [.a i])
  | prod (j i : Nat) (s : List BSym) : j ≠ B.h → BStep B (.e j :: .a i :: s) (s ++ (B.P j i).out)

/-- 停止: 停止記号 e_h が語の左端にある（Def. 2.3）。 -/
def BHalt (B : BTS) (w : List BSym) : Prop := ∃ s, w = .e B.h :: s

inductive BStepN (B : BTS) : Nat → List BSym → List BSym → Prop
  | refl (w : List BSym) : BStepN B 0 w w
  | cons {n : Nat} {w w' w'' : List BSym} : BStep B w w' → BStepN B n w' w'' → BStepN B (n + 1) w w''

def BHaltsIn (B : BTS) (n : Nat) (w wf : List BSym) : Prop := BStepN B n w wf ∧ BHalt B wf

theorem bhalt_noStep {B : BTS} {w w' : List BSym} (hh : BHalt B w) : ¬ BStep B w w' := by
  obtain ⟨s, rfl⟩ := hh
  intro h; cases h with
  | prod _ _ _ hj => exact hj rfl

/-! ### 整形語 -/

def BSym.isE : BSym → Bool
  | .e _ => true
  | .a _ => false

def symOk (B : BTS) : BSym → Prop
  | .a i => okA B i
  | .e j => okE B j

/-- 整形語: 記号が範囲内、E の記号がちょうど 1 個、A の記号が 2 個以上。 -/
def WF (B : BTS) (w : List BSym) : Prop :=
  (∀ x ∈ w, symOk B x) ∧ w.countP BSym.isE = 1 ∧ 2 ≤ w.countP (fun x => !x.isE)

theorem BStepN_zero {B : BTS} {w w' : List BSym} : BStepN B 0 w w' ↔ w' = w :=
  ⟨fun h => by cases h; rfl, by rintro rfl; exact .refl _⟩

theorem BStepN_succ {B : BTS} {n : Nat} {w w'' : List BSym} :
    BStepN B (n + 1) w w'' ↔ ∃ w', BStep B w w' ∧ BStepN B n w' w'' :=
  ⟨fun h => by cases h; exact ⟨_, ‹_›, ‹_›⟩, fun ⟨_, h1, h2⟩ => .cons h1 h2⟩

/-- 整形条件の保存（A の記号が k 個以上。`WF` は k = 2、`BTSim.WF1` は k = 1）。 -/
theorem WFk_step {B : BTS} (hB : B.Valid) {k : Nat} {w w' : List BSym} (hs : BStep B w w')
    (hw : (∀ x ∈ w, symOk B x) ∧ w.countP BSym.isE = 1 ∧ k ≤ w.countP (fun x => !x.isE)) :
    (∀ x ∈ w', symOk B x) ∧ w'.countP BSym.isE = 1 ∧ k ≤ w'.countP (fun x => !x.isE) := by
  obtain ⟨hok, h1, h2⟩ := hw
  cases hs with
  | rot i s =>
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hok x (List.mem_cons_of_mem _ hx)
      · simp at hx; subst hx; exact hok _ (List.mem_cons_self ..)
    · simp [List.countP_append, BSym.isE] at h1 ⊢ <;> omega
    · simp [List.countP_append, BSym.isE] at h2 ⊢ <;> omega
  | prod j i s hj =>
    have hjok : okE B j := hok (.e j) (by simp)
    have hP := hB.2.2 j i hjok.1 (by have := hjok.2; omega) (hok (.a i) (by simp))
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hok x (by simp [hx])
      · generalize hpp : B.P j i = pp at hP hx
        cases pp with
        | ae k m => simp [Prod.out] at hx; rcases hx with rfl | rfl <;> simp_all [symOk, Prod.ok]
        | aae v k m => simp [Prod.out] at hx; rcases hx with rfl | rfl | rfl <;> simp_all [symOk, Prod.ok]
    · generalize B.P j i = pp
      cases pp <;> simp [List.countP_append, BSym.isE, Prod.out] at h1 ⊢ <;> omega
    · generalize B.P j i = pp
      cases pp <;> simp [List.countP_append, BSym.isE, Prod.out] at h2 ⊢ <;> omega

theorem WF_step {B : BTS} (hB : B.Valid) {w w' : List BSym} (hs : BStep B w w') (hw : WF B w) :
    WF B w' := WFk_step hB hs hw

/-- E の記号が 1 個・A の記号が 1 個以上の語で停止していなければ 1 ステップ進める。 -/
theorem progress {B : BTS} {w : List BSym} (h1 : w.countP BSym.isE = 1)
    (h2 : 1 ≤ w.countP (fun x => !x.isE)) (hh : ¬ BHalt B w) : ∃ w', BStep B w w' := by
  match w, h1, h2 with
  | [], h1, _ => simp at h1
  | .a i :: s, _, _ => exact ⟨_, .rot i s⟩
  | .e j :: [], _, h2 => simp [BSym.isE] at h2
  | .e j :: .e j' :: s, h1, _ => simp [BSym.isE] at h1
  | .e j :: .a i :: s, _, _ =>
    have hj : j ≠ B.h := fun h => hh ⟨.a i :: s, by rw [h]⟩
    exact ⟨_, .prod j i s hj⟩

/-! ## 2. 符号化（Neary–Woods 2009, Def. 3.1、Table 1–3 の U_{9,3} の行） -/

/-- 記号の符号化（Table 1）: ⟨a_i⟩ N = b^{4i−1} δ（N = δ）、⟨e_j⟩ = b^{4jq}。
    式 (3) の語 (⟨A⟩N)* ⟨A⟩N⟨E⟩ ∪ ⟨E⟩⟨A⟩N(⟨A⟩N)* は、記号ごとの符号の連結である。 -/
def phi (q : Nat) : BSym → List Sy
  | .a i => rb (4 * i - 1) ++ [d]
  | .e j => rb (4 * (j * q))

def enc (q : Nat) (w : List BSym) : List Sy := w.flatMap (phi q)

theorem enc_nil (q : Nat) : enc q [] = [] := rfl
theorem enc_cons (q : Nat) (x : BSym) (w : List BSym) : enc q (x :: w) = phi q x ++ enc q w := by
  simp [enc]
theorem enc_append (q : Nat) (w v : List BSym) : enc q (w ++ v) = enc q w ++ enc q v := by
  simp [enc]

theorem BD_enc (q : Nat) (w : List BSym) : BD (enc q w) := by
  induction w with
  | nil => exact BD_nil
  | cons x w ih =>
    rw [enc_cons]; refine BD_append.mpr ⟨?_, ih⟩
    cases x with
    | a i => exact BD_append.mpr ⟨BD_rb _, by simp [BD]⟩
    | e j => exact BD_rb _

/-- 範囲内の記号の符号は b で始まる（q ≥ 1）。 -/
theorem enc_head {B : BTS} (hq : 1 ≤ B.q) {w : List BSym} (hw : ∀ x ∈ w, symOk B x) (hne : w ≠ []) :
    ∃ rest, enc B.q w = b :: rest ∧ BD rest := by
  obtain ⟨x, w', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := hw x (List.mem_cons_self ..)
  have hB := BD_enc B.q (x :: w')
  obtain ⟨rest, hr⟩ : ∃ rest, enc B.q (x :: w') = b :: rest := by
    rw [enc_cons]
    cases x with
    | a i =>
      obtain ⟨i', hi'⟩ : ∃ i', 4 * i - 1 = i' + 1 := ⟨4 * i - 2, by simp [symOk, okA] at hx; omega⟩
      exact ⟨_, by simp only [phi, hi', List.replicate_succ, List.cons_append]; rfl⟩
    | e j =>
      have : 1 ≤ j * B.q := Nat.mul_le_mul (by simpa [symOk, okE] using hx.1) hq
      obtain ⟨t, ht⟩ : ∃ t, 4 * (j * B.q) = t + 1 := ⟨4 * (j * B.q) - 1, by omega⟩
      exact ⟨_, by simp only [phi, ht, List.replicate_succ, List.cons_append]; rfl⟩
  exact ⟨rest, hr, by rw [hr] at hB; exact (BD_cons.mp hB).2⟩

def Prod.toPc : Prod → Pc
  | .ae k m => .ae k m
  | .aae v k m => .aae v k m

theorem outPc_toPc (q : Nat) (p : Prod) : outPc q p.toPc = enc q p.out := by
  cases p <;> simp [outPc, Prod.toPc, enc, phi, Prod.out]

theorem outPc_rot (q i : Nat) : outPc q (.rot i) = enc q [.a i] := by
  simp [outPc, enc, phi]

/-! ### 左の領域 ⟨B⟩ S*（群の並びとして） -/

/-- V² ⟨P(a_i)⟩ の群（4 個）。 -/
def gA (i : Nat) : List (Nat × Nat) := [(0, 0), (0, 1), (0, 0), (4 * i - 1, 0)]

/-- V ⟨P(e, a)⟩ の群（4 個）。 -/
def gV (q : Nat) : Prod → List (Nat × Nat)
  | .ae k m => [(0, 0), (0, 1), (4 * (m * q), 0), (4 * k - 1, 0)]
  | .aae v k m => [(0, 1), (4 * (m * q), 0), (4 * k - 1, 0), (4 * v - 1, 0)]

/-- 左端の ⟨P(e_{h−1}, a_q)⟩（V が無い）の群（3 個）と、その前に余る δ の個数。 -/
def g3 (q : Nat) : Prod → List (Nat × Nat)
  | .ae k m => [(0, 1), (4 * (m * q), 0), (4 * k - 1, 0)]
  | .aae v k m => [(4 * (m * q), 0), (4 * k - 1, 0), (4 * v - 1, 0)]

def stray : Prod → Nat
  | .ae _ _ => 0
  | .aae _ _ _ => 1

/-- V³ S^s の群（3 個）。S = c²。 -/
def gTail (s : Nat) : List (Nat × Nat) := [(0, 0), (0, 0), (s, 0)]

/-- 右から t 番目（0 始まり）の P(e, a) の添字 (j, i)。式 (4) の並び
    P(e_{h−1}, a_q), …, P(e_{h−1}, a_1), …, P(e_1, a_q), …, P(e_1, a_1) を右から数える。 -/
def pair (q t : Nat) : Nat × Nat := (t / q + 1, t % q + 1)

def gsA : Nat → List (Nat × Nat)
  | 0 => []
  | i + 1 => gA (i + 1) ++ gsA i

def gsE (B : BTS) : Nat → List (Nat × Nat)
  | 0 => []
  | t + 1 => gV B.q (B.P (pair B.q t).1 (pair B.q t).2) ++ gsE B t

/-- P(e, a) の個数 (h − 1) q。 -/
def NE (B : BTS) : Nat := (B.h - 1) * B.q

/-- 左端の規則 P(e_{h−1}, a_q)。 -/
def firstP (B : BTS) : Prod := B.P (pair B.q (NE B - 1)).1 (pair B.q (NE B - 1)).2

def allG (B : BTS) (s : Nat) : List (Nat × Nat) :=
  g3 B.q (firstP B) ++ gsE B (NE B - 1) ++ gsA B.q ++ gTail s

/-- ⟨B⟩（式 (4)）。`encB_paper` との一致は下で示す。 -/
def encB (B : BTS) : List Sy := Hs ++ rd (stray (firstP B)) ++ flat (allG B 0)

/-- 初期配置・各サイクルの始めの配置（式 (3)）: 状態 u1、テープ … c c c ⟨B⟩ S^s ⟨w⟩ c c c …、
    ヘッドは ⟨w⟩ の先頭。 -/
def rep (B : BTS) (w : List BSym) (s : Nat) : Cfg St Empty Sy :=
  K u1 (encB B ++ rc (2 * s)) (enc B.q w)

theorem flat_gTail (s : Nat) : flat (gTail s) = flat (gTail 0) ++ rc (2 * s) := by
  simp [gTail, flat, grp, List.replicate_append_replicate]; omega

theorem region_eq (B : BTS) (s : Nat) :
    encB B ++ rc (2 * s) = Hs ++ rd (stray (firstP B)) ++ flat (allG B s) := by
  simp only [encB, allG, flat_append, flat_gTail s, List.append_assoc]

/-! ### 群の並びの分解 -/

theorem flat_gA {i : Nat} (hi : 1 ≤ i) (q : Nat) :
    flat (gA i) = [d, c, c, d, c, c] ++ encPc q (.rot i) := by
  simp only [flat, gA, grp, encPc, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil]
  rw [show 2 * (4 * i - 1) + 2 = 8 * i by omega]
  simp <;> rfl

theorem flat_g3 (q : Nat) {x : Prod} (hx : x.toPc.ok) :
    rd (stray x) ++ flat (g3 q x) = encPc q x.toPc := by
  have e8 : ∀ {k : Nat}, 1 ≤ k → 2 * (4 * k - 1) + 2 = 8 * k := by omega
  cases x <;> simp only [Prod.toPc, Pc.ok] at hx <;>
    simp [flat, g3, grp, encPc, stray, Prod.toPc, e8, hx, show ∀ t, 2 * (4 * t) + 2 = 8 * t + 2 by omega]
    <;> rfl

theorem flat_gV (q : Nat) {x : Prod} (hx : x.toPc.ok) :
    flat (gV q x) = [d, c, c] ++ encPc q x.toPc := by
  rw [show gV q x = (0, stray x) :: g3 q x by cases x <;> rfl, flat_cons, ← flat_g3 q hx]
  simp [grp]; rfl

theorem gsA_length : ∀ i, (gsA i).length = 4 * i
  | 0 => rfl
  | i + 1 => by simp [gsA, gA, gsA_length i]; omega

theorem gsE_length (B : BTS) : ∀ t, (gsE B t).length = 4 * t
  | 0 => rfl
  | t + 1 => by
    simp only [gsE, List.length_append, gsE_length B t]
    generalize B.P _ _ = x
    cases x <;> simp [gV] <;> omega

theorem g3_length (q : Nat) (x : Prod) : (g3 q x).length = 3 := by cases x <;> rfl

theorem gsA_split {i : Nat} (hi : 1 ≤ i) : ∀ Q, i ≤ Q → ∃ X, gsA Q = X ++ gA i ++ gsA (i - 1)
  | 0, h => by omega
  | Q + 1, h => by
    by_cases hq : i = Q + 1
    · subst hq; exact ⟨[], by simp [gsA]⟩
    · obtain ⟨X, hX⟩ := gsA_split hi Q (by omega)
      exact ⟨gA (Q + 1) ++ X, by simp [gsA, hX]⟩

def prodAt (B : BTS) (t : Nat) : Prod := B.P (pair B.q t).1 (pair B.q t).2

theorem gsE_split (B : BTS) {t : Nat} : ∀ T, t < T → ∃ X, gsE B T = X ++ gV B.q (prodAt B t) ++ gsE B t
  | 0, h => by omega
  | T + 1, h => by
    by_cases ht : t = T
    · subst ht; exact ⟨[], by simp [gsE, prodAt]⟩
    · obtain ⟨X, hX⟩ := gsE_split B (t := t) T (by omega)
      exact ⟨gV B.q (prodAt B T) ++ X, by simp [gsE, hX, prodAt]⟩

theorem pair_eq {q : Nat} (hq : 1 ≤ q) (J r : Nat) (hr : r < q) : pair q (J * q + r) = (J + 1, r + 1) := by
  have h1 : (J * q + r) / q = J := by
    rw [Nat.add_comm, Nat.add_mul_div_right r J (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (J * q + r) % q = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp [pair, h1, h2]

theorem toPc_ok {B : BTS} {x : Prod} (h : x.ok B) : x.toPc.ok := by
  cases x with
  | ae k m => exact h.1.1
  | aae v k m => exact ⟨h.1.1, h.2.1.1⟩

/-- 回転 P(a_i) の索引: 左の領域の右端 4i − 1 群。 -/
theorem region_split_A (B : BTS) {i : Nat} (hi : okA B i) (s : Nat) :
    ∃ P0, encB B ++ rc (2 * s) = P0 ++ encPc B.q (.rot i) ++ flat (gsA (i - 1) ++ gTail s) := by
  obtain ⟨X, hX⟩ := gsA_split hi.1 B.q hi.2
  refine ⟨Hs ++ rd (stray (firstP B)) ++ flat (g3 B.q (firstP B) ++ gsE B (NE B - 1) ++ X) ++
    [d, c, c, d, c, c], ?_⟩
  rw [region_eq, allG, hX]
  simp only [flat_append, flat_gA hi.1 B.q, List.append_assoc]

/-- P(e_j, a_i) の索引: 左の領域の右端 4jq + 4i − 1 群。 -/
theorem region_split_E {B : BTS} (hB : B.Valid) {J i : Nat} (hj : J + 1 < B.h) (hi : okA B i)
    (s : Nat) : ∃ P0, encB B ++ rc (2 * s) =
      P0 ++ encPc B.q (B.P (J + 1) i).toPc ++ flat (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s) := by
  obtain ⟨hq, hh, hP⟩ := hB
  have hpair : pair B.q (J * B.q + (i - 1)) = (J + 1, i) := by
    rw [pair_eq hq J (i - 1) (by have := hi.2; omega)]; congr 1; have := hi.1; omega
  have hok : (B.P (J + 1) i).toPc.ok := toPc_ok (hP (J + 1) i (by omega) hj hi)
  have hle : J * B.q + (i - 1) ≤ NE B - 1 := by
    simp only [NE]
    have e : (B.h - 1) * B.q = (B.h - 2) * B.q + B.q := by
      rw [show B.h - 1 = B.h - 2 + 1 by omega, Nat.succ_mul]
    have : J * B.q ≤ (B.h - 2) * B.q := Nat.mul_le_mul_right _ (by omega)
    have := hi.2; have := hi.1; omega
  rw [region_eq]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨X, hX⟩ := gsE_split B (NE B - 1) hlt
    refine ⟨Hs ++ rd (stray (firstP B)) ++ flat (g3 B.q (firstP B) ++ X) ++ [d, c, c], ?_⟩
    have hpa : prodAt B (J * B.q + (i - 1)) = B.P (J + 1) i := by simp [prodAt, hpair]
    rw [allG, hX, hpa]
    simp only [flat_append, flat_gV B.q hok, List.append_assoc]
  · have hf : firstP B = B.P (J + 1) i := by simp [firstP, ← heq, hpair]
    refine ⟨Hs, ?_⟩
    rw [allG, ← heq, hf]
    simp only [flat_append, List.append_assoc, ← flat_g3 B.q hok]

/-! ## 3. 1 ステップの模倣と停止 -/

theorem cycleG (q : Nat) (x : Pc) (hx : x.ok) (P0 : List Sy) (G : List (Nat × Nat)) (t : Nat)
    (hG : G.length = 2 * t + 1) {rest : List Sy} (hrest : BD rest) :
    Reach1 (K u1 (P0 ++ encPc q x ++ flat G) (rb (2 * t + 1) ++ d :: b :: rest))
      (K u1 (P0 ++ encPc q x ++ flat G ++ rc (2 * t + 2)) (b :: rest ++ outPc q x)) := by
  match G, hG with
  | g0 :: gs, hG => exact cycle q x hx P0 g0 gs t (by simp at hG; omega) hrest

/-- **1 ステップの模倣**: bi-tag 系の 1 ステップ w ⊢ w′ を、U_{9,3} は表現 `rep w s` から
    表現 `rep w′ s′` へ 1 ステップ以上で模倣する（索引・印字・復元の 1 サイクル）。 -/
theorem step_sim {B : BTS} (hB : B.Valid) {w w' : List BSym} (hs : BStep B w w') (hw : WF B w)
    (s : Nat) : ∃ s', Reach1 (rep B w s) (rep B w' s') := by
  obtain ⟨hok, h1, h2⟩ := hw
  cases hs with
  | rot i w0 =>
    have hi : okA B i := hok (.a i) (by simp)
    have hne : w0 ≠ [] := by rintro rfl; simp [BSym.isE] at h1
    obtain ⟨rest, hrest, hBD⟩ := enc_head hB.1 (fun x hx => hok x (by simp [hx])) hne
    obtain ⟨P0, hP0⟩ := region_split_A B hi s
    have hc := cycleG B.q (.rot i) hi.1 P0 (gsA (i - 1) ++ gTail s) (2 * i - 1)
      (by simp [gsA_length, gTail]; have := hi.1; omega) hBD
    refine ⟨s + (2 * i - 1) + 1, ?_⟩
    simp only [rep]
    rw [hP0, enc_cons, hrest]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
    · simp only [phi]; rw [show 4 * i - 1 = 2 * (2 * i - 1) + 1 by have := hi.1; omega]; simp
    · rw [show 2 * (s + (2 * i - 1) + 1) = 2 * s + (2 * (2 * i - 1) + 2) by omega,
        rc_add (2 * s), ← List.append_assoc, hP0, enc_append, hrest, ← outPc_rot]
  | prod j i w0 hj =>
    have hjok : okE B j := hok (.e j) (by simp)
    have hi : okA B i := hok (.a i) (by simp)
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by have := hjok.1; omega⟩
    have hJ : J + 1 < B.h := by have := hjok.2; omega
    have hne : w0 ≠ [] := by rintro rfl; simp [BSym.isE] at h2
    obtain ⟨rest, hrest, hBD⟩ := enc_head hB.1 (fun x hx => hok x (by simp [hx])) hne
    obtain ⟨P0, hP0⟩ := region_split_E hB hJ hi s
    have hPok := toPc_ok (hB.2.2 (J + 1) i (by omega) hJ hi)
    have hc := cycleG B.q (B.P (J + 1) i).toPc hPok P0
      (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s) (2 * (J * B.q + (i - 1)) + 2 * B.q + 1)
      (by simp [gsE_length, gsA_length, gTail]; have := hi.1; omega) hBD
    refine ⟨s + (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1, ?_⟩
    simp only [rep]
    rw [hP0, enc_cons, enc_cons, hrest]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
    · simp only [phi, List.append_assoc, List.singleton_append]
      rw [← List.append_assoc (rb _) (rb _), ← rb_add,
        show 4 * ((J + 1) * B.q) + (4 * i - 1) = 2 * (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; have := hi.1; omega]
    · rw [show 2 * (s + (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1) =
          2 * s + (2 * (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 2) by omega,
        rc_add (2 * s), ← List.append_assoc, hP0, enc_append, hrest, ← outPc_toPc]

theorem allG_length {B : BTS} (hB : B.Valid) (s : Nat) : (allG B s).length = 4 * (B.h * B.q) + 2 := by
  obtain ⟨hq, hh, _⟩ := hB
  simp only [allG, List.length_append, g3_length, gsE_length, gsA_length, gTail, List.length_cons,
    List.length_nil, NE]
  have e : B.h * B.q = (B.h - 1) * B.q + B.q := by
    rw [show B.h = B.h - 1 + 1 from by omega, Nat.add_mul, Nat.one_mul]; simp
  have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by omega) hq
  omega

/-- 停止配置（原典 p. 117 の「u5, bbbbc⟨P(e_{h−1}, a_q)⟩ … c^{4hq+3} b^{4i−4} δ (⟨A⟩δ)* …」）。
    停止語 e_h a_i w₀ と、それまでに溜まった c の対の数 s で決まる。 -/
def finList (B : BTS) (s : Nat) : List BSym → List Sy
  | .e _ :: .a i :: w0 =>
    [b, b, b, b, c] ++ rd (stray (firstP B)) ++ flat (allG B s) ++
      rc (4 * (B.h * B.q) + 3) ++ rb (4 * i - 4) ++ d :: enc B.q w0
  | _ => [b]

def fin (B : BTS) (s : Nat) (w : List BSym) : Cfg St Empty Sy := K u5 [] (finList B s w)

theorem fin_halted (B : BTS) (s : Nat) (w : List BSym) : Halted U93 (fin B s w) := by
  unfold fin finList; split <;> exact halted_u5 _

/-- **停止の模倣**: 停止語（左端が e_h）の表現から、U_{9,3} は 1 ステップ以上で停止配置 `fin` に達する。 -/
theorem halt_sim {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF B w) (hh : BHalt B w) (s : Nat) :
    Reach1 (rep B w s) (fin B s w) := by
  obtain ⟨hok, h1, h2⟩ := hw
  obtain ⟨w1, rfl⟩ := hh
  match w1, hok, h1, h2 with
  | [], _, _, h2 => simp [BSym.isE] at h2
  | .e _ :: _, _, h1, _ => simp [BSym.isE] at h1
  | .a i :: w0, hok, _, _ =>
    have hi : okA B i := hok (.a i) (by simp)
    have hc := haltcyc (stray (firstP B)) (allG B s) (4 * i - 4) (enc B.q w0)
    rw [allG_length hB] at hc
    simp only [rep, fin, finList]
    rw [region_eq]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq (by simp)))
    rw [enc_cons, enc_cons]
    simp only [phi, List.append_assoc, List.singleton_append]
    rw [← List.append_assoc (rb _) (rb _), ← rb_add,
      show 4 * (B.h * B.q) + (4 * i - 1) = 4 * i - 4 + (4 * (B.h * B.q) + 2) + 1 by
        have := hi.1; omega]

/-! ## 4. 主定理 -/

theorem WF_stepN {B : BTS} (hB : B.Valid) {n : Nat} {w w' : List BSym} (h : BStepN B n w w')
    (hw : WF B w) : WF B w' := by
  induction h with
  | refl => exact hw
  | cons h₁ _ ih => exact ih (WF_step hB h₁ hw)

/-- 式 (3) の初期配置（S* は空）: … c c c ⟨B⟩ ⟨w⟩ c c c …、状態 u1、ヘッドは ⟨w⟩ の先頭。 -/
def init (B : BTS) (w : List BSym) : Cfg St Empty Sy := K u1 (encB B) (enc B.q w)

theorem init_eq (B : BTS) (w : List BSym) : init B w = rep B w 0 := by simp [init, rep]

/-- **主定理**（U_{9,3} は任意の bi-tag 系を模倣する）。有効な bi-tag 系 B と整形語 w について:
    (1) B が w から n ステップで停止語 wf に達すれば、U_{9,3} は初期配置から N ≥ n ステップで
        停止し、停止配置は `fin B s wf`（wf を読み出せる明示式）である。
    (2) U_{9,3} が初期配置から停止すれば、B も w から停止し、停止配置はその停止語の `fin` である。
    (3) B が w から停止しない ⇔ U_{9,3} が初期配置から停止しない。 -/
theorem u93_simulates {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF B w) :
    (∀ n wf, BHaltsIn B n w wf → ∃ N s, n ≤ N ∧ HaltsIn U93 N (init B w) (fin B s wf)) ∧
    (∀ N e, HaltsIn U93 N (init B w) e → ∃ n wf s, BHaltsIn B n w wf ∧ e = fin B s wf) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U93 N (init B w) e)) := by
  rw [init_eq]
  obtain ⟨h1, h2, h3⟩ := Tape.simulates (S := BStep B) (SN := BStepN B) (H := BHalt B) (WF B)
    (fun w c => ∃ s, c = rep B w s) (fun wf e => ∃ s, e = fin B s wf)
    (fun _ _ => BStepN_zero) (fun _ _ _ => BStepN_succ) U93_det (fun _ _ h hw => WF_step hB h hw)
    (fun _ hw hh => progress hw.2.1 (by have := hw.2.2; omega) hh)
    (by rintro w w' c hw hs ⟨s, rfl⟩; obtain ⟨s', h⟩ := step_sim hB hs hw s; exact ⟨_, h, s', rfl⟩)
    (by rintro w c hw hh ⟨s, rfl⟩; exact ⟨_, halt_sim hB hw hh s, fin_halted B s w, s, rfl⟩)
    hw ⟨0, rfl⟩
  refine ⟨fun n wf hf => ?_, fun N e he => ?_, h3⟩
  · obtain ⟨N, _, hN, he, s, rfl⟩ := h1 n wf hf; exact ⟨N, s, hN, he⟩
  · obtain ⟨n, wf, hf, s, rfl⟩ := h2 N e he; exact ⟨n, wf, s, hf, rfl⟩

end UTM.NW93
