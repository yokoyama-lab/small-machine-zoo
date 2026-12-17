/-
  U_{9,3} の証明で使った ⟨B⟩ の定義（群の並び `encB`）が、原典の式 (4) を字義どおりに
  書き下したもの `encB_paper` と一致することの証明と、停止配置からの読み出し。

  原典（Neary–Woods 2009, p. 112, 式 (4)）:

      ⟨B⟩ = H ⟨P(e_{h−1}, a_q)⟩ V ⟨P(e_{h−1}, a_{q−1})⟩ … V ⟨P(e_{h−1}, a_1)⟩
              ⋮
            V ⟨P(e_1, a_q)⟩ V ⟨P(e_1, a_{q−1})⟩ … V ⟨P(e_1, a_1)⟩
            V² ⟨P(a_q)⟩ V² ⟨P(a_{q−1})⟩ … V² ⟨P(a_1)⟩ V³

  U_{9,3} では V = δcc、H = bccbc（Table 1）。規則の符号は Table 2・3（`encPc`）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW93

namespace UTM.NW93

open URTM URTM.KState URTM.CTSH.Sim
open Sy St

/-! ## 1. 式 (4) の字義どおりの ⟨B⟩ -/

def Vw : List Sy := [d, c, c]

/-- x₁ V x₂ V … V xₙ。 -/
def sepJoin : List (List Sy) → List Sy
  | [] => []
  | x :: xs => x ++ (xs.map (Vw ++ ·)).flatten

/-- P(e_{h−1}, a_q), P(e_{h−1}, a_{q−1}), …, P(e_1, a_1)（式 (4) の並び）。 -/
def eProds (B : BTS) : List Prod :=
  (List.range (B.h - 1)).reverse.flatMap
    (fun j' => (List.range B.q).reverse.map (fun i' => B.P (j' + 1) (i' + 1)))

/-- 式 (4) の ⟨B⟩ を字義どおりに。 -/
def encB_paper (B : BTS) : List Sy :=
  Hs ++ sepJoin ((eProds B).map (fun x => encPc B.q x.toPc)) ++
    ((List.range B.q).reverse.map (fun i' => Vw ++ Vw ++ encPc B.q (.rot (i' + 1)))).flatten ++
    Vw ++ Vw ++ Vw

theorem range_rev_flatMap {α : Type} (q : Nat) (f : Nat → α) : ∀ a,
    (List.range a).reverse.flatMap (fun j' => (List.range q).reverse.map (fun i' => f (j' * q + i'))) =
      (List.range (a * q)).reverse.map f
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, range_rev_flatMap q f a, Nat.add_mul, Nat.one_mul, List.range_add,
      List.reverse_append, List.map_append, List.map_reverse]
    simp [List.map_map, Function.comp_def]

theorem eProds_eq {B : BTS} (hq : 1 ≤ B.q) : eProds B = (List.range (NE B)).reverse.map (prodAt B) := by
  have := range_rev_flatMap B.q (prodAt B) (B.h - 1)
  rw [NE, ← this, eProds, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j' _
  apply List.map_congr_left
  intro i' hi'
  have hi : i' < B.q := by simpa using hi'
  simp [prodAt, pair_eq hq j' i' hi]

theorem flat_gsA (q : Nat) : ∀ Q, flat (gsA Q) =
    ((List.range Q).reverse.map (fun i' => Vw ++ Vw ++ encPc q (.rot (i' + 1)))).flatten
  | 0 => rfl
  | Q + 1 => by
    rw [gsA, flat_append, flat_gA (by omega) q, flat_gsA q Q, List.range_succ, List.reverse_append]
    simp [Vw]

theorem prodAt_ok {B : BTS} (hB : B.Valid) {t : Nat} (ht : t < NE B) : (prodAt B t).toPc.ok := by
  obtain ⟨hq, hh, hP⟩ := hB
  have h1 : t / B.q < B.h - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [NE] using ht)
  have h2 : t % B.q < B.q := Nat.mod_lt _ (by omega)
  exact toPc_ok (hP _ _ (by simp [pair]) (by simp [pair]; omega) ⟨by simp [pair], by simp [pair]; omega⟩)

theorem flat_gsE {B : BTS} (hB : B.Valid) : ∀ T, T ≤ NE B → flat (gsE B T) =
    ((List.range T).reverse.map (fun t => Vw ++ encPc B.q (prodAt B t).toPc)).flatten
  | 0, _ => rfl
  | T + 1, hT => by
    rw [gsE, flat_append, flat_gsE hB T (by omega), List.range_succ, List.reverse_append]
    have := flat_gV B.q (prodAt_ok hB (t := T) (by omega))
    simp only [prodAt] at this
    simp [this, Vw, prodAt]

/-- **⟨B⟩ の一致**: 証明で使った群の並びの ⟨B⟩ は、式 (4) を字義どおりに書いたものと等しい。 -/
theorem encB_paper_eq {B : BTS} (hB : B.Valid) : encB_paper B = encB B := by
  have hq := hB.1
  have hNE : 1 ≤ NE B := by
    have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by have := hB.2.1; omega) hq
    simpa [NE] using this
  obtain ⟨T, hT⟩ : ∃ T, NE B = T + 1 := ⟨NE B - 1, by omega⟩
  have hfirst : firstP B = prodAt B T := by simp [firstP, prodAt, hT]
  rw [encB_paper, encB, allG, eProds_eq hq, hT, hfirst, List.range_succ, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, List.map_cons, sepJoin, List.map_map,
    Nat.add_sub_cancel, flat_append, flat_gsE hB T (by omega), List.append_assoc]
  rw [← flat_g3 B.q (prodAt_ok hB (t := T) (by omega)), flat_gsA B.q B.q]
  simp [gTail, flat, grp, Vw, Function.comp_def, List.append_assoc] <;> rfl

/-! ## 2. 停止配置からの読み出し

  停止配置 `fin B s wf = K u5 [] (finList B s wf)` のテープ（位置 0 から右）を `finList` とする。
  停止語は wf = e_h a_i w₀（w₀ は A の記号だけ）で、テープの最後の c より右が
  b^{4i−4} δ ⟨w₀⟩ になっている。そこを δ で区切って数えれば wf が戻る（s も ⟨B⟩ も知らずに）。 -/

/-- 最後の c より右。 -/
def afterLastC (L : List Sy) : List Sy := (L.reverse.takeWhile (fun x => x != c)).reverse

/-- b の連を δ で区切って A の記号に戻す（b^{4i−1} δ ↦ a_i）。 -/
def decAs : Nat → List Sy → List BSym
  | _, [] => []
  | n, b :: L => decAs (n + 1) L
  | n, d :: L => .a ((n + 1) / 4) :: decAs 0 L
  | _, c :: _ => []

/-- 停止配置のテープから停止語を読み出す。 -/
def readout (B : BTS) (L : List Sy) : List BSym :=
  match decAs 0 (afterLastC L) with
  | .a k :: rest => .e B.h :: .a (k + 1) :: rest
  | _ => []

theorem takeWhile_app {p : Sy → Bool} : ∀ (Z : List Sy) (z : Sy) (R : List Sy),
    (∀ y ∈ Z, p y = true) → p z = false → (Z ++ z :: R).takeWhile p = Z
  | [], z, R, _, hz => by simp [List.takeWhile, hz]
  | y :: Z, z, R, hZ, hz => by
    simp only [List.cons_append, List.takeWhile, hZ y (by simp)]
    rw [takeWhile_app Z z R (fun x hx => hZ x (by simp [hx])) hz]

theorem afterLastC_eq (X Y : List Sy) (hY : BD Y) : afterLastC (X ++ c :: Y) = Y := by
  simp only [afterLastC, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append]
  rw [takeWhile_app Y.reverse c X.reverse (fun y hy => by
    have := hY y (List.mem_reverse.mp hy); cases y <;> simp_all) (by decide)]
  simp

theorem decAs_rb (L : List Sy) : ∀ k n, decAs n (rb k ++ L) = decAs (n + k) L
  | 0, n => by simp
  | k + 1, n => by
    rw [show rb (k + 1) ++ L = b :: (rb k ++ L) from rfl, decAs, decAs_rb L k (n + 1)]
    congr 1; omega

theorem decAs_enc (q : Nat) : ∀ w0 : List BSym, (∀ x ∈ w0, ∃ i, x = .a i ∧ 1 ≤ i) →
    decAs 0 (enc q w0) = w0
  | [], _ => rfl
  | x :: w0, h => by
    obtain ⟨i, rfl, hi⟩ := h x (by simp)
    rw [enc_cons, phi, List.append_assoc, decAs_rb, List.singleton_append, decAs,
      decAs_enc q w0 (fun y hy => h y (by simp [hy]))]
    congr 2; omega

/-- **読み出し**: 停止配置のテープから、停止語がそのまま戻る。 -/
theorem readout_fin {B : BTS} {s : Nat} {wf : List BSym} (hw : WF B wf) (hh : BHalt B wf) :
    readout B (finList B s wf) = wf := by
  obtain ⟨hok, h1, h2⟩ := hw
  obtain ⟨w1, rfl⟩ := hh
  match w1, hok, h1, h2 with
  | [], _, _, h2 => simp [BSym.isE] at h2
  | .e _ :: _, _, h1, _ => simp [BSym.isE] at h1
  | .a i :: w0, hok, h1, _ =>
    have hi : okA B i := hok (.a i) (by simp)
    have h0 : ∀ x ∈ w0, ¬ (BSym.isE x = true) := by
      have : w0.countP BSym.isE = 0 := by
        have := h1; simp only [List.countP_cons, BSym.isE] at this; simpa using this
      exact List.countP_eq_zero.mp this
    have hA : ∀ x ∈ w0, ∃ i, x = .a i ∧ 1 ≤ i := by
      intro x hx
      have hx' := hok x (by simp [hx])
      cases x with
      | a i' => exact ⟨i', rfl, hx'.1⟩
      | e j' => exact absurd rfl (h0 _ hx)
    have hY : BD (rb (4 * i - 4) ++ d :: enc B.q w0) :=
      BD_append.mpr ⟨BD_rb _, BD_cons.mpr ⟨by decide, BD_enc _ _⟩⟩
    simp only [finList]
    rw [show 4 * (B.h * B.q) + 3 = 4 * (B.h * B.q) + 2 + 1 from rfl, rc_succ]
    have e : [b, b, b, b, c] ++ rd (stray (firstP B)) ++ flat (allG B s) ++
        (rc (4 * (B.h * B.q) + 2) ++ [c]) ++ rb (4 * i - 4) ++ d :: enc B.q w0 =
        ([b, b, b, b, c] ++ rd (stray (firstP B)) ++ flat (allG B s) ++ rc (4 * (B.h * B.q) + 2)) ++
          c :: (rb (4 * i - 4) ++ d :: enc B.q w0) := by simp
    rw [e, readout, afterLastC_eq _ _ hY, decAs_rb, decAs.eq_3,
      decAs_enc B.q w0 hA]
    simp only [List.cons.injEq, BSym.a.injEq, and_true, true_and]
    have := hi.1; omega

/-! ## 3. 主定理（式 (4) の ⟨B⟩ と読み出しつき） -/

/-- **主定理（原典の符号化で述べたもの）**。有効な bi-tag 系 B と整形語 w について、U_{9,3} を
    式 (3)(4) の初期配置 `… c ⟨B⟩ ⟨w⟩ c …`（状態 u1、ヘッドは ⟨w⟩ の先頭）から動かすと:
    (1) B が w から n ステップで停止語 wf に達するなら、U_{9,3} は N ≥ n ステップで停止し、
        停止配置のテープ L から `readout` で wf が読み出せる。
    (2) U_{9,3} が停止するなら、B も w から停止し、停止配置のテープから停止語が読み出せる。
    (3) B が停止しない ⇔ U_{9,3} が停止しない。 -/
theorem u93_universal {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF B w) :
    init B w = K u1 (encB_paper B) (enc B.q w) ∧
    (∀ n wf, BHaltsIn B n w wf →
      ∃ N L, n ≤ N ∧ HaltsIn U93 N (init B w) (K u5 [] L) ∧ readout B L = wf) ∧
    (∀ N e, HaltsIn U93 N (init B w) e →
      ∃ n wf L, BHaltsIn B n w wf ∧ e = K u5 [] L ∧ readout B L = wf) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U93 N (init B w) e)) := by
  obtain ⟨h1, h2, h3⟩ := u93_simulates hB hw
  refine ⟨by rw [init, encB_paper_eq hB], ?_, ?_, h3⟩
  · intro n wf h
    obtain ⟨N, s, hN, hH⟩ := h1 n wf h
    exact ⟨N, finList B s wf, hN, hH, readout_fin (WF_stepN hB h.1 hw) h.2⟩
  · intro N e h
    obtain ⟨n, wf, s, hb, rfl⟩ := h2 N e h
    exact ⟨n, wf, finList B s wf, hb, rfl, readout_fin (WF_stepN hB hb.1 hw) hb.2⟩

/-! ## 4. 原典の例 2.1 -/

/-- 原典 Example 2.1 の B₁ = ({a₀, a₁}, {e₀, e₁, e₂}, e₂, P)。添字を 1 ずらして
    a₀ ↦ a 1、a₁ ↦ a 2、e₀ ↦ e 1、e₁ ↦ e 2、e₂ ↦ e 3（停止記号）。
    P = {e₀a₀ → a₁e₀, e₀a₁ → a₁e₂, e₁a₀ → a₀e₀, e₁a₁ → a₁e₂}。 -/
def B1 : BTS where
  q := 2
  h := 3
  P := fun j i => match j, i with
    | 1, 1 => .ae 2 1
    | 1, 2 => .ae 2 3
    | 2, 1 => .ae 1 1
    | _, _ => .ae 2 3

theorem B1_valid : B1.Valid := by
  refine ⟨by decide, by decide, ?_⟩
  intro j i hj1 hj2 hi
  simp only [B1, okA] at hj2 hi
  have hj : j = 1 ∨ j = 2 := by omega
  have hi' : i = 1 ∨ i = 2 := by omega
  rcases hj with rfl | rfl <;> rcases hi' with rfl | rfl <;>
    simp [B1, Prod.ok, okA, okE]

/-- 原典の計算 a₁e₀a₀ ⊢ e₀a₀a₁ ⊢ a₁a₁e₀ ⊢ a₁e₀a₁ ⊢ e₀a₁a₁ ⊢ a₁a₁e₂ ⊢ a₁e₂a₁ ⊢ e₂a₁a₁（停止）。 -/
theorem B1_run : BHaltsIn B1 7 [.a 2, .e 1, .a 1] [.e 3, .a 2, .a 2] := by
  refine ⟨?_, ⟨[.a 2, .a 2], rfl⟩⟩
  exact .cons (.rot 2 [.e 1, .a 1]) <| .cons (.prod 1 1 [.a 2] (by decide)) <|
    .cons (.rot 2 [.a 2, .e 1]) <| .cons (.rot 2 [.e 1, .a 2]) <|
    .cons (.prod 1 2 [.a 2] (by decide)) <| .cons (.rot 2 [.a 2, .e 3]) <|
    .cons (.rot 2 [.e 3, .a 2]) <| .refl _

theorem B1_wf : WF B1 [.a 2, .e 1, .a 1] := by
  refine ⟨?_, by decide, by decide⟩
  intro x hx; simp at hx
  rcases hx with rfl | rfl | rfl <;> simp [symOk, okA, okE, B1]

def ofStr (s : String) : List Sy :=
  s.toList.map fun ch => if ch = 'b' then b else if ch = 'd' then d else c

/-- Lean の ⟨B₁⟩ と ⟨w⟩ が、独立に書いた Python の符号化（tools/u93_sim.py）の出力と一致する。 -/
theorem B1_encB : encB B1 = ofStr "bccbcdccddccccccccccccccccccccccccccccccccccccccccccccccccccdccccccccccccccccdccdccddccccccccccccccccccdccccccccdccdccddccccccccccccccccccccccccccccccccccccccccccccccccccdccccccccccccccccdccdccddccccccccccccccccccdccccccccccccccccdccdccddccdccccccccccccccccdccdccddccdccccccccdccdccdcc" := by decide +kernel
theorem B1_enc : enc B1.q [.a 2, .e 1, .a 1] = ofStr "bbbbbbbdbbbbbbbbbbbd" := by decide

/-- 例 2.1 を U_{9,3} は停止で模倣し、停止配置から e₂a₁a₁ が読み出せる
    （歩数は Python の実行で 45077。Lean では N ≥ 7 だけを主張する）。 -/
theorem B1_U : ∃ N L, 7 ≤ N ∧ HaltsIn U93 N (init B1 [.a 2, .e 1, .a 1]) (K u5 [] L) ∧
    readout B1 L = [.e 3, .a 2, .a 2] :=
  (u93_universal B1_valid B1_wf).2.1 7 _ B1_run

end UTM.NW93
