/-
  Kudlek–Rogozhin の UTM(3,9) が任意の 2-tag 系を模倣すること（主定理）。

  出典: M. Kudlek and Yu. Rogozhin, "A Universal Turing Machine with 3 States and 9 Symbols",
  DLT 2001, LNCS 2295 (2002) 311–318。§2（2-tag 系と符号化の一般形）、§3（UTM(3,9) の符号化と表）。

  2-tag 系（原典 §2 の Definition、μ = 2）: 記号 a_1 … a_{n+1}（ここでは自然数 1 … n+1）、
  規則 a_i → α_i（1 ≤ i ≤ n）、a_{n+1} が停止記号。1 ステップで先頭の 2 記号を消し、
  先頭が a_i なら末尾に α_i を足す。|β| < 2 または先頭が a_{n+1} で停止。
  原典（Minsky に従う）の前提: 規則の右辺は空でない。計算は先頭が停止記号のときにだけ止まる
  （= 到達する語の長さはつねに 2 以上）。後者はここでは仮定 `hlen` として明示する。

  2-tag 系が万能であること（Cocke–Minsky）はこの形式化の外にある。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.KR39Core

namespace UTM.KR39

open URTM URTM.KState URTM.CTSH.Sim
open Sy St Ab

/-! ## 1. 2-tag 系 -/

/-- 2-tag 系。`prods` = [α_1, …, α_n]（記号は 1 … n+1 の自然数、n+1 が停止記号）。 -/
structure Tag where
  prods : List (List Nat)

namespace Tag

def n (T : Tag) : Nat := T.prods.length

/-- 規則 a_i → α_i の右辺（1 ≤ i ≤ n）。 -/
def prod (T : Tag) (i : Nat) : List Nat := T.prods.getD (i - 1) []

def symOk (T : Tag) (x : Nat) : Prop := 1 ≤ x ∧ x ≤ T.n + 1

/-- 有効: 右辺は空でなく（原典 §2 の性質 2）、記号は範囲内。 -/
def Valid (T : Tag) : Prop := ∀ i, 1 ≤ i → i ≤ T.n → T.prod i ≠ [] ∧ ∀ x ∈ T.prod i, T.symOk x

def WordOk (T : Tag) (w : List Nat) : Prop := ∀ x ∈ w, T.symOk x

/-- 1 ステップ: 先頭 a_i（i ≤ n）の 2 記号を消し、末尾に α_i を足す。 -/
inductive Step (T : Tag) : List Nat → List Nat → Prop
  | mk (a b : Nat) (s : List Nat) : 1 ≤ a → a ≤ T.n → Step T (a :: b :: s) (s ++ T.prod a)

inductive StepN (T : Tag) : Nat → List Nat → List Nat → Prop
  | refl (w : List Nat) : StepN T 0 w w
  | cons {m : Nat} {w w' w'' : List Nat} : Step T w w' → StepN T m w' w'' → StepN T (m + 1) w w''

/-- 停止（原典 §2）: 語の長さが 2 未満か、先頭が停止記号 a_{n+1}。 -/
def Halt (T : Tag) (w : List Nat) : Prop := w.length < 2 ∨ w.head? = some (T.n + 1)

def HaltsIn (T : Tag) (m : Nat) (w wf : List Nat) : Prop := T.StepN m w wf ∧ T.Halt wf

theorem halt_noStep {T : Tag} {w w' : List Nat} (hh : T.Halt w) : ¬ T.Step w w' := by
  intro h; cases h with
  | mk a b s _ ha =>
    rcases hh with h | h
    · simp at h; omega
    · simp at h; omega

theorem StepN.trans {T : Tag} {m k : Nat} {a b c : List Nat} (h₁ : T.StepN m a b) (h₂ : T.StepN k b c) :
    T.StepN (m + k) a c := by
  induction h₁ with
  | refl => simpa using h₂
  | cons h _ ih =>
    have := StepN.cons h (ih h₂)
    rwa [show ∀ x y : Nat, x + 1 + y = x + y + 1 from fun x y => by omega]

theorem WordOk_step {T : Tag} (hT : T.Valid) {w w' : List Nat} (hs : T.Step w w') (hw : T.WordOk w) :
    T.WordOk w' := by
  cases hs with
  | mk a b s h1 h2 =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hw x (by simp [hx])
    · exact (hT a h1 h2).2 x hx

theorem StepN_zero {T : Tag} {w w' : List Nat} : T.StepN 0 w w' ↔ w' = w :=
  ⟨fun h => by cases h; rfl, by rintro rfl; exact .refl _⟩

theorem StepN_succ {T : Tag} {m : Nat} {w w'' : List Nat} :
    T.StepN (m + 1) w w'' ↔ ∃ w', T.Step w w' ∧ T.StepN m w' w'' :=
  ⟨fun h => by cases h; exact ⟨_, ‹_›, ‹_›⟩, fun ⟨_, h1, h2⟩ => .cons h1 h2⟩

/-- 長さ 2 以上の停止語は停止記号で始まる。 -/
theorem halt_cons {T : Tag} {w : List Nat} (hh : T.Halt w) (hl : 2 ≤ w.length) :
    ∃ s rest, w = (T.n + 1) :: s :: rest := by
  match w, hl with
  | x :: s :: rest, _ =>
    rcases hh with h | h
    · simp at h; omega
    · exact ⟨s, rest, by simpa using h⟩

/-- 止まっていない整形語は 1 ステップ進む。 -/
theorem progress {T : Tag} {w : List Nat} (hw : T.WordOk w) (hh : ¬ T.Halt w) : ∃ w', T.Step w w' := by
  match w, hw, hh with
  | [], _, hh => exact absurd (Or.inl (by simp)) hh
  | [_], _, hh => exact absurd (Or.inl (by simp)) hh
  | x :: y :: z, hw, hh =>
    have ha := hw x (by simp)
    have hne : x ≠ T.n + 1 := fun h => hh (Or.inr (by simp [h]))
    exact ⟨_, .mk x y z ha.1 (by have := ha.2; omega)⟩

/-! ## 2. 符号化（原典 §3） -/

/-- N_1 = 1、N_{k+1} = N_k + 2 m_k + 2（m_k = |α_k|）。 -/
def Nv (T : Tag) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => Nv T (k + 1) + 2 * (T.prod (k + 1)).length + 2

theorem Nv_succ (T : Tag) (k : Nat) (hk : 1 ≤ k) : Nv T (k + 1) = Nv T k + 2 * (T.prod k).length + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem Nv_pos (T : Tag) : ∀ k, 1 ≤ k → 1 ≤ Nv T k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [Nv]
  | k + 2, _ => by simp only [Nv]; omega

theorem Nv_lt (T : Tag) {a b : Nat} (ha : 1 ≤ a) (hab : a < b) : Nv T a < Nv T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nv_succ T b (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · have := ih h; omega
    · subst h; omega

/-- P_i（原典 §3）: b 1 b b b 1^{N_{i m_i}} b b 1^{N_{i m_i − 1}} … b b 1^{N_{i 1}}（抽象的な文字で）。 -/
def Pab (T : Tag) (i : Nat) : List Ab := [xb, x1, xb] ++ flat2 ((T.prod i).reverse.map (Nv T))

/-- P_i P_{i−1} … P_1 P_0（P_0 = b）。 -/
def Pdown (T : Tag) : Nat → List Ab
  | 0 => [xb]
  | i + 1 => Pab T (i + 1) ++ Pdown T i

/-- テープの左の符号 P_{n+1} P_n … P_1 P_0（P_{n+1} = →1 b）。 -/
def encP (T : Tag) : List Sy := [R1, b] ++ (Pdown T T.n).map pA

/-- 語 β = a_r a_s … a_w の符号 S = c 1^{N_r} c 1^{N_s} … c 1^{N_w}。 -/
def encS (T : Tag) (w : List Nat) : List Sy := (SwN (w.map (Nv T))).map pA

/-- 初期配置（原典 §4 の例の第 1 の形）: … P_{n+1} P_n … P_1 P_0 q3 S E …。
    状態 q3 のヘッドが S の最初の c を読む。終端の印 E は c または →c（§4 の例は両方の形を書く）。 -/
def initE (T : Tag) (w : List Nat) (E : Sy) : Cfg St Empty Sy := K q3 (encP T) (encS T w ++ [E])

/-- 初期配置（終端の印 c）。 -/
def init (T : Tag) (w : List Nat) : Cfg St Empty Sy := initE T w c

/-- サイクルの境目の配置: 左の符号の右に 1^k（読み終えた記号の跡）。 -/
def Cyc (T : Tag) (k : Nat) (w : List Nat) (E : Sy) : Cfg St Empty Sy :=
  K q3 (encP T ++ s1 k) (encS T w ++ [E])

theorem initE_eq (T : Tag) (w : List Nat) (E : Sy) : initE T w E = Cyc T 0 w E := by
  simp [initE, Cyc]

/-! ### P の領域を塊に分ける -/

/-- P_i の塊（テープの順）: b1 · b · (b · b1^N)… 。 -/
def chunksP (T : Tag) (i : Nat) : List Nat :=
  [1, 0] ++ ((T.prod i).reverse.map (Nv T)).flatMap (fun m => [0, m])

def chunksDown (T : Tag) : Nat → List Nat
  | 0 => [0]
  | i + 1 => chunksP T (i + 1) ++ chunksDown T i

theorem flat_flatMap (ms : List Nat) : flat (ms.flatMap (fun m => [0, m])) = flat2 ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, flat_append, ih]
    simp [flat, flat2, chk, G]

theorem flat_chunksP (T : Tag) (i : Nat) : flat (chunksP T i) = Pab T i := by
  simp only [chunksP, flat_append, flat_flatMap, Pab]
  simp [flat, chk]

theorem flat_chunksDown (T : Tag) : ∀ i, flat (chunksDown T i) = Pdown T i
  | 0 => by simp [chunksDown, Pdown, flat, chk]
  | i + 1 => by simp only [chunksDown, Pdown, flat_append, flat_chunksP, flat_chunksDown T i]

theorem length_chunksDown (T : Tag) : ∀ i, (chunksDown T i).length = Nv T (i + 1)
  | 0 => by simp [chunksDown, Nv]
  | i + 1 => by
    rw [Nv_succ T (i + 1) (by omega), ← length_chunksDown T i]
    simp [chunksDown, chunksP, List.length_flatMap]
    have : ∀ l : List Nat, (l.map (fun _ => 2)).sum = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ l ih => simp [ih]; omega
    simp only [Function.comp_def, this] at *
    omega

theorem chunksDown_ne (T : Tag) : ∀ i, chunksDown T i ≠ []
  | 0 => by simp [chunksDown]
  | i + 1 => by simp [chunksDown, chunksP]

/-- P_n … P_0 は P_n … P_{r+1} · P_r · P_{r−1} … P_0 に分かれる。 -/
theorem Pdown_split (T : Tag) {r : Nat} : ∀ m, r ≤ m → ∃ U, Pdown T m = U ++ Pdown T r
  | m, h => by
    induction m with
    | zero => exact ⟨[], by have : r = 0 := by omega
                            subst this; rfl⟩
    | succ m ih =>
      rcases Nat.lt_or_ge m r with h' | h'
      · have : r = m + 1 := by omega
        subst this; exact ⟨[], rfl⟩
      · obtain ⟨U, hU⟩ := ih h'
        exact ⟨Pab T (m + 1) ++ U, by simp [Pdown, hU]⟩

/-! ## 3. 1 ステップの模倣 -/

theorem encS_cons2 (T : Tag) (r s : Nat) (rest : List Nat) :
    encS T (r :: s :: rest) = (SwN (Nv T r :: Nv T s :: rest.map (Nv T))).map pA := by
  simp [encS]

/-- 2-tag 系の 1 ステップ a_r a_s β ⊢ β α_r（1 ≤ r ≤ n）を、UTM(3,9) は 1 サイクル（1 ステップ以上）で
    模倣する。サイクル後、R の領域は N_r + N_s + 2 個伸び、終端の印は →c。 -/
theorem step_sim_cons {T : Tag} (hT : T.Valid) {r s : Nat} (rest : List Nat) (h1 : 1 ≤ r) (h2 : r ≤ T.n)
    (k : Nat) {E : Sy} (hE : E = c ∨ E = Rc) :
    Reach1 (Cyc T k (r :: s :: rest) E) (Cyc T (k + Nv T r + Nv T s + 2) (rest ++ T.prod r) Rc) := by
    obtain ⟨hne, hok⟩ := hT r h1 h2
    -- テープの左: [→1, b] ++ U ++ P_r ++ P_{r−1} … P_0
    obtain ⟨U, hU⟩ := Pdown_split T T.n h2
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    -- 塊（右から並べる）
    have hcd := chunksDown_ne T j
    obtain ⟨t, ts, hts⟩ : ∃ t ts, (chunksDown T j).reverse = t :: ts := by
      cases h : (chunksDown T j).reverse with
      | nil => simp at h; exact absurd h hcd
      | cons t ts => exact ⟨t, ts, rfl⟩
    have hZ : flat (t :: ts).reverse = Pdown T j := by
      rw [← hts, List.reverse_reverse, flat_chunksDown]
    have hlen : (t :: ts).length = Nv T (j + 1) := by
      rw [← hts, List.length_reverse, length_chunksDown]
    obtain ⟨n0, ns, hns⟩ : ∃ n0 ns, (T.prod (j + 1)).map (Nv T) = n0 :: ns := by
      cases h : T.prod (j + 1) with
      | nil => exact absurd h hne
      | cons x xs => exact ⟨_, _, rfl⟩
    have hpos : ∀ m ∈ n0 :: ns, 1 ≤ m := by
      rw [← hns]; intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      exact Nv_pos T x (hok x hx).1
    have hc := cycle ([R1, b] ++ U.map pA) n0 ns hpos t ts k (Nv T s)
      (rest.map (Nv T)) E hE
    rw [← hlen]
    have eL : encP T = [R1, b] ++ U.map pA ++ [b, Sy.one, b] ++ (flat2 (n0 :: ns).reverse).map pA ++
        (flat (t :: ts).reverse).map pA := by
      rw [encP, hU, hZ, ← hns]
      simp [Pdown, Pab, pA, List.map_reverse]
    have e1 : Cyc T k ((j + 1) :: s :: rest) E = K q3 ([R1, b] ++ U.map pA ++ [b, Sy.one, b] ++
        (flat2 (n0 :: ns).reverse).map pA ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        ((SwN ((t :: ts).length :: Nv T s :: rest.map (Nv T))).map pA ++ [E]) := by
      rw [Cyc, eL, encS_cons2, hlen]
    have e2 : Cyc T (k + (t :: ts).length + Nv T s + 2) (rest ++ T.prod (j + 1)) Rc =
        K q3 ([R1, b] ++ U.map pA ++ [b, Sy.one, b] ++
        (flat2 (n0 :: ns).reverse).map pA ++ (flat (t :: ts).reverse).map pA ++
          s1 (k + (t :: ts).length + Nv T s + 2))
        ((SwN (rest.map (Nv T) ++ n0 :: ns)).map pA ++ [Rc]) := by
      rw [Cyc, eL, encS, List.map_append, hns]
    rw [e1, e2]; exact hc

/-- 2-tag 系の 1 ステップを、UTM(3,9) は 1 サイクル（1 ステップ以上）で模倣する。 -/
theorem step_sim {T : Tag} (hT : T.Valid) {w w' : List Nat} (hs : T.Step w w') (k : Nat) {E : Sy}
    (hE : E = c ∨ E = Rc) :
    ∃ k', Reach1 (Cyc T k w E) (Cyc T k' w' Rc) := by
  cases hs with
  | mk r s rest h1 h2 => exact ⟨_, step_sim_cons hT rest h1 h2 k hE⟩

/-! ## 4. 停止記号のサイクルと読み出し -/

/-- 停止配置のテープ（ヘッドから右）。 -/
def haltTape (T : Tag) (k : Nat) (s : Nat) (rest : List Nat) (E : Sy) : List Sy :=
  R1 :: Rb :: ((Pdown T T.n ++ ones (k + 1 + Nv T (T.n + 1))).map pC ++
    R1 :: (s1 (Nv T s) ++ (SwN (rest.map (Nv T))).map pA ++ [E]))

/-- 先頭が停止記号 a_{n+1} の語: UTM(3,9) は 1 サイクルで停止配置に達する。 -/
theorem halt_sim (T : Tag) (s : Nat) (rest : List Nat) (k : Nat) (E : Sy) :
    Reach1 (Cyc T k ((T.n + 1) :: s :: rest) E) (K q3 [] (haltTape T k s rest E)) := by
  have hcd := chunksDown_ne T T.n
  obtain ⟨t, ts, hts⟩ : ∃ t ts, (chunksDown T T.n).reverse = t :: ts := by
    cases h : (chunksDown T T.n).reverse with
    | nil => simp at h; exact absurd h hcd
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hZ : flat (t :: ts).reverse = Pdown T T.n := by
    rw [← hts, List.reverse_reverse, flat_chunksDown]
  have hlen : (t :: ts).length = Nv T (T.n + 1) := by
    rw [← hts, List.length_reverse, length_chunksDown]
  have h := haltcyc t ts k (Nv T s) (rest.map (Nv T)) E
  rw [hZ, hlen] at h
  have e1 : Cyc T k ((T.n + 1) :: s :: rest) E = K q3 ([R1, b] ++ (Pdown T T.n).map pA ++ s1 k)
      ((SwN (Nv T (T.n + 1) :: Nv T s :: rest.map (Nv T))).map pA ++ [E]) := by
    rw [Cyc, encP, encS_cons2]
  rw [e1]; exact h

/-- 読み出しの補助: 1 の連をその個数に、区切り（1 以外）ごとに数を 1 つ出す。 -/
def rd : List Sy → Nat → List Nat
  | [], _ => []
  | Sy.one :: t, k => rd t (k + 1)
  | _ :: t, k => k :: rd t 0

/-- N 値から記号を探す（上から）。 -/
def decAux (T : Tag) (N : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if Nv T (i + 1) = N then i + 1 else decAux T N i

def dec (T : Tag) (N : Nat) : Nat := decAux T N (T.n + 1)

/-- 停止配置のテープ（ヘッドから右の列 L）から語を読む。テープだけを見る:
    最初の 1 より左（→1, →b だけの領域）を捨て、残りの 1 の連の長さを区切りごとに記号に戻す。
    先頭の停止記号 a_{n+1} を前に付ける。 -/
def readout (T : Tag) (L : List Sy) : List Nat :=
  (T.n + 1) :: (rd (L.dropWhile (fun x => x != Sy.one)) 0).map (dec T)

theorem rd_s1 (m : Nat) (X : List Sy) (k : Nat) : rd (s1 m ++ X) k = rd X (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, rd]; rw [ih]; congr 1; omega

theorem rd_SwN {E : Sy} (hE : E = c ∨ E = Rc) :
    ∀ (ms : List Nat) (m0 : Nat), rd ((SwN ms).map pA ++ [E]) m0 = m0 :: ms := by
  intro ms
  induction ms with
  | nil => intro m0; rcases hE with rfl | rfl <;> rfl
  | cons m ms ih =>
    intro m0
    simp only [SwN_cons, List.map_cons, List.map_append, map_pA_ones, pA, List.cons_append,
      List.append_assoc, rd]
    rw [rd_s1, ih]; simp

theorem dropWhile_append_all {p : Sy → Bool} {X : List Sy} (h : ∀ x ∈ X, p x = true) (Y : List Sy) :
    (X ++ Y).dropWhile p = Y.dropWhile p := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [List.cons_append, List.dropWhile_cons, h x (List.mem_cons_self ..), if_true]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem decAux_Nv (T : Tag) {x : Nat} (hx : 1 ≤ x) : ∀ m, x ≤ m → decAux T (Nv T x) m = x := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [decAux]
    rcases Nat.lt_or_ge x (m + 1) with h | h
    · have hne : Nv T (m + 1) ≠ Nv T x := Nat.ne_of_gt (Nv_lt T hx h)
      rw [if_neg hne]; exact ih (by omega)
    · have : x = m + 1 := by omega
      subst this; simp

theorem dec_Nv (T : Tag) {x : Nat} (hx : T.symOk x) : dec T (Nv T x) = x :=
  decAux_Nv T hx.1 _ hx.2

theorem readout_halt (T : Tag) {s : Nat} {rest : List Nat} (hw : T.WordOk (s :: rest)) (k : Nat)
    {E : Sy} (hE : E = c ∨ E = Rc) :
    readout T (haltTape T k s rest E) = (T.n + 1) :: s :: rest := by
  have hs := hw s (by simp)
  have hN : 1 ≤ Nv T s := Nv_pos T s hs.1
  obtain ⟨N', hN'⟩ : ∃ N', Nv T s = N' + 1 := ⟨Nv T s - 1, by omega⟩
  simp only [readout, haltTape]
  have hC : ∀ x ∈ R1 :: Rb :: ((Pdown T T.n ++ ones (k + 1 + Nv T (T.n + 1))).map pC ++ [R1]),
      (fun x => x != Sy.one) x = true := by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨a, _, rfl⟩ | rfl
    · rfl
    · rfl
    · cases a <;> rfl
    · rfl
  have := dropWhile_append_all hC (s1 (Nv T s) ++ (SwN (rest.map (Nv T))).map pA ++ [E])
  simp only [List.cons_append, List.append_assoc, List.nil_append] at this ⊢
  rw [this, hN']
  simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
  rw [show Sy.one :: (s1 N' ++ ((SwN (rest.map (Nv T))).map pA ++ [E])) =
    s1 (N' + 1) ++ ((SwN (rest.map (Nv T))).map pA ++ [E]) by simp [List.replicate_succ]]
  rw [rd_s1, rd_SwN hE, Nat.zero_add, ← hN']
  simp only [List.map_cons, List.map_map, dec_Nv T hs, List.cons.injEq, true_and]
  have : ∀ l : List Nat, (∀ x ∈ l, T.symOk x) → l.map (dec T ∘ Nv T) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y l ih =>
      simp only [List.map_cons, Function.comp_apply, dec_Nv T (hl y (by simp))]
      rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
  exact this rest (fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-! ## 5. 主定理 -/

/-- **主定理**（Kudlek–Rogozhin の UTM(3,9) は任意の 2-tag 系を模倣する）。
    有効な 2-tag 系 T（右辺は空でなく記号は範囲内）と、記号が範囲内の語 w で、到達する語の長さが
    つねに 2 以上（原典 §2 の前提: 計算は先頭が停止記号のときにだけ止まる）なら、
    (1) T が m ステップで停止語 wf に達するとき、UTM(3,9) は初期配置 initE T w E から m ステップ以上で停止し、
        停止配置のテープから wf を読み出せる。
    (2) UTM(3,9) が停止するなら、T も停止し、停止配置は (1) のもの（読み出すと T の停止語）。
    (3) T が停止しないことと UTM(3,9) が停止しないことは同値。
    終端の印 E は c でも →c でもよい（原典 §4 の例は両方の形を書く）。 -/
theorem kr39_universal {T : Tag} (hT : T.Valid) {w : List Nat} (hw : T.WordOk w)
    (hlen : ∀ m w', T.StepN m w w' → 2 ≤ w'.length) {E : Sy} (hE : E = c ∨ E = Rc) :
    (∀ m wf, T.HaltsIn m w wf →
      ∃ N L, m ≤ N ∧ URTM.KState.HaltsIn U39 N (initE T w E) (K q3 [] L) ∧ readout T L = wf) ∧
    (∀ N e, URTM.KState.HaltsIn U39 N (initE T w E) e →
      ∃ m wf L, T.HaltsIn m w wf ∧ e = K q3 [] L ∧ readout T L = wf) ∧
    ((∀ m wf, ¬ T.HaltsIn m w wf) ↔ (∀ N e, ¬ URTM.KState.HaltsIn U39 N (initE T w E) e)) := by
  rw [initE_eq]
  refine Tape.simulates_out (S := T.Step) (SN := T.StepN) (H := T.Halt)
    (fun w => T.WordOk w ∧ ∀ m w', T.StepN m w w' → 2 ≤ w'.length)
    (fun w x => ∃ k E, (E = c ∨ E = Rc) ∧ x = Cyc T k w E) (K q3 []) (fun L wf => readout T L = wf)
    (fun _ _ => StepN_zero) (fun _ _ _ => StepN_succ) U39_det
    (fun _ _ hs hw => ⟨WordOk_step hT hs hw.1, fun m w' h => hw.2 (m + 1) w' (.cons hs h)⟩)
    (fun _ hw hh => progress hw.1 hh) ?_ ?_ ⟨hw, hlen⟩ ⟨0, E, hE, rfl⟩
  · rintro w w' _ ⟨hw, _⟩ hs ⟨k, E, hE, rfl⟩
    obtain ⟨k', h⟩ := step_sim hT hs k hE
    exact ⟨_, h, k', Rc, .inr rfl, rfl⟩
  · rintro wf _ ⟨hwf, hl⟩ hh ⟨k, E, hE, rfl⟩
    obtain ⟨s, rest, rfl⟩ := halt_cons hh (hl 0 _ (.refl _))
    exact ⟨_, halt_sim T s rest k E, halted_q3 _,
      readout_halt T (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) k hE⟩

end Tag

end UTM.KR39
