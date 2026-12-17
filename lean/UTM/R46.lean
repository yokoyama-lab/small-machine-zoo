/-
  Rogozhin の UTM(4,6) が型 T₂ の 2-tag 系を模倣すること（主定理）。

  出典: Yu. Rogozhin, "Small universal Turing machines", TCS 168 (1996) 215–240。
  §3（pp. 219–221、2-tag 系と模倣の一般形）、§8（pp. 231–233、UTM(4,6) の符号化と表）。

  2-tag 系（Definition 5）は `UTM.KR39.Tag` をそのまま使う（記号 1 … n+1、n+1 が停止記号、
  1 ステップで先頭 2 記号を消し、先頭が a_i なら末尾に α_i を足す。長さ < 2 か先頭が a_{n+1} で停止）。

  UTM(4,6) が模倣するのは型 T₂ の系だけ（原典 p. 231）:
    a_i → α_i (i ∈ {1,…,n}),  a_n → a_n a_n,  a_{n+1} → STOP,  α_i = a_n a_n β_i（β_i は空でない）。
  ここでは、これを含むより広い類 `Form`（どの右辺も a_n a_n で始まる。β_i は空でもよい）で証明し、
  型 T₂ そのもの（`IsT2`）は系として述べる。一般の 2-tag 系から型 T₂ への帰着（原典 Lemma 8.1、
  証明は「Lemma 7.1 と同様」とだけ書かれている）と、2-tag 系の万能性（Cocke–Minsky）はこの形式化の外。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R46Core
import UTM.KR39

namespace UTM.R46

open URTM URTM.KState URTM.CTSH.Sim
open UTM.Tape (rep_cons rep_add_app)
open Sy St Pa Tk
open UTM.KR39 (Tag)

namespace Tag

open UTM.KR39.Tag

/-! ## 1. 系の類 -/

/-- 右辺がどれも a_n a_n で始まる（型 T₂ を含む類。β_i は空でもよい）。 -/
def Form (T : Tag) : Prop := ∀ i, 1 ≤ i → i ≤ T.n → ∃ β, T.prod i = T.n :: T.n :: β

/-- 原典 p. 231 の型 T₂: a_n → a_n a_n、i < n では α_i = a_n a_n β_i（β_i は空でない）。 -/
def IsT2 (T : Tag) : Prop :=
  1 ≤ T.n ∧ T.prod T.n = [T.n, T.n] ∧ ∀ i, 1 ≤ i → i < T.n → ∃ β, β ≠ [] ∧ T.prod i = T.n :: T.n :: β

theorem IsT2.form {T : Tag} (h : IsT2 T) : Form T := by
  intro i h1 h2
  rcases Nat.lt_or_ge i T.n with hi | hi
  · obtain ⟨β, _, hβ⟩ := h.2.2 i h1 hi
    exact ⟨β, hβ⟩
  · have : i = T.n := by omega
    subst this
    exact ⟨[], h.2.1⟩

/-! ## 2. 符号化（原典 p. 231） -/

/-- N_1 = 1、N_{k+1} = N_k + 2 m_k（m_k = |α_k|）。 -/
def Nv (T : Tag) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => Nv T (k + 1) + 2 * (T.prod (k + 1)).length

theorem Nv_succ (T : Tag) (k : Nat) (hk : 1 ≤ k) : Nv T (k + 1) = Nv T k + 2 * (T.prod k).length := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem Nv_pos (T : Tag) : ∀ k, 1 ≤ k → 1 ≤ Nv T k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [Nv]
  | k + 2, _ => by simp only [Nv]; have := Nv_pos T (k + 1) (by omega); omega

theorem Nv_mono (T : Tag) {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : Nv T a ≤ Nv T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [Nv_succ T b (by omega)]; have := ih (by omega); omega
    · have : a = b + 1 := by omega
      subst this; exact Nat.le_refl _

theorem Nv_lt {T : Tag} (hT : T.Valid) {a b : Nat} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ T.n + 1) :
    Nv T a < Nv T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nv_succ T b (by omega)]
    have hne := (hT b (by omega) (by omega)).1
    have : 1 ≤ (T.prod b).length := by
      cases h : T.prod b with
      | nil => exact absurd h hne
      | cons _ _ => simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · have := ih h (by omega); omega
    · subst h; omega

/-- P_i の群の値（テープの順、b 1 b 1^{h0} の後の b b 1^{h} の h）: N_{i,m_i−1}, …, N_{i3}, N_n。 -/
def midN (T : Tag) (i : Nat) : List Nat := ((T.prod i).drop 1).dropLast.reverse.map (Nv T)

/-- P_i（原典 p. 231）: b 1 b 1^{N_{i m_i}} b b 1^{N_{i m_i − 1}} … b b 1^{N_{i3}} b b 1^{N_n} b b 1^{N_n − N_i}。 -/
def Pcode (T : Tag) (i : Nat) : List Sy :=
  [b, Sy.one, b] ++ s1 (Nv T ((T.prod i).getLastD 0)) ++
    (((T.prod i).drop 1).dropLast.reverse.map (fun x => [b, b] ++ s1 (Nv T x))).flatten ++
    [b, b] ++ s1 (Nv T T.n - Nv T i)

/-- P_i P_{i−1} … P_1 P_0（P_0 = b）。 -/
def Pdown (T : Tag) : Nat → List Sy
  | 0 => [b]
  | i + 1 => Pcode T (i + 1) ++ Pdown T i

/-- テープの左の符号 P_{n+1} P_n … P_1 P_0（P_{n+1} = ←b b）。 -/
def encP (T : Tag) : List Sy := [Lb, b] ++ Pdown T T.n

/-- 1^{x} c 1^{y} c … 1^{z}（数の列から）。 -/
def encSN : List Nat → List Sy
  | [] => []
  | x :: xs => s1 x ++ xs.flatMap (fun y => c :: s1 y)

/-- 語 β = a_r a_s … a_w の符号 S = 1^{N_r} c 1^{N_s} c … c 1^{N_w}（原典 p. 231。終端の印は無い）。 -/
def encS (T : Tag) (w : List Nat) : List Sy := encSN (w.map (Nv T))

/-- 初期配置（原典 p. 220）: Q_L P_{n+1} P_n … P_1 P_0 S Q_R、ヘッドは S の左端で状態 q1。 -/
def init (T : Tag) (w : List Nat) : Cfg St Empty Sy := K q1 (encP T) (encS T w)

/-- サイクルの境目の配置: 左の符号の右に 1^k（読み終えた記号の跡）。 -/
def Cyc (T : Tag) (k : Nat) (w : List Nat) : Cfg St Empty Sy := K q1 (encP T ++ s1 k) (encS T w)

theorem init_eq (T : Tag) (w : List Nat) : init T w = Cyc T 0 w := by simp [init, Cyc]

/-! ### P の領域を塊に分ける -/

theorem Pcode_eq (T : Tag) (i : Nat) :
    Pcode T i = Pr (Nv T ((T.prod i).getLastD 0)) (midN T i) (Nv T T.n - Nv T i) := by
  simp [Pcode, Pr, midN, grp, List.map_map, Function.comp_def]

theorem getLastD_cc (x y : Nat) (l : List Nat) : (x :: y :: l).getLastD 0 = (y :: l).getLastD 0 := by
  simp [List.getLastD_eq_getLast?]

theorem dl_split : ∀ (x : Nat) (γ : List Nat), (x :: γ).dropLast ++ [(x :: γ).getLastD 0] = x :: γ
  | x, [] => rfl
  | x, y :: γ => by
    rw [List.dropLast_cons_cons, getLastD_cc, List.cons_append, dl_split y γ]

/-- P_i の塊: b1 · b1^{h0} · (b · b1^h)… · b · b1^g。 -/
def chunksP (T : Tag) (i : Nat) : List Nat :=
  [1, Nv T ((T.prod i).getLastD 0)] ++ (midN T i).flatMap (fun h => [0, h]) ++ [0, Nv T T.n - Nv T i]

def chunksDown (T : Tag) : Nat → List Nat
  | 0 => [0]
  | i + 1 => chunksP T (i + 1) ++ chunksDown T i

theorem flat_pairs (hs : List Nat) : (flat (hs.flatMap (fun h => [0, h]))).map pA = (hs.map grp).flatten := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.flatMap_cons, flat_append, List.map_append, ih, List.map_cons, List.flatten_cons]
    simp [flat, chk, pA, grp, List.map_replicate]

theorem flat_chunksP (T : Tag) (i : Nat) : (flat (chunksP T i)).map pA = Pcode T i := by
  rw [Pcode_eq]
  simp only [chunksP, flat_append, List.map_append, flat_pairs]
  simp [flat, chk, pA, Pr, grp, List.map_replicate]

theorem flat_chunksDown (T : Tag) : ∀ i, (flat (chunksDown T i)).map pA = Pdown T i
  | 0 => by simp [chunksDown, Pdown, flat, chk, pA]
  | i + 1 => by
    simp only [chunksDown, Pdown, flat_append, List.map_append, flat_chunksP, flat_chunksDown T i]

theorem length_midN {T : Tag} (hF : Form T) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ T.n) :
    (midN T i).length + 2 = (T.prod i).length := by
  obtain ⟨β, hβ⟩ := hF i h1 h2
  simp [midN, hβ]

theorem length_chunksDown {T : Tag} (hF : Form T) : ∀ i, i ≤ T.n → (chunksDown T i).length = Nv T (i + 1)
  | 0, _ => by simp [chunksDown, Nv]
  | i + 1, h => by
    rw [Nv_succ T (i + 1) (by omega), ← length_chunksDown hF i (by omega),
      ← length_midN hF (i := i + 1) (by omega) h]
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
theorem Pdown_split (T : Tag) {r : Nat} : ∀ m, r ≤ m → ∃ V, Pdown T m = V ++ Pdown T r
  | m, h => by
    induction m with
    | zero => exact ⟨[], by have : r = 0 := by omega
                            subst this; rfl⟩
    | succ m ih =>
      rcases Nat.lt_or_ge m r with h' | h'
      · have : r = m + 1 := by omega
        subst this; exact ⟨[], rfl⟩
      · obtain ⟨V, hV⟩ := ih h'
        exact ⟨Pcode T (m + 1) ++ V, by simp [Pdown, hV]⟩

/-! ## 3. 1 ステップの模倣 -/

theorem encSN_cons2 (x y : Nat) (zs' : List Nat) :
    encSN (x :: y :: zs') = s1 x ++ c :: (s1 y ++ zs'.flatMap (fun m => c :: s1 m)) := by
  simp [encSN]

theorem c_encSN : ∀ (l : List Nat), l ≠ [] → c :: encSN l = l.flatMap (fun y => c :: s1 y)
  | [], h => absurd rfl h
  | x :: xs, _ => by simp [encSN]

/-- 右の領域の字句の列を語の符号に戻す。 -/
theorem fX_sTok : ∀ (ns : List Nat), (∀ m ∈ ns, 1 ≤ m) → ∀ m : Nat,
    fX (sTok ns ++ us m) = encSN (ns ++ [m]) := by
  intro ns
  induction ns with
  | nil => intro _ m; simp [sTok, fX_us, encSN]
  | cons n ns ih =>
    intro hn m
    rw [sTok_cons, List.append_assoc, fX_append, fX_blk (hn n (by simp)),
      ih (fun x hx => hn x (by simp [hx])) m]
    rw [List.cons_append, encSN, ← c_encSN _ (by simp)]
    simp

/-- 2-tag 系の 1 ステップ a_r a_s β ⊢ β α_r（1 ≤ r ≤ n）を、UTM(4,6) は 1 サイクル（1 ステップ以上）で
    模倣する。サイクル後、跡は N_r + N_s + 2 個伸びる。 -/
theorem step_sim_cons {T : Tag} (hT : T.Valid) (hF : Form T) {r s : Nat} (rest : List Nat)
    (h1 : 1 ≤ r) (h2 : r ≤ T.n) (hw : T.WordOk (r :: s :: rest)) (k : Nat) :
    Reach1 (Cyc T k (r :: s :: rest)) (Cyc T (k + Nv T r + Nv T s + 2) (rest ++ T.prod r)) := by
  obtain ⟨β, hβ⟩ := hF r h1 h2
  obtain ⟨V, hV⟩ := Pdown_split T T.n h2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hcd := chunksDown_ne T j
  obtain ⟨t, ts, hts⟩ : ∃ t ts, (chunksDown T j).reverse = t :: ts := by
    cases h : (chunksDown T j).reverse with
    | nil => simp at h; exact absurd h hcd
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hZ : (flat (t :: ts).reverse).map pA = Pdown T j := by
    rw [← hts, List.reverse_reverse, flat_chunksDown]
  have hlen : (t :: ts).length = Nv T (j + 1) := by
    rw [← hts, List.length_reverse, length_chunksDown hF j (by omega)]
  have hsym : ∀ x ∈ T.prod (j + 1), 1 ≤ Nv T x := fun x hx => Nv_pos T x ((hT _ h1 h2).2 x hx).1
  have hmid : ∀ m ∈ midN T (j + 1), 1 ≤ m := by
    intro m hm
    simp only [midN, List.mem_map, List.mem_reverse] at hm
    obtain ⟨x, hx, rfl⟩ := hm
    exact hsym x (List.mem_of_mem_drop (List.dropLast_subset _ hx))
  have hs' : 1 ≤ Nv T s := Nv_pos T s (hw s (by simp)).1
  have hrest : ∀ m ∈ rest.map (Nv T), 1 ≤ m := by
    intro m hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact Nv_pos T x (hw x (by simp [hx])).1
  have hc := cycle ([Lb, b] ++ V) (Nv T ((T.prod (j + 1)).getLastD 0)) (midN T (j + 1)) hmid
    (Nv T T.n - Nv T (j + 1)) t ts k (Nv T s) hs' (rest.map (Nv T)) hrest
  have eL : encP T = [Lb, b] ++ V ++ Pr (Nv T ((T.prod (j + 1)).getLastD 0)) (midN T (j + 1))
      (Nv T T.n - Nv T (j + 1)) ++ (flat (t :: ts).reverse).map pA := by
    rw [encP, hV, hZ, ← Pcode_eq]; simp [Pdown]
  have hmono := Nv_mono T (a := j + 1) (b := T.n) h1 h2
  -- 右辺の符号
  have eR : encS T (rest ++ T.prod (j + 1)) =
      fX (sTok (rest.map (Nv T) ++ [(t :: ts).length + (Nv T T.n - Nv T (j + 1))] ++
        (midN T (j + 1)).reverse) ++ us (Nv T ((T.prod (j + 1)).getLastD 0))) := by
    have hpos : ∀ m ∈ rest.map (Nv T) ++ [(t :: ts).length + (Nv T T.n - Nv T (j + 1))] ++
        (midN T (j + 1)).reverse, 1 ≤ m := by
      intro m hm
      simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hm
      rcases hm with (hm | hm) | hm
      · exact hrest m hm
      · rw [hm, hlen]; have := Nv_pos T (j + 1) h1; omega
      · exact hmid m hm
    rw [fX_sTok _ hpos, encS, hlen, show Nv T (j + 1) + (Nv T T.n - Nv T (j + 1)) = Nv T T.n by omega]
    congr 1
    rw [List.map_append, hβ]
    simp only [midN, hβ, List.drop_succ_cons, List.drop_zero, List.map_reverse, List.reverse_reverse,
      List.append_assoc, List.singleton_append]
    congr 1
    simp only [List.map_cons, getLastD_cc, List.cons_append, List.cons.injEq, true_and]
    rw [show [Nv T ((T.n :: β).getLastD 0)] = [(T.n :: β).getLastD 0].map (Nv T) from rfl,
      ← List.map_append, dl_split]
    rfl
  have e1 : Cyc T k ((j + 1) :: s :: rest) = K q1 ([Lb, b] ++ V ++
      Pr (Nv T ((T.prod (j + 1)).getLastD 0)) (midN T (j + 1)) (Nv T T.n - Nv T (j + 1)) ++
      (flat (t :: ts).reverse).map pA ++ s1 k)
      (s1 (t :: ts).length ++ c :: (s1 (Nv T s) ++ (rest.map (Nv T)).flatMap (fun m => c :: s1 m))) := by
    rw [Cyc, eL, encS, List.map_cons, List.map_cons, encSN_cons2, hlen]
  have e2 : Cyc T (k + Nv T (j + 1) + Nv T s + 2) (rest ++ T.prod (j + 1)) =
      K q1 ([Lb, b] ++ V ++
        Pr (Nv T ((T.prod (j + 1)).getLastD 0)) (midN T (j + 1)) (Nv T T.n - Nv T (j + 1)) ++
        (flat (t :: ts).reverse).map pA ++ s1 (k + (t :: ts).length + Nv T s + 2))
      (fX (sTok (rest.map (Nv T) ++ [(t :: ts).length + (Nv T T.n - Nv T (j + 1))] ++
        (midN T (j + 1)).reverse) ++ us (Nv T ((T.prod (j + 1)).getLastD 0)))) := by
    rw [Cyc, eL, eR, hlen]
  rw [e1, e2]; exact hc

theorem step_sim {T : Tag} (hT : T.Valid) (hF : Form T) {w w' : List Nat} (hs : T.Step w w')
    (hw : T.WordOk w) (k : Nat) : ∃ k', Reach1 (Cyc T k w) (Cyc T k' w') := by
  cases hs with
  | mk r s rest h1 h2 => exact ⟨_, step_sim_cons hT hF rest h1 h2 hw k⟩

/-! ## 4. 停止記号のサイクルと読み出し -/

/-- 停止配置のテープ（ヘッドから右）。 -/
def haltTape (T : Tag) (k : Nat) (s : Nat) (rest : List Nat) : List Sy :=
  Lb :: Rb :: fX (tch (chunksDown T T.n) ++ us (k + Nv T (T.n + 1) + 1) ++
    sTok (Nv T s :: rest.map (Nv T)) ++ us (Nv T (T.n + 1)))

theorem halt_sim {T : Tag} (hF : Form T) (s : Nat) (rest : List Nat) (hw : T.WordOk (s :: rest))
    (k : Nat) : Reach1 (Cyc T k ((T.n + 1) :: s :: rest)) (K q3 [] (haltTape T k s rest)) := by
  have hcd := chunksDown_ne T T.n
  obtain ⟨t, ts, hts⟩ : ∃ t ts, (chunksDown T T.n).reverse = t :: ts := by
    cases h : (chunksDown T T.n).reverse with
    | nil => simp at h; exact absurd h hcd
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hZ : (flat (t :: ts).reverse).map pA = Pdown T T.n := by
    rw [← hts, List.reverse_reverse, flat_chunksDown]
  have hlen : (t :: ts).length = Nv T (T.n + 1) := by
    rw [← hts, List.length_reverse, length_chunksDown hF T.n (Nat.le_refl _)]
  have hs' : 1 ≤ Nv T s := Nv_pos T s (hw s (by simp)).1
  have hrest : ∀ m ∈ rest.map (Nv T), 1 ≤ m := by
    intro m hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact Nv_pos T x (hw x (by simp [hx])).1
  have h := haltcyc t ts k (Nv T s) hs' (rest.map (Nv T)) hrest
  have e1 : Cyc T k ((T.n + 1) :: s :: rest) = K q1 ([Lb, b] ++ (flat (t :: ts).reverse).map pA ++ s1 k)
      (s1 (t :: ts).length ++ c :: (s1 (Nv T s) ++ (rest.map (Nv T)).flatMap (fun m => c :: s1 m))) := by
    rw [Cyc, encP, hZ, encS, List.map_cons, List.map_cons, encSN_cons2, hlen]
  have e2 : haltTape T k s rest = Lb :: Rb :: fX (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++
      sTok (Nv T s :: rest.map (Nv T)) ++ us (t :: ts).length) := by
    rw [haltTape, hlen, ← hts, List.reverse_reverse]
  rw [e1, e2]; exact h

/-- 読み出しの補助: 1 の連をその個数に、区切り（1 以外）ごとに数を 1 つ出す。最後の連も出す。 -/
def rdS : List Sy → Nat → List Nat
  | [], k => [k]
  | Sy.one :: t, k => rdS t (k + 1)
  | _ :: t, k => k :: rdS t 0

/-- N 値から記号を探す（上から）。 -/
def decAux (T : Tag) (N : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if Nv T (i + 1) = N then i + 1 else decAux T N i

def dec (T : Tag) (N : Nat) : Nat := decAux T N (T.n + 1)

/-- 停止配置のテープ（ヘッドから右の列 L）から語を読む。テープだけを見る: 最初の c までを捨て、
    残りの 1 の連の長さを c ごとに記号に戻す。停止語 a_{n+1} a_s β について、得られるのは β a_{n+1}
    （UTM(4,6) は停止のサイクルで a_s の符号を跡 1^k に併合し、末尾に A_{n+1} を書く。§8 の原典には
    停止配置の記述が無い）。 -/
def readout (T : Tag) (L : List Sy) : List Nat :=
  (rdS ((L.dropWhile (fun x => x != c)).drop 1) 0).map (dec T)

theorem rdS_s1 (m : Nat) (X : List Sy) (k : Nat) : rdS (s1 m ++ X) k = rdS X (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, rdS]; rw [ih]; congr 1; omega

theorem rdS_encSN : ∀ (xs : List Nat) (x k : Nat),
    rdS (s1 x ++ xs.flatMap (fun y => c :: s1 y)) k = (k + x) :: xs := by
  intro xs
  induction xs with
  | nil => intro x k; rw [rdS_s1]; rfl
  | cons y ys ih =>
    intro x k
    rw [rdS_s1]
    simp only [List.flatMap_cons, List.cons_append, rdS]
    rw [ih y 0]; simp

theorem decAux_Nv {T : Tag} (hT : T.Valid) {x : Nat} (hx : 1 ≤ x) : ∀ m, x ≤ m → m ≤ T.n + 1 →
    decAux T (Nv T x) m = x := by
  intro m hm hm'
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [decAux]
    rcases Nat.lt_or_ge x (m + 1) with h | h
    · have hne : Nv T (m + 1) ≠ Nv T x := Nat.ne_of_gt (Nv_lt hT hx h hm')
      rw [if_neg hne]; exact ih (by omega) (by omega)
    · have : x = m + 1 := by omega
      subst this; simp

theorem dec_Nv {T : Tag} (hT : T.Valid) {x : Nat} (hx : T.symOk x) : dec T (Nv T x) = x :=
  decAux_Nv hT hx.1 _ hx.2 (Nat.le_refl _)

theorem dropWhile_append_all {p : Sy → Bool} {X : List Sy} (h : ∀ x ∈ X, p x = true) (Y : List Sy) :
    (X ++ Y).dropWhile p = Y.dropWhile p := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [List.cons_append, List.dropWhile_cons, h x (List.mem_cons_self ..), if_true]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem readout_halt {T : Tag} (hT : T.Valid) {s : Nat} {rest : List Nat} (hw : T.WordOk (s :: rest))
    (k : Nat) : readout T (haltTape T k s rest) = rest ++ [T.n + 1] := by
  have hs : 1 ≤ Nv T s := Nv_pos T s (hw s (by simp)).1
  have hrest : ∀ m ∈ rest.map (Nv T), 1 ≤ m := by
    intro m hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact Nv_pos T x (hw x (by simp [hx])).1
  have hW1 : NoC (tch (chunksDown T T.n) ++ us (k + Nv T (T.n + 1) + 1) ++ us (Nv T s - 1)) :=
    NoC_append (NoC_append (NoC_tch _) (NoC_us _)) (NoC_us _)
  have eT : haltTape T k s rest = (Lb :: Rb :: fX (tch (chunksDown T T.n) ++ us (k + Nv T (T.n + 1) + 1) ++
      us (Nv T s - 1)) ++ [Sy.one]) ++ c :: fX (sTok (rest.map (Nv T)) ++ us (Nv T (T.n + 1))) := by
    simp [haltTape, sTok_cons, blk, tX, fX_us, rep_add_app]
  have hC : ∀ x ∈ Lb :: Rb :: fX (tch (chunksDown T T.n) ++ us (k + Nv T (T.n + 1) + 1) ++
      us (Nv T s - 1)) ++ [Sy.one], (fun x => x != c) x = true := by
    intro x hx
    cases x <;> try rfl
    exfalso
    rw [fX_NoC hW1] at hx
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton,
      reduceCtorEq, false_or, or_false] at hx
    rcases hx with ⟨a, _, ha⟩ | h
    · split at ha <;> cases ha
    · simp at h
  simp only [readout]
  rw [eT, dropWhile_append_all hC]
  simp only [List.dropWhile_cons, bne_self_eq_false, Bool.false_eq_true, if_false, List.drop_one,
    List.tail_cons]
  rw [fX_sTok _ hrest]
  have hne : rest.map (Nv T) ++ [Nv T (T.n + 1)] ≠ [] := by simp
  obtain ⟨x, xs, hxs⟩ : ∃ x xs, rest.map (Nv T) ++ [Nv T (T.n + 1)] = x :: xs := by
    cases h : rest.map (Nv T) ++ [Nv T (T.n + 1)] with
    | nil => exact absurd h hne
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hxs, encSN, rdS_encSN, Nat.zero_add, ← hxs, List.map_append, List.map_map]
  have hdec : ∀ l : List Nat, (∀ x ∈ l, T.symOk x) → l.map (dec T ∘ Nv T) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y l ih =>
      simp only [List.map_cons, Function.comp_apply, dec_Nv hT (hl y (by simp))]
      rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
  rw [hdec rest (fun x hx => hw x (by simp [hx]))]
  simp [dec_Nv hT (x := T.n + 1) ⟨by omega, Nat.le_refl _⟩]

/-! ## 5. 主定理 -/

/-- Form の系では語の長さは減らない。 -/
theorem length_step {T : Tag} (hF : Form T) {w w' : List Nat} (hs : T.Step w w') :
    w.length ≤ w'.length := by
  cases hs with
  | mk a b' s' h1 h2 =>
    obtain ⟨β, hβ⟩ := hF a h1 h2
    simp [hβ]; omega

/-- **主定理**（Rogozhin の UTM(4,6) は、右辺がどれも a_n a_n で始まる 2-tag 系を模倣する）。
    有効な 2-tag 系 T（右辺は空でなく記号は範囲内）で右辺がどれも a_n a_n で始まるもの（型 T₂ を含む）と、
    記号が範囲内で長さ 2 以上の語 w について、原典 p. 231 の符号の初期配置 `init T w` から
    (1) T が m ステップで停止語 wf に達するとき、UTM(4,6) は m ステップ以上で停止し、停止配置のテープから
        wf の 3 文字目以降と停止記号を読み出せる（wf の 2 文字目は停止のサイクルで跡に併合される）。
    (2) UTM(4,6) が停止するなら、T も停止し、停止配置は (1) のもの。
    (3) T が停止しないことと UTM(4,6) が停止しないことは同値。 -/
theorem r46_universal {T : Tag} (hT : T.Valid) (hF : Form T) {w : List Nat} (hw : T.WordOk w)
    (h2 : 2 ≤ w.length) :
    (∀ m wf, T.HaltsIn m w wf →
      ∃ N L, m ≤ N ∧ URTM.KState.HaltsIn U N (init T w) (K q3 [] L) ∧
        readout T L = wf.drop 2 ++ [T.n + 1]) ∧
    (∀ N e, URTM.KState.HaltsIn U N (init T w) e →
      ∃ m wf L, T.HaltsIn m w wf ∧ e = K q3 [] L ∧ readout T L = wf.drop 2 ++ [T.n + 1]) ∧
    ((∀ m wf, ¬ T.HaltsIn m w wf) ↔ (∀ N e, ¬ URTM.KState.HaltsIn U N (init T w) e)) := by
  rw [init_eq]
  refine Tape.simulates_out (S := T.Step) (SN := T.StepN) (H := T.Halt)
    (fun w => T.WordOk w ∧ 2 ≤ w.length) (fun w x => ∃ k, x = Cyc T k w) (K q3 [])
    (fun L wf => readout T L = wf.drop 2 ++ [T.n + 1]) (fun _ _ => StepN_zero) (fun _ _ _ => StepN_succ)
    U_det (fun _ _ hs hw => ⟨WordOk_step hT hs hw.1, Nat.le_trans hw.2 (length_step hF hs)⟩)
    (fun _ hw hh => progress hw.1 hh) ?_ ?_ ⟨hw, h2⟩ ⟨0, rfl⟩
  · rintro w w' _ ⟨hw, _⟩ hs ⟨k, rfl⟩
    obtain ⟨k', h⟩ := step_sim hT hF hs hw k
    exact ⟨_, h, k', rfl⟩
  · rintro wf _ ⟨hwf, hl⟩ hh ⟨k, rfl⟩
    obtain ⟨s, rest, rfl⟩ := halt_cons hh hl
    have hw' : T.WordOk (s :: rest) := fun y hy => hwf y (List.mem_cons_of_mem _ hy)
    exact ⟨_, halt_sim hF s rest hw' k, halted_q3 _, by rw [readout_halt hT hw' k]; rfl⟩

/-- 系: 原典 p. 231 の型 T₂ の系そのもので。 -/
theorem r46_universal_T2 {T : Tag} (hT : T.Valid) (h2t : IsT2 T) {w : List Nat} (hw : T.WordOk w)
    (h2 : 2 ≤ w.length) :
    (∀ m wf, T.HaltsIn m w wf →
      ∃ N L, m ≤ N ∧ URTM.KState.HaltsIn U N (init T w) (K q3 [] L) ∧
        readout T L = wf.drop 2 ++ [T.n + 1]) ∧
    (∀ N e, URTM.KState.HaltsIn U N (init T w) e →
      ∃ m wf L, T.HaltsIn m w wf ∧ e = K q3 [] L ∧ readout T L = wf.drop 2 ++ [T.n + 1]) ∧
    ((∀ m wf, ¬ T.HaltsIn m w wf) ↔ (∀ N e, ¬ URTM.KState.HaltsIn U N (init T w) e)) :=
  r46_universal hT h2t.form hw h2

end Tag

end UTM.R46
