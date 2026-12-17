/-
  定理 A の疎版（`KStateSparse`）の番号付けの**最適性**を示すための一般の補題。

  1 方向 d の状態を下から並べたリスト L（番号 off = 位置 + 1）について、疎版の計数記号の個数は
  （その方向の分だけ）

      cost L = Σ_{k < |L|} u(drop k L)、  u(A) = #{ s ∈ ss | ∃ q ∈ A, need(q) ∋ s }

  である（計数値 i = k + 1 の記号は、番号が i 以上の状態 = drop k L の need の和集合）。
  `tools/kstate_sparse_k4.py` の `best_order` は、状態の部分集合上の動的計画法でこれを最小化する。

  ここでは DP を Lean で再実装する代わりに、**表を証明書として受け取る**:
  基準のリスト L0 の部分集合をビット列 v（長さ |L0|）で表し、表 F が

      F(空) = 0、  すべての v とすべての位置 j について  F v ≤ u(v) + F(v の j を 0 にしたもの)

  を満たすなら（有限の検査で確かめる）、L0 の任意の並べ替え L について F(全体) ≤ cost L
  （`cost_ge`）。選んだ並びの cost が F(全体) に等しければ、それが最小である。

  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.KStateSparse

namespace URTM.SparseOpt

set_option linter.unusedSectionVars false

open URTM.KState (ix ix_lt)

variable {Q S : Type} [DecidableEq Q]

/-- u(A): A のどれかの need に入る記号の個数。 -/
def u (need : Q → S → Bool) (ss : List S) (A : List Q) : Nat :=
  (ss.filter (fun s => A.any (fun q => need q s))).length

/-- cost L = Σ_{k < |L|} u(drop k L)。 -/
def cost (need : Q → S → Bool) (ss : List S) : List Q → Nat
  | [] => 0
  | q :: r => u need ss (q :: r) + cost need ss r

/-- ビット列 v が表す部分集合に need(q) ∋ s の q があるか。 -/
def hit (need : Q → S → Bool) : List Q → List Bool → S → Bool
  | x :: xs, b :: bs, s => (b && need x s) || hit need xs bs s
  | _, _, _ => false

/-- ビット列で表した u。 -/
def uV (need : Q → S → Bool) (ss : List S) (L0 : List Q) (v : List Bool) : Nat :=
  (ss.filter (fun s => hit need L0 v s)).length

/-- j 番目を 0 にする。 -/
def clr : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: v => false :: v
  | j + 1, b :: v => b :: clr j v

/-- 長さ n のビット列の全体。 -/
def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).flatMap (fun v => [false :: v, true :: v])

/-- 部分集合 L の特性ベクトル（L0 の並びで）。 -/
def vec (L0 L : List Q) : List Bool := L0.map (fun x => decide (x ∈ L))

/-- 表 F の局所条件（具体の表では `decide` で確かめる）。 -/
def Loc (need : Q → S → Bool) (ss : List S) (L0 : List Q) (F : List Bool → Nat) : Prop :=
  F (L0.map (fun _ => false)) = 0 ∧
  ∀ v ∈ allVecs L0.length, ∀ j, j < L0.length → F v ≤ uV need ss L0 v + F (clr j v)

instance [DecidableEq Q] (need : Q → S → Bool) (ss : List S) (L0 : List Q) (F : List Bool → Nat) :
    Decidable (Loc need ss L0 F) := by
  unfold Loc; infer_instance

theorem mem_allVecs : ∀ (v : List Bool), v ∈ allVecs v.length
  | [] => by simp [allVecs]
  | b :: v => by
    simp only [allVecs, List.length_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨v, mem_allVecs v, by cases b <;> simp⟩

theorem hit_map (need : Q → S → Bool) (f : Q → Bool) (s : S) :
    ∀ (L0 : List Q), hit need L0 (L0.map f) s = L0.any (fun q => f q && need q s)
  | [] => rfl
  | x :: xs => by simp [hit, hit_map need f s xs]

theorem uV_vec (need : Q → S → Bool) (ss : List S) {L0 L : List Q} (hL : ∀ q ∈ L, q ∈ L0) :
    uV need ss L0 (vec L0 L) = u need ss L := by
  unfold uV u vec
  congr 1
  apply List.filter_congr
  intro s _
  rw [hit_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, _, hq, hn⟩; exact ⟨q, hq, hn⟩
  · rintro ⟨q, hq, hn⟩; exact ⟨q, hL q hq, hq, hn⟩

theorem clr_vec {q : Q} {r : List Q} (hq : q ∉ r) :
    ∀ {L0 : List Q}, L0.Nodup → q ∈ L0 → clr (ix q L0) (vec L0 (q :: r)) = vec L0 r
  | [], _, h => by cases h
  | x :: xs, hn, hmem => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    by_cases e : x = q
    · subst e
      simp only [ix, if_true, vec, List.map_cons, clr, List.mem_cons, true_or, decide_true]
      simp only [hq, decide_false, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro y hy
      have : y ≠ x := fun h => hx (h ▸ hy)
      simp [this]
    · have hq' : q ∈ xs := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm e
        · exact h
      have ih := clr_vec hq hxs hq'
      simp only [vec] at ih ⊢
      simp only [ix, e, if_false, List.map_cons, clr, ih, List.cons.injEq, and_true]
      simp [e]

/-- **下界**: 局所条件を満たす表 F について、L0 の部分集合を重複なく並べた L の cost は F(L の特性ベクトル) 以上。 -/
theorem cost_ge_vec (need : Q → S → Bool) (ss : List S) {L0 : List Q} (h0 : L0.Nodup)
    {F : List Bool → Nat} (hF : Loc need ss L0 F) :
    ∀ (L : List Q), L.Nodup → (∀ q ∈ L, q ∈ L0) → F (vec L0 L) ≤ cost need ss L
  | [], _, _ => by
    have : vec L0 ([] : List Q) = L0.map (fun _ => false) := by simp [vec]
    rw [this, hF.1]; exact Nat.zero_le _
  | q :: r, hn, hs => by
    obtain ⟨hq, hr⟩ := List.nodup_cons.mp hn
    have hsr : ∀ x ∈ r, x ∈ L0 := fun x hx => hs x (List.mem_cons_of_mem _ hx)
    have ih := cost_ge_vec need ss h0 hF r hr hsr
    have hlen : (vec L0 (q :: r)).length = L0.length := by simp [vec]
    have hmem := mem_allVecs (vec L0 (q :: r))
    rw [hlen] at hmem
    have hloc := hF.2 _ hmem (ix q L0) (ix_lt (hs q (List.mem_cons_self ..)))
    rw [clr_vec hq h0 (hs q (List.mem_cons_self ..)), uV_vec need ss hs] at hloc
    simp only [cost]
    omega

/-- **下界（並べ替え）**: L0 の任意の並べ替え L について F(全体) ≤ cost L。 -/
theorem cost_ge (need : Q → S → Bool) (ss : List S) {L0 : List Q} (h0 : L0.Nodup)
    {F : List Bool → Nat} (hF : Loc need ss L0 F) {L : List Q} (hp : L.Perm L0) :
    F (L0.map (fun _ => true)) ≤ cost need ss L := by
  have hv : vec L0 L = L0.map (fun _ => true) := by
    unfold vec
    apply List.map_congr_left
    intro x hx
    simp [hp.mem_iff.mpr hx]
  rw [← hv]
  exact cost_ge_vec need ss h0 hF L (hp.nodup_iff.mpr h0) (fun q hq => hp.mem_iff.mp hq)

/-! ## 疎版の記号数は |ss| + cost(Q₊) + cost(Q₋)（任意の並びで）

  計数値 i ≤ m₊ の記号 `[i, s]` が残るのは s ∈ need(drop (i-1) Q₊) のとき、
  m₊ < i ≤ m のものは s ∈ need(drop (i-1-m₊) Q₋) のとき（Q₊・Q₋ は `plusList`・`minusList`）。 -/

section Count
open URTM.KState URTM.KStateSparse
variable {P : Type} [DecidableEq P] [DecidableEq S]

theorem mem_drop_iff_ix {q : Q} : ∀ {L : List Q} {k : Nat}, L.Nodup → q ∈ L →
    (q ∈ L.drop k ↔ k ≤ ix q L)
  | [], _, _, h => by cases h
  | x :: xs, 0, _, hq => by simpa using hq
  | x :: xs, k + 1, hn, hq => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    simp only [List.drop_succ_cons, ix]
    by_cases e : x = q
    · subst e; simp only [if_true]
      exact ⟨fun h => absurd (List.mem_of_mem_drop h) hx, fun h => by omega⟩
    · simp only [e, if_false]
      have : q ∈ xs := by
        rcases List.mem_cons.mp hq with h | h
        · exact absurd h.symm e
        · exact h
      rw [mem_drop_iff_ix hxs this]; omega

/-- Σ_{i ∈ [a, a+|L|)} h(drop (i-a) L) = Σ_k h(drop k L)（`cost` の形）。 -/
theorem sum_range'_drop (need : Q → S → Bool) (ss : List S) :
    ∀ (L : List Q) (a : Nat),
      ((List.range' a L.length).map (fun i => u need ss (L.drop (i - a)))).sum = cost need ss L
  | [], _ => rfl
  | q :: r, a => by
    rw [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons, Nat.sub_self,
      List.drop_zero, cost, ← sum_range'_drop need ss r (a + 1)]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range'_1] at hi
    rw [show i - a = (i - (a + 1)) + 1 by omega, List.drop_succ_cons]

theorem length_filter_ctrs (f : KSym S → Bool) (ss : List S) : ∀ m,
    ((ctrs ss m).filter f).length =
      ((List.range' 1 m).map (fun i => (ss.filter (fun s => f (.ctr i s))).length)).sum
  | 0 => rfl
  | m + 1 => by
    rw [ctrs, List.filter_append, List.length_append, length_filter_ctrs f ss m,
      ← List.range'_append_1 (s := 1) (m := m) (n := 1), List.map_append, List.sum_append]
    simp [List.filter_map, Function.comp_def, Nat.add_comm]

variable (T : Machine Q P S) {qs : List Q} (hn : qs.Nodup) (ss : List S)
include hn

/-- 計数値 i ≤ m₊ の記号 `[i, s]` が残るのは、s ∈ u(drop (i-1) Q₊) のとき。 -/
theorem keep_plus {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ (plusList T qs).length) :
    (ss.filter (fun s => keepSym T (canonOff T qs) (plusList T qs).length qs (.ctr i s))).length =
      u (needB T) ss ((plusList T qs).drop (i - 1)) := by
  have hPn : (plusList T qs).Nodup := hn.filter _
  unfold u; congr 1; apply List.filter_congr; intro s _
  simp only [keepSym]; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, ⟨hlo, hoff⟩, hneed⟩
    rcases dir_cases T q with hd | hd
    · rw [hd, lo_L] at hlo; omega
    · have hqP : q ∈ plusList T qs := List.mem_filter.2 ⟨hq, by simp [hd]⟩
      refine ⟨q, (mem_drop_iff_ix hPn hqP).2 ?_, hneed⟩
      simp only [canonOff, hd, if_true] at hoff; omega
  · rintro ⟨q, hq, hneed⟩
    have hqP := List.mem_of_mem_drop hq
    obtain ⟨hqs, hd⟩ := List.mem_filter.1 hqP
    simp only [decide_eq_true_eq] at hd
    have := (mem_drop_iff_ix hPn hqP).1 hq
    exact ⟨q, hqs, ⟨by simp [hd]; omega, by simp only [canonOff, hd, if_true]; omega⟩, hneed⟩

/-- 計数値 m₊ < i ≤ m の記号 `[i, s]` が残るのは、s ∈ u(drop (i-1-m₊) Q₋) のとき。 -/
theorem keep_minus {i : Nat} (h1 : 1 + (plusList T qs).length ≤ i)
    (h2 : i < 1 + (plusList T qs).length + (minusList T qs).length) :
    (ss.filter (fun s => keepSym T (canonOff T qs) (plusList T qs).length qs (.ctr i s))).length =
      u (needB T) ss ((minusList T qs).drop (i - (1 + (plusList T qs).length))) := by
  have hMn : (minusList T qs).Nodup := hn.filter _
  unfold u; congr 1; apply List.filter_congr; intro s _
  simp only [keepSym]; apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, ⟨hlo, hoff⟩, hneed⟩
    rcases dir_cases T q with hd | hd
    · have hqM : q ∈ minusList T qs := List.mem_filter.2 ⟨hq, by simp [hd]⟩
      refine ⟨q, (mem_drop_iff_ix hMn hqM).2 ?_, hneed⟩
      simp only [canonOff, hd, reduceCtorEq, if_false] at hoff; omega
    · have hqP : q ∈ plusList T qs := List.mem_filter.2 ⟨hq, by simp [hd]⟩
      have := ix_lt hqP
      simp only [canonOff, hd, if_true] at hoff; omega
  · rintro ⟨q, hq, hneed⟩
    have hqM := List.mem_of_mem_drop hq
    obtain ⟨hqs, hd⟩ := List.mem_filter.1 hqM
    simp only [decide_eq_true_eq] at hd
    have := (mem_drop_iff_ix hMn hqM).1 hq
    exact ⟨q, hqs, ⟨by simp [hd]; omega, by simp only [canonOff, hd, reduceCtorEq, if_false]; omega⟩,
      hneed⟩

/-- **疎版の記号数**: 状態の並び `qs`（重複なし）が何であっても、
    |sparseUniverse T qs ss| = |ss| + cost(Q₊ の並び) + cost(Q₋ の並び)。 -/
theorem sparseUniverse_length :
    (sparseUniverse T qs ss).length =
      ss.length + cost (needB T) ss (plusList T qs) + cost (needB T) ss (minusList T qs) := by
  unfold sparseUniverse symUniverse
  rw [List.filter_append, List.length_append, List.filter_eq_self.2 (by simp [keepSym]),
    List.length_map, length_filter_ctrs, ← plus_minus_length (T := T) qs,
    ← List.range'_append_1 (s := 1), List.map_append, List.sum_append, Nat.add_assoc,
    ← sum_range'_drop (needB T) ss (plusList T qs) 1,
    ← sum_range'_drop (needB T) ss (minusList T qs) (1 + (plusList T qs).length)]
  congr 2 <;> congr 1 <;> apply List.map_congr_left <;> intro i hi <;> rw [List.mem_range'_1] at hi
  · exact keep_plus T hn ss hi.1 (by omega)
  · exact keep_minus T hn ss hi.1 hi.2

end Count


/-! ## 表の計算（具体の機械で使う。正しさは `Loc` の検査にだけ依り、この計算の正しさには依らない） -/

/-- 立っているビットの数の順に並べたビット列の全体。 -/
def vecsByPop (n : Nat) : List (List Bool) :=
  (List.range (n + 1)).flatMap (fun k => (allVecs n).filter (fun v => v.count true = k))

def lookup (tbl : List (List Bool × Nat)) (v : List Bool) : Nat :=
  match tbl.find? (fun p => p.1 == v) with
  | some p => p.2
  | none => 0

/-- 動的計画法の 1 項: F v = u(v) + min_{v の立っている j} F(v の j を 0 に)（空なら 0）。 -/
def dpVal (need : Q → S → Bool) (ss : List S) (L0 : List Q) (tbl : List (List Bool × Nat))
    (v : List Bool) : Nat :=
  match ((List.range L0.length).filter (fun j => v.getD j false)).map (fun j => lookup tbl (clr j v)) with
  | [] => 0
  | x :: xs => uV need ss L0 v + xs.foldl min x

/-- 表（部分集合の小さい順に計算）。 -/
def dpTable (need : Q → S → Bool) (ss : List S) (L0 : List Q) : List (List Bool × Nat) :=
  (vecsByPop L0.length).foldl (fun tbl v => tbl ++ [(v, dpVal need ss L0 tbl v)]) []

end URTM.SparseOpt
