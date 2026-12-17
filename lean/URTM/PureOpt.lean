/-
  「1 ブロック 3 状態」の変換の疎版（`KStatePure.spconv`）の記号数の**下界**（一般の補題）。

  族: 元機械 T に対し、ブロック分け `L : Layout Q` を `Good T L` の範囲で**任意に**選ぶ
  （ブロック数 `L.nb`、各ブロックの方向・大きさ、状態のブロックと位置 `loc` は自由）。変換後の状態は
  ブロックあたり 3 つ（`z d b`・`z (opp d) b`・`o d b`）なので、状態数は 3·nb。

  記号数の定義: `spconv T L qs ss` の規則が読む・書く記号をすべて含むリスト A の長さ
  （A の取り方・重複の有無は問わない）。

  議論（表を使わない）: 計数記号 `[c, x]` は、位置 loc q ≥ c の状態 q が x を使う（`needB`）なら必ず
  規則に現れる（`ctr_in`）。方向 d のブロックが高々 cap_d 個なら、同じ位置に d 向きの状態は高々 cap_d 個
  （`Good.inj`）なので、位置 < c の d 向きの状態は高々 cap_d·c 個。よって d 向きの状態のうち x を使わない
  ものの数 miss_d(x) について |Q_d| > miss_d(x) + cap_d·c なら、位置 ≥ c で x を使う d 向きの状態がある
  （`forced_level`）。この判定 `Forced` が真の (c, x) を数えた `lb` が計数記号の個数の下界になる:
  |A| ≥ |ss| + lb（`pure_alphabet_ge`）。`lb` は具体の機械では `decide` で計算する。

  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.KStatePure
import URTM.EpsOpt

namespace URTM.PureOpt

set_option linter.unusedSectionVars false

open URTM (Dir)
open URTM.KState
open URTM.KStateSparse (needB)
open URTM.KStatePure
open URTM.EpsOpt (length_le_of_nodup_subset nodup_map_of_inj Covers)

variable {Q P S : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq S]

/-! ## 1. 定義 -/

/-- 方向 d の状態の列。 -/
def Qd (T : Machine Q P S) (qs : List Q) (d : Dir) : List Q := qs.filter (fun q => decide (dir T q = d))

/-- 方向 d の状態のうち x を使わないものの数。 -/
def miss (T : Machine Q P S) (qs : List Q) (d : Dir) (x : S) : Nat :=
  ((Qd T qs d).filter (fun q => !needB T q x)).length

/-- 位置 c で計数記号 [c, x] が要ると、数えるだけで分かる（方向 R のブロックが高々 cp 個、L が高々 cm 個）。 -/
def Forced (T : Machine Q P S) (qs : List Q) (cp cm c : Nat) (x : S) : Bool :=
  decide (miss T qs .R x + cp * c < (Qd T qs .R).length) ||
  decide (miss T qs .L x + cm * c < (Qd T qs .L).length)

/-- 計数記号の個数の下界: Σ_{c < K} #{x ∈ ss | Forced c x}。 -/
def lb (T : Machine Q P S) (qs : List Q) (ss : List S) (cp cm : Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => lb T qs ss cp cm K + (ss.filter (Forced T qs cp cm K)).length

/-- 方向 d のブロックの数。 -/
def nblk (L : Layout Q) (d : Dir) : Nat := ((List.range L.nb).filter (fun b => decide (L.bd b = d))).length

/-! ## 2. リストの補題 -/

theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: l => by
    have := length_filter_split p l
    cases h : p a <;> simp [h] <;> omega

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) (hf : ∀ a, (f a).length = c) :
    ∀ l : List α, (l.flatMap f).length = l.length * c
  | [] => by simp
  | a :: l => by
    simp only [List.flatMap_cons, List.length_append, hf, length_flatMap_const f c hf l,
      List.length_cons, Nat.succ_mul]
    omega

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup :=
  List.Pairwise.filter _ h

/-! ## 3. 位置ごとの鳩の巣 -/

variable {T : Machine Q P S} {L : Layout Q} {qs : List Q} {ss : List S}

/-- 位置 < c の d 向きの状態は高々 nblk d · c 個。 -/
theorem below_le (hG : Good T L) (hqn : qs.Nodup) (d : Dir) (c : Nat) :
    ((Qd T qs d).filter (fun q => decide (L.loc q < c))).length ≤ nblk L d * c := by
  let grid := ((List.range L.nb).filter (fun b => decide (L.bd b = d))).flatMap
    (fun b => (List.range c).map (fun l => (b, l)))
  have hgl : grid.length = nblk L d * c :=
    length_flatMap_const _ c (fun _ => by simp) _
  rw [← hgl]
  have h := length_le_of_nodup_subset (l₂ := grid)
    (l₁ := ((Qd T qs d).filter (fun q => decide (L.loc q < c))).map (fun q => (L.blk q, L.loc q)))
    (nodup_map_of_inj (fun q => (L.blk q, L.loc q)) (nodup_filter _ (nodup_filter _ hqn))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact hG.inj a b h.1 h.2))
    (fun v hv => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
      simp only [Qd, List.mem_filter, decide_eq_true_eq] at hq
      simp only [grid, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        decide_eq_true_eq]
      exact ⟨L.blk q, ⟨hG.nbq q, (hG.pure q).trans hq.1.2⟩, L.loc q, hq.2, rfl⟩)
  simpa using h

/-- **位置 c で x が要る**: `Forced` が真なら、位置 ≥ c で x を使う状態がある（方向 R のブロックが
    高々 cp 個、L が高々 cm 個のとき）。 -/
theorem forced_level (hG : Good T L) (hqn : qs.Nodup) {cp cm : Nat} (hp : nblk L .R ≤ cp)
    (hm : nblk L .L ≤ cm) {c : Nat} {x : S} (hF : Forced T qs cp cm c x = true) :
    ∃ q ∈ qs, c ≤ L.loc q ∧ needB T q x = true := by
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ q ∈ qs, c ≤ L.loc q → needB T q x = false := fun q hq h1 => by
    cases h : needB T q x
    · rfl
    · exact absurd ⟨q, hq, h1, h⟩ hno
  -- 方向 d で矛盾を導く
  have key : ∀ d cap, nblk L d ≤ cap → ¬ (miss T qs d x + cap * c < (Qd T qs d).length) := by
    intro d cap hcap hlt
    have hsplit := length_filter_split (fun q => decide (L.loc q < c)) (Qd T qs d)
    have hbel := below_le hG hqn d c
    have habove : ((Qd T qs d).filter (fun q => !decide (L.loc q < c))).length ≤ miss T qs d x := by
      unfold miss
      refine length_le_of_nodup_subset (nodup_filter _ (nodup_filter _ hqn)) (fun q hq => ?_)
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hq
      simp only [List.mem_filter]
      refine ⟨hq.1, ?_⟩
      have hqs : q ∈ qs := (List.mem_filter.mp hq.1).1
      simp [hno' q hqs (by omega)]
    have := Nat.mul_le_mul_right c hcap
    omega
  simp only [Forced, Bool.or_eq_true, decide_eq_true_eq] at hF
  rcases hF with h | h
  · exact key .R cp hp h
  · exact key .L cm hm h

section Appear
variable (hS : ∀ s, s ∈ ss) (hQ : ∀ q, q ∈ qs) (hG : Good T L) {A : List (KSym S)}
  (hA : Covers (spconv T L qs ss) A)
include hS hQ hG hA

/-- 位置 c ≤ loc q で q が x を使うなら `[c, x]` は A に入る。 -/
theorem ctr_in {q : Q} {c : Nat} {x : S} (hc : c ≤ L.loc q) (hx : needB T q x = true) :
    KSym.ctr c x ∈ A := by
  have hb := hG.nbq q
  have hr := hG.rng q
  by_cases h0 : c = 0
  · subst h0
    exact (hA _ (mem_spconv hS (PKind.rb (L.blk q) _ x hb rfl) (pkeep_pl x)
      (pkeep_ctr (hQ q) (Nat.zero_le _) hx))).2
  · have := hA _ (mem_spconv hS (PKind.rd (L.blk q) _ (c - 1) x hb rfl (by omega))
      (pkeep_ctr (hQ q) (by omega) hx) (pkeep_ctr (hQ q) (by show c - 1 + 1 ≤ L.loc q; omega) hx))
    simpa [show c - 1 + 1 = c by omega] using this.2

/-- x を使う状態があれば `pl x` は A に入る。 -/
theorem pl_in {q : Q} {x : S} (hx : needB T q x = true) : KSym.pl x ∈ A :=
  (hA _ (mem_spconv hS (PKind.rb (L.blk q) _ x (hG.nbq q) rfl) (pkeep_pl x)
    (pkeep_ctr (hQ q) (Nat.zero_le _) hx))).1

end Appear

/-! ## 4. 数える -/

/-- 素の記号と、位置 c < K ごとの Forced な計数記号の列。 -/
def blist (T : Machine Q P S) (qs : List Q) (ss : List S) (cp cm : Nat) : Nat → List (KSym S)
  | 0 => ss.map .pl
  | K + 1 => blist T qs ss cp cm K ++ (ss.filter (Forced T qs cp cm K)).map (.ctr K)

theorem blist_length (cp cm : Nat) : ∀ K, (blist T qs ss cp cm K).length = ss.length + lb T qs ss cp cm K
  | 0 => by simp [blist, lb]
  | K + 1 => by simp only [blist, lb, List.length_append, List.length_map, blist_length cp cm K]; omega

theorem mem_blist {cp cm : Nat} {σ : KSym S} : ∀ {K}, σ ∈ blist T qs ss cp cm K →
    (∃ x ∈ ss, σ = .pl x) ∨ (∃ c x, c < K ∧ x ∈ ss ∧ Forced T qs cp cm c x = true ∧ σ = .ctr c x)
  | 0, h => by
    simp only [blist, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h; exact .inl ⟨x, hx, rfl⟩
  | K + 1, h => by
    simp only [blist, List.mem_append, List.mem_map, List.mem_filter] at h
    rcases h with h | ⟨x, ⟨hx, hf⟩, rfl⟩
    · rcases mem_blist h with h | ⟨c, x, hc, hx, hf, e⟩
      · exact .inl h
      · exact .inr ⟨c, x, by omega, hx, hf, e⟩
    · exact .inr ⟨K, x, by omega, hx, hf, rfl⟩

theorem blist_nodup (hss : ss.Nodup) (cp cm : Nat) : ∀ K, (blist T qs ss cp cm K).Nodup
  | 0 => nodup_map_of_inj _ hss (fun a _ b _ h => by cases h; rfl)
  | K + 1 => by
    refine List.nodup_append.mpr ⟨blist_nodup hss cp cm K,
      nodup_map_of_inj _ (nodup_filter _ hss) (fun a _ b _ h => by cases h; rfl), ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    rcases mem_blist ha with ⟨y, _, h⟩ | ⟨c, y, hc, _, _, h⟩
    · cases h
    · cases h; omega

/-- **記号数の下界（一般）**: `Good` なブロック分け L で、方向 R のブロックが高々 cp 個・L が高々 cm 個
    なら、`spconv T L qs ss` の規則の記号をすべて含むどのリスト A も、どの K でも
    |A| ≥ |ss| + lb(K)。 -/
theorem pure_alphabet_ge (hQ : ∀ q, q ∈ qs) (hqn : qs.Nodup) (hS : ∀ s, s ∈ ss) (hss : ss.Nodup)
    (hG : Good T L) {cp cm : Nat} (hp : nblk L .R ≤ cp) (hm : nblk L .L ≤ cm)
    (hall : ∀ x ∈ ss, ∃ q, needB T q x = true)
    {A : List (KSym S)} (hA : Covers (spconv T L qs ss) A) (K : Nat) :
    ss.length + lb T qs ss cp cm K ≤ A.length := by
  rw [← blist_length cp cm K]
  refine length_le_of_nodup_subset (blist_nodup hss cp cm K) (fun σ hσ => ?_)
  rcases mem_blist hσ with ⟨x, hx, rfl⟩ | ⟨c, x, _, _, hf, rfl⟩
  · obtain ⟨q, hq⟩ := hall x hx
    exact pl_in hS hQ hG hA hq
  · obtain ⟨q, _, hc, hq⟩ := forced_level hG hqn hp hm hf
    exact ctr_in hS hQ hG hA hc hq

/-- ブロック数の分け方: 方向 R と L のブロック数の和は nb 以下で、状態のある方向にはブロックがある。 -/
theorem nblk_sum (L : Layout Q) : nblk L .R + nblk L .L ≤ L.nb := by
  unfold nblk
  have h := length_filter_split (fun b => decide (L.bd b = .R)) (List.range L.nb)
  have : ((List.range L.nb).filter (fun b => decide (L.bd b = .L))).length ≤
      ((List.range L.nb).filter (fun b => !decide (L.bd b = .R))).length :=
    length_le_of_nodup_subset (nodup_filter _ List.nodup_range) (fun b hb => by
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      simp [hb.1, hb.2])
  simp only [List.length_range] at h
  omega

theorem nblk_pos (hG : Good T L) {q : Q} {d : Dir} (hq : dir T q = d) : 1 ≤ nblk L d := by
  unfold nblk
  have : L.blk q ∈ (List.range L.nb).filter (fun b => decide (L.bd b = d)) := by
    simp [hG.nbq q, (hG.pure q).trans hq]
  exact List.length_pos_of_mem this

end URTM.PureOpt
