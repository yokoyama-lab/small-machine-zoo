/-
  ε 逆向きの 4 状態化（`KStateEps.econvWith`）の記号数の**下界**（一般の補題）。

  族: 元機械 T（ZeroShiftHalts・可逆）に対し、番号付け `off : Q → Nat` と計数の最大値 `M` を
  `EGood T off M`（向きごとに単射、値は 1..M）の範囲で**任意に**選び、構文的に要る規則
  `enb T off qs` だけを置いた機械 `econvWith T off M ss (enb T off qs)`。番兵は σ₊ = 1・σ₋ = M、
  ε₊ = +1・ε₋ = −1 で固定（`KStateEps` の設計そのもの）。標準の `econv T qs ss` はこの族の 1 点。

  記号数の定義: 規則が読む・書く記号をすべて含むリスト A（アルファベット）の長さ。
  A の取り方には何も仮定しない（`symUniverse` や `sparseUniverse` に限らず、重複も許す）。

  主張（`alphabet_ge`）: 「すべての記号 x を読むか書く」状態（満の状態）を Q₊ から Fp、Q₋ から Fm
  だけ取れれば、|A| ≥ |ss|·(1 + min(M, |Fp| + |Fm|))。

  理由: Q₊ の状態 q は計数値 1..off q のすべてで need(q) の計数記号を使い（往復で σ₊ = 1 まで運ぶ）、
  Q₋ の状態 q は off q..M のすべてで使う。Fp の値の最大を a、Fm の値の最小を b とすると、値
  [1, a] ∪ [b, M] のすべての i で [i, x] がすべての x について現れる。2 区間が重なるか接すれば
  1..M 全部（M 個）、離れていれば Fp の値と Fm の値はすべて異なり、合わせて |Fp| + |Fm| 個以上。
  加えて `alphabet_M_ge`: 同じ向きの状態は値が異なるので M ≥ |L|（L は同じ向きの状態の重複ない列）。

  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.KStateEps

namespace URTM.EpsOpt

set_option linter.unusedSectionVars false

open URTM (Dir)
open URTM.KState
open URTM.KStateEps

variable {Q P S : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq S]

/-! ## 1. リストの鳩の巣 -/

/-- 重複のない l₁ が l₂ に含まれるなら |l₁| ≤ |l₂|。 -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l₂, hn, hs => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have ha2 : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have ih := length_le_of_nodup_subset (l₂ := l₂.erase a) hl (fun x hx => by
      have hxa : x ≠ a := fun e => ha (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha2] at ih
    have : 0 < l₂.length := List.length_pos_of_mem ha2
    simp only [List.length_cons]; omega

/-- 単射な写像の像は重複しない（l 上で単射なら）。 -/
theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hn, hi => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hl
      (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ha (hi b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) he ▸ hb)

/-! ## 2. 記号の出現 -/

/-- 機械 Mc の規則の読む・書く記号がすべて A に入る（A は Mc のアルファベット）。 -/
def Covers {St : Type} (Mc : Machine St P (KSym S)) (A : List (KSym S)) : Prop :=
  ∀ ρ ∈ Mc, ρ.s ∈ A ∧ ρ.t ∈ A

variable {T : Machine Q P S} {off : Q → Nat} {M : Nat} {ss : List S} {qs : List Q}

theorem enb_true {k : Slot} {x : S} {q : Q} (hQ : ∀ q, q ∈ qs)
    (h : enb T off [q] k x = true) : enb T off qs k x = true := by
  cases k <;> simp only [enb, List.any_cons, List.any_nil, Bool.or_false] at h ⊢ <;>
    exact List.any_eq_true.2 ⟨q, hQ q, h⟩

section Appear
variable (hQ : ∀ q, q ∈ qs) (hS : ∀ s, s ∈ ss) (hG : EGood T off M) {A : List (KSym S)}
  (hA : Covers (econvWith T off M ss (enb T off qs)) A)
include hQ hS hG hA

/-- 1 本の往復規則の記号が A に入る。 -/
theorem slot_in {k : Slot} (hk : SlotOK M k) {x : S} (q : Q)
    (hx : (enb T off [q] k x) = true) :
    (slotRule (P := P) M k x).s ∈ A ∧ (slotRule (P := P) M k x).t ∈ A :=
  hA _ (mem_slot hS hk (enb_true hQ (q := q) hx))

/-- 素の記号: 読むか書く状態があれば `pl x` は A に入る。 -/
theorem pl_in (q : Q) (x : S) (hx : readB T q x = true ∨ writeB T q x = true) : KSym.pl x ∈ A := by
  have hM : 1 ≤ M := Nat.le_trans (hG.rng q).1 (hG.rng q).2
  rcases dir_cases T q with hd | hd <;> rcases hx with hx | hx
  · exact (slot_in hQ hS hG hA (x := x) (k := .r2m) hM q (by simp [enb, hd, hx])).1
  · exact (slot_in hQ hS hG hA (x := x) (k := .r4m) hM q (by simp [enb, hd, hx])).2
  · exact (slot_in hQ hS hG hA (x := x) (k := .r2p) hM q (by simp [enb, hd, hx])).1
  · exact (slot_in hQ hS hG hA (x := x) (k := .r4p) hM q (by simp [enb, hd, hx])).2

/-- Q₊ の状態 q が x を読むか書くなら、1 ≤ i ≤ off q のすべてで `[i, x]` は A に入る。 -/
theorem ctr_in_plus (q : Q) (hd : dir T q = .R) (x : S)
    (hx : readB T q x = true ∨ writeB T q x = true) {i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ off q) :
    KSym.ctr i x ∈ A := by
  have hM : off q ≤ M := (hG.rng q).2
  rcases hx with hx | hx
  · by_cases e : i = 1
    · subst e
      exact (slot_in hQ hS hG hA (x := x) (k := .r2p) (by show 1 ≤ M; omega) q (by simp [enb, hd, hx])).2
    · have := (slot_in hQ hS hG hA (x := x) (k := .inc (i - 1)) (by show 1 ≤ i - 1 ∧ i - 1 < M; omega) q
        (by simp [enb, hd, hx];  omega)).2
      simpa [slotRule, show i - 1 + 1 = i by omega] using this
  · by_cases e : i = 1
    · subst e
      exact (slot_in hQ hS hG hA (x := x) (k := .r4p) (by show 1 ≤ M; omega) q (by simp [enb, hd, hx])).1
    · exact (slot_in hQ hS hG hA (x := x) (k := .dec i) (by show 2 ≤ i ∧ i ≤ M; omega) q
        (by simp [enb, hd, hx]; omega)).1

/-- Q₋ の状態 q が x を読むか書くなら、off q ≤ i ≤ M のすべてで `[i, x]` は A に入る。 -/
theorem ctr_in_minus (q : Q) (hd : dir T q = .L) (x : S)
    (hx : readB T q x = true ∨ writeB T q x = true) {i : Nat} (h1 : off q ≤ i) (h2 : i ≤ M) :
    KSym.ctr i x ∈ A := by
  have hq1 : 1 ≤ off q := (hG.rng q).1
  rcases hx with hx | hx
  · by_cases e : i = M
    · subst e
      exact (slot_in hQ hS hG hA (x := x) (k := .r2m) (by show 1 ≤ i; omega) q (by simp [enb, hd, hx])).2
    · have := (slot_in hQ hS hG hA (x := x) (k := .dec (i + 1)) (by show 2 ≤ i + 1 ∧ i + 1 ≤ M; omega) q
        (by simp [enb, hd, hx]; omega)).2
      simpa [slotRule] using this
  · by_cases e : i = M
    · subst e
      exact (slot_in hQ hS hG hA (x := x) (k := .r4m) (by show 1 ≤ i; omega) q (by simp [enb, hd, hx])).1
    · exact (slot_in hQ hS hG hA (x := x) (k := .inc i) (by show 1 ≤ i ∧ i < M; omega) q
        (by simp [enb, hd, hx]; omega)).1

end Appear

/-! ## 3. 数える -/

/-- 素の記号の列と、値の列 C の各値の計数記号の列（重複なし）。 -/
def block (ss : List S) : List Nat → List (KSym S)
  | [] => ss.map .pl
  | i :: C => ss.map (.ctr i) ++ block ss C

theorem block_length (ss : List S) : ∀ C, (block ss C).length = ss.length * (1 + C.length)
  | [] => by simp [block]
  | i :: C => by
    simp only [block, List.length_append, List.length_map, block_length ss C, List.length_cons]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega

theorem mem_block {ss : List S} {σ : KSym S} :
    ∀ {C : List Nat}, σ ∈ block ss C → (∃ x ∈ ss, σ = .pl x) ∨ (∃ i ∈ C, ∃ x ∈ ss, σ = .ctr i x)
  | [], h => by
    simp only [block, List.mem_map] at h
    obtain ⟨x, hx, rfl⟩ := h; exact .inl ⟨x, hx, rfl⟩
  | i :: C, h => by
    simp only [block, List.mem_append, List.mem_map] at h
    rcases h with ⟨x, hx, rfl⟩ | h
    · exact .inr ⟨i, List.mem_cons_self .., x, hx, rfl⟩
    · rcases mem_block h with h | ⟨j, hj, x, hx, e⟩
      · exact .inl h
      · exact .inr ⟨j, List.mem_cons_of_mem _ hj, x, hx, e⟩

theorem nodup_map_ctor {ss : List S} (hss : ss.Nodup) {f : S → KSym S}
    (hf : ∀ a b, f a = f b → a = b) : (ss.map f).Nodup :=
  nodup_map_of_inj f hss (fun a _ b _ h => hf a b h)

theorem block_nodup {ss : List S} (hss : ss.Nodup) : ∀ {C : List Nat}, C.Nodup → (block ss C).Nodup
  | [], _ => nodup_map_ctor hss (fun a b h => by cases h; rfl)
  | i :: C, hC => by
    obtain ⟨hi, hC'⟩ := List.nodup_cons.mp hC
    refine List.nodup_append.mpr ⟨nodup_map_ctor hss (fun a b h => by cases h; rfl),
      block_nodup hss hC', ?_⟩
    intro a ha b hb e
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    subst e
    rcases mem_block hb with ⟨y, _, h⟩ | ⟨j, hj, y, _, h⟩
    · cases h
    · cases h; exact hi hj

/-- 素の記号がすべて、C の値の計数記号がすべて A に入るなら |A| ≥ |ss|·(1 + |C|)。 -/
theorem card_ge {A : List (KSym S)} {ss : List S} (hss : ss.Nodup) {C : List Nat}
    (hC : C.Nodup) (hpl : ∀ x ∈ ss, KSym.pl x ∈ A) (hct : ∀ i ∈ C, ∀ x ∈ ss, KSym.ctr i x ∈ A) :
    ss.length * (1 + C.length) ≤ A.length := by
  have := length_le_of_nodup_subset (block_nodup hss hC) (l₂ := A) (fun σ hσ => by
    rcases mem_block hσ with ⟨x, hx, rfl⟩ | ⟨i, hi, x, hx, rfl⟩
    · exact hpl x hx
    · exact hct i hi x hx)
  rwa [block_length] at this

/-! ## 4. 主定理 -/

/-- 状態 q は `ss` のすべての記号を読むか書く。 -/
def Full (T : Machine Q P S) (ss : List S) (q : Q) : Prop :=
  ∀ x ∈ ss, readB T q x = true ∨ writeB T q x = true

/-- 同じ向きの状態の値は異なるので、同じ向きの状態の重複ない列 L について M ≥ |L|。 -/
theorem M_ge (hG : EGood T off M) {L : List Q} (hL : L.Nodup) {d : Dir} (hd : ∀ q ∈ L, dir T q = d) :
    L.length ≤ M := by
  have hn : (L.map off).Nodup := nodup_map_of_inj off hL
    (fun a ha b hb h => hG.inj a b ((hd a ha).trans (hd b hb).symm) h)
  have := length_le_of_nodup_subset hn (l₂ := List.range' 1 M) (fun v hv => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
    have := hG.rng q
    exact List.mem_range'_1.2 ⟨this.1, by omega⟩)
  simpa using this

/-- **記号数の下界（一般）**: 族のどの番号付け `off`・最大値 `M`（`EGood`）でも、
    Q₊ の満の状態の列 Fp、Q₋ の満の状態の列 Fm について、
    `econvWith T off M ss (enb T off qs)` の規則の記号をすべて含むどのリスト A も
    （重複の有無を問わない）
    |A| ≥ |ss|·(1 + min(M, |Fp| + |Fm|))。 -/
theorem alphabet_ge (hQ : ∀ q, q ∈ qs) (hS : ∀ s, s ∈ ss) (hss : ss.Nodup) (hG : EGood T off M)
    {Fp Fm : List Q} (hFp : Fp.Nodup) (hFm : Fm.Nodup)
    (hdp : ∀ q ∈ Fp, dir T q = .R) (hdm : ∀ q ∈ Fm, dir T q = .L)
    (hfp : ∀ q ∈ Fp, Full T ss q) (hfm : ∀ q ∈ Fm, Full T ss q) (hne : Fp ≠ [] ∨ Fm ≠ [])
    {A : List (KSym S)} (hcov : Covers (econvWith T off M ss (enb T off qs)) A) :
    ss.length * (1 + min M (Fp.length + Fm.length)) ≤ A.length := by
  -- 素の記号
  have hpl : ∀ x ∈ ss, KSym.pl x ∈ A := by
    intro x hx
    rcases hne with h | h
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
      exact pl_in hQ hS hG hcov q x (hfp q hq x hx)
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
      exact pl_in hQ hS hG hcov q x (hfm q hq x hx)
  -- 覆われる値
  let cov : Nat → Bool := fun i => Fp.any (fun p => decide (i ≤ off p)) || Fm.any (fun q => decide (off q ≤ i))
  let C := (List.range' 1 M).filter cov
  have hCn : C.Nodup := List.Pairwise.filter _ (List.nodup_range' (s := 1) (n := M))
  have hct : ∀ i ∈ C, ∀ x ∈ ss, KSym.ctr i x ∈ A := by
    intro i hi x hx
    obtain ⟨hr, hc⟩ := List.mem_filter.mp hi
    rw [List.mem_range'_1] at hr
    simp only [cov, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨p, hp, h⟩ | ⟨q, hq, h⟩
    · exact ctr_in_plus hQ hS hG hcov p (hdp p hp) x (hfp p hp x hx) hr.1 h
    · exact ctr_in_minus hQ hS hG hcov q (hdm q hq) x (hfm q hq x hx) h (by omega)
  have key : min M (Fp.length + Fm.length) ≤ C.length := by
    by_cases hov : ∃ p ∈ Fp, ∃ q ∈ Fm, off q ≤ off p + 1
    · -- 2 区間が重なるか接する: 1..M 全部
      obtain ⟨p, hp, q, hq, hpq⟩ := hov
      have : C = List.range' 1 M := List.filter_eq_self.2 (fun i _ => by
        simp only [cov, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
        by_cases h : i ≤ off p
        · exact .inl ⟨p, hp, h⟩
        · exact .inr ⟨q, hq, by omega⟩)
      rw [this, List.length_range']; exact Nat.min_le_left _ _
    · -- 離れている: Fp と Fm の値はすべて異なる
      have hsep : ∀ p ∈ Fp, ∀ q ∈ Fm, off p + 1 < off q := fun p hp q hq => by
        refine Nat.lt_of_not_le (fun h => hov ⟨p, hp, q, hq, ?_⟩)
        omega
      have hn : (Fp.map off ++ Fm.map off).Nodup := by
        refine List.nodup_append.mpr ⟨nodup_map_of_inj off hFp
          (fun a ha b hb h => hG.inj a b ((hdp a ha).trans (hdp b hb).symm) h),
          nodup_map_of_inj off hFm
          (fun a ha b hb h => hG.inj a b ((hdm a ha).trans (hdm b hb).symm) h), ?_⟩
        intro a ha b hb e
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have := hsep p hp q hq; omega
      have := length_le_of_nodup_subset hn (l₂ := C) (fun v hv => by
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · rcases List.mem_append.mp hv with h | h <;> obtain ⟨q, _, rfl⟩ := List.mem_map.mp h <;>
            exact List.mem_range'_1.2 ⟨(hG.rng q).1, by have := (hG.rng q).2; omega⟩
        · simp only [cov, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          rcases List.mem_append.mp hv with h | h <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          · exact .inl ⟨q, hq, Nat.le_refl _⟩
          · exact .inr ⟨q, hq, Nat.le_refl _⟩)
      simp only [List.length_append, List.length_map] at this
      exact Nat.le_trans (Nat.min_le_right _ _) this
  have := card_ge hss hCn hpl hct
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) this

end URTM.EpsOpt
