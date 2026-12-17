/-
  役割の併合による k 状態化の枠組み（docs/20_five_state_2026-09-28.md §1）と、
  **H_d と D^d を併合すると決定的にできない**こと（docs/20 §3 の証明書を一般に）。

  枠組み: T（m 状態の可逆 TM）の状態を入る向き dir T q で Q₊（`.R`）と Q₋（`.L`）に分け、
  方向 d ごとに番号 v : Q → ℤ（同じ向きの中で単射）、番兵 σ d、向き ε d ∈ {+1, −1}
  （すべての q ∈ Q_d で ε_d·(v q − σ_d) ≥ 0）を選ぶ。変換後の状態は 6 つの役割
  H_d・O^d・D^d を類に分けたもの（`cls : Role → K`。同じ類 = 同じ状態）。
  枠組みが**要求する規則**（`Forced`）は R1〜R5:

  * R1  [H_{dir p}, [v p, s], [v q, t], d', H_{dir q}]（行き先が疑似状態 h なら [.., t, d', h]）  T の各規則
  * R2  [H_d, s₂, [σ_d, s₂], e, O^d]                s₂ ∈ reads(q)、q ∈ Q_d
  * R3  [O^d, [i, t], [i − ε_d, t], d, D^d]         i ∈ (σ_d, v q]（ε_d の向きで）、t ∈ W(q)
  * R4  [O^d, [σ_d, t], t, d, H_d]                  t ∈ W(q)
  * R5  [D^d, [j, s₂], [j + ε_d, s₂], e, O^d]       j ∈ [σ_d, v q)（ε_d の向きで）、s₂ ∈ reads(q)

  主定理 `hd_merge_not_det`: cls(H_d) = cls(D^d) で、O^d の類がどの H の類とも異なるなら、
  Q_d に共通に読む記号 x をもつ相異なる 2 状態がある限り、どんな v・σ・ε を選んでも、
  `Forced` の規則をすべて含む機械（枠組みが作る機械そのもの、およびそれに規則を足したもの）は
  決定的でない。番兵に近い方を a とすると、R1（a が x を読む規則）と R5（遠い方 b の往復で
  値 v a を通る）が同じ (状態, [v a, x]) を読み、行き先の類が違う。

  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.KStateEps

namespace URTM.KState5

set_option linter.unusedSectionVars false

open URTM (Dir)
open URTM.KState
open URTM.KStateEps (readB writeB)

variable {Q P S K : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq S] [DecidableEq K]

/-- 役割。d は方向（`.R` = Q₊ 側、`.L` = Q₋ 側）。 -/
inductive Role where
  | H (d : Dir)
  | O (d : Dir)
  | D (d : Dir)
  deriving DecidableEq

/-- 計数値が整数の記号（素の記号 s と計数記号 [i, s]）。 -/
inductive FSym (S : Type) where
  | pl (s : S)
  | ctr (i : Int) (s : S)
  deriving DecidableEq

/-- 枠組みが要求する規則（docs/20 §1 の R1〜R5）。 -/
inductive Forced (T : Machine Q P S) (cls : Role → K) (v : Q → Int) (σ ε : Dir → Int) :
    Rule K P (FSym S) → Prop
  | r1go (p : Q) (s t : S) (d' : Dir) (q : Q) : (⟨p, s, t, d', .go q⟩ : Rule Q P S) ∈ T →
      Forced T cls v σ ε ⟨cls (.H (dir T p)), .ctr (v p) s, .ctr (v q) t, d', .go (cls (.H (dir T q)))⟩
  | r1halt (p : Q) (s t : S) (d' : Dir) (h : P) : (⟨p, s, t, d', .halt h⟩ : Rule Q P S) ∈ T →
      Forced T cls v σ ε ⟨cls (.H (dir T p)), .ctr (v p) s, .pl t, d', .halt h⟩
  | r2 (q : Q) (s : S) : readB T q s = true →
      Forced T cls v σ ε ⟨cls (.H (dir T q)), .pl s, .ctr (σ (dir T q)) s, opp (dir T q),
        .go (cls (.O (dir T q)))⟩
  | r3 (q : Q) (i : Int) (t : S) : writeB T q t = true →
      0 < ε (dir T q) * (i - σ (dir T q)) → 0 ≤ ε (dir T q) * (v q - i) →
      Forced T cls v σ ε ⟨cls (.O (dir T q)), .ctr i t, .ctr (i - ε (dir T q)) t, dir T q,
        .go (cls (.D (dir T q)))⟩
  | r4 (q : Q) (t : S) : writeB T q t = true →
      Forced T cls v σ ε ⟨cls (.O (dir T q)), .ctr (σ (dir T q)) t, .pl t, dir T q,
        .go (cls (.H (dir T q)))⟩
  | r5 (q : Q) (j : Int) (s : S) : readB T q s = true →
      0 ≤ ε (dir T q) * (j - σ (dir T q)) → 0 < ε (dir T q) * (v q - j) →
      Forced T cls v σ ε ⟨cls (.D (dir T q)), .ctr j s, .ctr (j + ε (dir T q)) s, opp (dir T q),
        .go (cls (.O (dir T q)))⟩

/-- 番号付けの条件（枠組みの許す v・σ・ε）。 -/
structure Admissible (T : Machine Q P S) (v : Q → Int) (σ ε : Dir → Int) : Prop where
  eps : ∀ d, ε d = 1 ∨ ε d = -1
  side : ∀ q, 0 ≤ ε (dir T q) * (v q - σ (dir T q))
  inj : ∀ a b, dir T a = dir T b → v a = v b → a = b

theorem readB_rule {T : Machine Q P S} {q : Q} {x : S} (h : readB T q x = true) :
    ∃ r ∈ T, r.p = q ∧ r.s = x := by
  unfold readB at h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨r, hr, h⟩

/-- **H_d と D^d の併合は決定的にできない**（一般）。 -/
theorem hd_merge_not_det {T : Machine Q P S} {cls : Role → K} {v : Q → Int} {σ ε : Dir → Int}
    (hA : Admissible T v σ ε) {d : Dir} (hHD : cls (.H d) = cls (.D d))
    (hO : ∀ d', cls (.O d) ≠ cls (.H d'))
    {q q' : Q} (hq : dir T q = d) (hq' : dir T q' = d) (hne : q ≠ q') {x : S}
    (hx : readB T q x = true) (hx' : readB T q' x = true)
    {Mc : Machine K P (FSym S)} (hMc : ∀ ρ, Forced T cls v σ ε ρ → ρ ∈ Mc) :
    ¬ Deterministic Mc := by
  intro hD
  -- 番兵に近い方 a と遠い方 b
  have key : ∀ a b, dir T a = d → dir T b = d → readB T a x = true → readB T b x = true →
      ε d * (v a - σ d) < ε d * (v b - σ d) → False := by
    intro a b ha hb hxa hxb hlt
    have hsa := hA.side a
    rw [ha] at hsa
    obtain ⟨r, hr, hrp, hrs⟩ := readB_rule hxa
    have h5 : Forced T cls v σ ε ⟨cls (.D d), .ctr (v a) x, .ctr (v a + ε d) x, opp d,
        .go (cls (.O d))⟩ := by
      have := Forced.r5 (cls := cls) (v := v) (σ := σ) (ε := ε) b (v a) x hxb
        (by rw [hb]; exact hsa) (by rw [hb]; rcases hA.eps d with e | e <;> rw [e] at hlt ⊢ <;> omega)
      rwa [hb] at this
    obtain ⟨p, s, t, d', tg⟩ := r
    simp only at hrp hrs
    subst hrp hrs
    cases tg with
    | go r' =>
      have h1 := Forced.r1go (cls := cls) (v := v) (σ := σ) (ε := ε) _ _ t d' r' hr
      rw [ha] at h1
      refine hD _ (hMc _ h1) _ (hMc _ h5) ?_ hHD rfl
      intro e; simp only [Rule.mk.injEq, Tgt.go.injEq] at e; exact hO _ e.2.2.2.2.symm
    | halt h =>
      have h1 := Forced.r1halt (cls := cls) (v := v) (σ := σ) (ε := ε) _ _ t d' h hr
      rw [ha] at h1
      refine hD _ (hMc _ h1) _ (hMc _ h5) ?_ hHD rfl
      intro e; simp at e
  have hv : v q ≠ v q' := fun e => hne (hA.inj q q' (hq.trans hq'.symm) e)
  rcases hA.eps d with e | e
  · by_cases hlt : v q < v q'
    · exact key q q' hq hq' hx hx' (by rw [e]; omega)
    · exact key q' q hq' hq hx' hx (by rw [e]; omega)
  · by_cases hlt : v q < v q'
    · exact key q' q hq' hq hx' hx (by rw [e]; omega)
    · exact key q q' hq hq' hx hx' (by rw [e]; omega)

/-- 仮定の有限検査用: Q_d に共通に読む記号をもつ相異なる 2 状態がある。 -/
def SharedRead (T : Machine Q P S) (qs : List Q) (ss : List S) (d : Dir) : Prop :=
  ∃ q ∈ qs, ∃ q' ∈ qs, q ≠ q' ∧ dir T q = d ∧ dir T q' = d ∧ ∃ x ∈ ss, readB T q x = true ∧ readB T q' x = true

instance (T : Machine Q P S) (qs : List Q) (ss : List S) (d : Dir) : Decidable (SharedRead T qs ss d) := by
  unfold SharedRead; infer_instance

/-- 具体の機械への適用形: SharedRead が成り立つ方向 d では、H_d と D^d の併合（O^d はどの H とも別の類）は、
    どの v・σ・ε でも決定的な機械を与えない。 -/
theorem hd_merge_impossible {T : Machine Q P S} {qs : List Q} {ss : List S} {d : Dir}
    (hSR : SharedRead T qs ss d) (cls : Role → K) (hHD : cls (.H d) = cls (.D d))
    (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : Q → Int) (σ ε : Dir → Int) (hA : Admissible T v σ ε)
    (Mc : Machine K P (FSym S)) (hMc : ∀ ρ, Forced T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  obtain ⟨q, _, q', _, hne, hq, hq', x, _, hx, hx'⟩ := hSR
  exact hd_merge_not_det hA hHD hO hq hq' hne hx hx' hMc

end URTM.KState5
