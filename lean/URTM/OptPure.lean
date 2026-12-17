/-
  URTM(6,45)（1 ブロック 3 状態の疎版 ∘ (10,8)）と URTM(9,37)（同 ∘ (15,6)）の記号数が、
  それぞれの族で**最小**であること。

  族（`PureOpt` の冒頭）: 元機械を固定し、ブロック分け `L`（`Good T L`）を任意に選んだ疎版
  `spconv T L qs' ss`（状態数 3·nb）。
  * (6,45): 元機械 (10,8)、nb = 2（6 状態）。どのブロック分けでも記号数 ≥ 45。
  * (9,37): 元機械 (15,6)、nb = 3（9 状態）。どのブロック分けでも記号数 ≥ 37
    （方向 R のブロックが 2 つなら ≥ 6 + 31 = 37、方向 L のブロックが 2 つなら ≥ 6 + 42 = 48）。
  (6,45) と (9,37) はそれぞれこの族の 1 点（`CTSH6_45Main`・`CTSH9_37Main` の `LP`）なので、最小値はちょうど 45・37。

  証明は表を使わない数え上げ（`PureOpt.pure_alphabet_ge`）: 位置 c の計数記号 [c, x] が要ることを、
  「方向 d の状態のうち x を使わないものの数 + (d のブロック数)·c < |Q_d|」で判定し、その個数 `lb` を
  カーネルの `decide` で数える。

  主張しないこと: 元機械・ブロック数を変えた場合、ブロック分け以外の設計（計数の向き・番兵）。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.Gen.PS10_8
import URTM.Gen.PS15_6
import URTM.PureOpt

namespace URTM.OptPure

open URTM URTM.KState URTM.KStateSparse URTM.KStatePure URTM.EpsOpt URTM.PureOpt

variable {Q P S : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq S]

/-- 疎版は状態の列挙の選び方に依らない（どちらも全状態を含むなら）。 -/
theorem spconv_qs_irrel {T : Machine Q P S} {L : Layout Q} {qs₁ qs₂ : List Q} {ss : List S}
    (h₁ : ∀ q, q ∈ qs₁) (h₂ : ∀ q, q ∈ qs₂) : spconv T L qs₁ ss = spconv T L qs₂ ss := by
  have : pkeepSym T L qs₁ = pkeepSym (P := P) T L qs₂ := by
    funext σ; cases σ with
    | pl _ => rfl
    | ctr c s =>
      simp only [pkeepSym]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨q, _, h⟩ => ⟨q, h₂ q, h⟩, fun ⟨q, _, h⟩ => ⟨q, h₁ q, h⟩⟩
  unfold spconv pkeepRule; rw [this]

/-! ## (6,45) -/

namespace U6_45
open URTM.Gen.K10_8

theorem facts : qs.Nodup ∧ ss.Nodup ∧ ss.length = 8 ∧ lb T qs ss 1 1 5 = 37 ∧
    (∀ x ∈ ss, ∃ q ∈ qs, needB T q x = true) ∧ dir T .q0 = .R ∧ dir T .q1 = .L := by
  decide +kernel

/-- **(6,45) の下界**: (10,8) のどのブロック分け L（`Good`、ブロック 2 つ = 6 状態）・どの状態の列挙 qs' でも、
    疎版 `spconv T L qs' ss` の規則の記号をすべて含むリスト A は 45 要素以上。 -/
theorem optimal_all (L : Layout St) (hG : Good T L) (hnb : L.nb = 2) (qs' : List St) (hQ' : ∀ q, q ∈ qs')
    (A : List (KSym Sy)) (hA : Covers (spconv T L qs' ss) A) : 45 ≤ A.length := by
  obtain ⟨hqn, hss, h8, hlb, hall, hR, hL⟩ := facts
  rw [spconv_qs_irrel hQ' hQ] at hA
  have h1 := nblk_sum L
  have h2 := nblk_pos hG hR
  have h3 := nblk_pos hG hL
  have := pure_alphabet_ge hQ hqn hS hss hG (cp := 1) (cm := 1) (by omega) (by omega)
    (fun x hx => let ⟨q, _, h⟩ := hall x hx; ⟨q, h⟩) hA 5
  omega

/-- **到達**: `PS10_8` のブロック分け `LP`（ブロック 2 つ）はこの族の 1 点で、記号は 45 要素の `symPy` に収まる。 -/
theorem attained : Good T URTM.Gen.PS10_8.LP ∧ URTM.Gen.PS10_8.LP.nb = 2 ∧
    Covers (spconv T URTM.Gen.PS10_8.LP qs ss) URTM.Gen.PS10_8.symPy ∧ URTM.Gen.PS10_8.symPy.length = 45 := by
  refine ⟨URTM.Gen.PS10_8.hG, by decide, ?_, URTM.Gen.PS10_8.card.2.1⟩
  rw [URTM.Gen.PS10_8.spconv_eq_py]
  exact fun ρ h => ⟨(URTM.Gen.PS10_8.syms_sts ρ h).1, (URTM.Gen.PS10_8.syms_sts ρ h).2.1⟩

end U6_45

/-! ## (9,37) -/

namespace U9_37
open URTM.Gen.K15_6

theorem facts : qs.Nodup ∧ ss.Nodup ∧ ss.length = 6 ∧ lb T qs ss 2 1 7 = 31 ∧ lb T qs ss 1 2 7 = 36 ∧
    (∀ x ∈ ss, ∃ q ∈ qs, needB T q x = true) ∧ dir T .q0 = .R ∧ (∃ q ∈ qs, dir T q = .L) := by
  decide +kernel

/-- **(9,37) の下界**: (15,6) のどのブロック分け L（`Good`、ブロック 3 つ = 9 状態）・どの状態の列挙 qs' でも、
    疎版 `spconv T L qs' ss` の規則の記号をすべて含むリスト A は 37 要素以上。 -/
theorem optimal_all (L : Layout St) (hG : Good T L) (hnb : L.nb = 3) (qs' : List St) (hQ' : ∀ q, q ∈ qs')
    (A : List (KSym Sy)) (hA : Covers (spconv T L qs' ss) A) : 37 ≤ A.length := by
  obtain ⟨hqn, hss, h6, hlb1, hlb2, hall, hR, qL, -, hL⟩ := facts
  rw [spconv_qs_irrel hQ' hQ] at hA
  have h1 := nblk_sum L
  have h2 := nblk_pos hG hR
  have h3 := nblk_pos hG hL
  have hall' : ∀ x ∈ ss, ∃ q, needB T q x = true := fun x hx => let ⟨q, _, h⟩ := hall x hx; ⟨q, h⟩
  by_cases hc : nblk L .R ≤ 1
  · have := pure_alphabet_ge hQ hqn hS hss hG (cp := 1) (cm := 2) hc (by omega) hall' hA 7
    omega
  · have := pure_alphabet_ge hQ hqn hS hss hG (cp := 2) (cm := 1) (by omega) (by omega) hall' hA 7
    omega

/-- **到達**: `PS15_6` のブロック分け `LP`（ブロック 3 つ）はこの族の 1 点で、記号は 37 要素の `symPy` に収まる。 -/
theorem attained : Good T URTM.Gen.PS15_6.LP ∧ URTM.Gen.PS15_6.LP.nb = 3 ∧
    Covers (spconv T URTM.Gen.PS15_6.LP qs ss) URTM.Gen.PS15_6.symPy ∧ URTM.Gen.PS15_6.symPy.length = 37 := by
  refine ⟨URTM.Gen.PS15_6.hG, by decide, ?_, URTM.Gen.PS15_6.card.2.1⟩
  rw [URTM.Gen.PS15_6.spconv_eq_py]
  exact fun ρ h => ⟨(URTM.Gen.PS15_6.syms_sts ρ h).1, (URTM.Gen.PS15_6.syms_sts ρ h).2.1⟩

end U9_37

end URTM.OptPure
