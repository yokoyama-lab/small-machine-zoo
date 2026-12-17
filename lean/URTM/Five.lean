/-
  docs/20 §3 の「H と D の併合は不可能」を、Morita の 6 台（(10,8)・(13,7)・(15,6)・(17,5)・(24,4)・(32,3)）に
  両方向で適用する（一般定理は `KState5.hd_merge_impossible`）。各機械・各方向で、共通に読む記号をもつ
  相異なる 2 状態があること（`SharedRead`）をカーネルの `decide` で確かめる。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.Gen.K10_8
import URTM.Gen.K13_7
import URTM.Gen.K15_6
import URTM.Gen.K17_5
import URTM.Gen.K24_4
import URTM.Gen.K32_3
import URTM.KState5

set_option maxRecDepth 100000

namespace URTM.Five

open URTM URTM.KState URTM.KState5

theorem shared10_8 : SharedRead URTM.Gen.K10_8.T URTM.Gen.K10_8.qs URTM.Gen.K10_8.ss .L ∧ SharedRead URTM.Gen.K10_8.T URTM.Gen.K10_8.qs URTM.Gen.K10_8.ss .R := by
  decide +kernel

/-- (10,8): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible10_8 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K10_8.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K10_8.T v σ ε) (Mc : Machine K URTM.Gen.K10_8.Ps (FSym URTM.Gen.K10_8.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K10_8.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared10_8.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared10_8.2 cls hHD hO v σ ε hA Mc hMc

theorem shared13_7 : SharedRead URTM.Gen.K13_7.T URTM.Gen.K13_7.qs URTM.Gen.K13_7.ss .L ∧ SharedRead URTM.Gen.K13_7.T URTM.Gen.K13_7.qs URTM.Gen.K13_7.ss .R := by
  decide +kernel

/-- (13,7): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible13_7 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K13_7.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K13_7.T v σ ε) (Mc : Machine K URTM.Gen.K13_7.Ps (FSym URTM.Gen.K13_7.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K13_7.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared13_7.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared13_7.2 cls hHD hO v σ ε hA Mc hMc

theorem shared15_6 : SharedRead URTM.Gen.K15_6.T URTM.Gen.K15_6.qs URTM.Gen.K15_6.ss .L ∧ SharedRead URTM.Gen.K15_6.T URTM.Gen.K15_6.qs URTM.Gen.K15_6.ss .R := by
  decide +kernel

/-- (15,6): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible15_6 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K15_6.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K15_6.T v σ ε) (Mc : Machine K URTM.Gen.K15_6.Ps (FSym URTM.Gen.K15_6.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K15_6.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared15_6.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared15_6.2 cls hHD hO v σ ε hA Mc hMc

theorem shared17_5 : SharedRead URTM.Gen.K17_5.T URTM.Gen.K17_5.qs URTM.Gen.K17_5.ss .L ∧ SharedRead URTM.Gen.K17_5.T URTM.Gen.K17_5.qs URTM.Gen.K17_5.ss .R := by
  decide +kernel

/-- (17,5): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible17_5 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K17_5.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K17_5.T v σ ε) (Mc : Machine K URTM.Gen.K17_5.Ps (FSym URTM.Gen.K17_5.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K17_5.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared17_5.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared17_5.2 cls hHD hO v σ ε hA Mc hMc

theorem shared24_4 : SharedRead URTM.Gen.K24_4.T URTM.Gen.K24_4.qs URTM.Gen.K24_4.ss .L ∧ SharedRead URTM.Gen.K24_4.T URTM.Gen.K24_4.qs URTM.Gen.K24_4.ss .R := by
  decide +kernel

/-- (24,4): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible24_4 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K24_4.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K24_4.T v σ ε) (Mc : Machine K URTM.Gen.K24_4.Ps (FSym URTM.Gen.K24_4.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K24_4.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared24_4.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared24_4.2 cls hHD hO v σ ε hA Mc hMc

theorem shared32_3 : SharedRead URTM.Gen.K32_3.T URTM.Gen.K32_3.qs URTM.Gen.K32_3.ss .L ∧ SharedRead URTM.Gen.K32_3.T URTM.Gen.K32_3.qs URTM.Gen.K32_3.ss .R := by
  decide +kernel

/-- (32,3): どちらの方向 d でも、H_d と D^d を併合した枠組みの機械は、どんな v・σ・ε でも決定的でない。 -/
theorem hd_impossible32_3 {K : Type} [DecidableEq K] (d : URTM.Dir) (hd : d = .L ∨ d = .R) (cls : Role → K)
    (hHD : cls (.H d) = cls (.D d)) (hO : ∀ d', cls (.O d) ≠ cls (.H d')) (v : URTM.Gen.K32_3.St → Int)
    (σ ε : URTM.Dir → Int) (hA : Admissible URTM.Gen.K32_3.T v σ ε) (Mc : Machine K URTM.Gen.K32_3.Ps (FSym URTM.Gen.K32_3.Sy))
    (hMc : ∀ ρ, Forced URTM.Gen.K32_3.T cls v σ ε ρ → ρ ∈ Mc) : ¬ Deterministic Mc := by
  rcases hd with rfl | rfl
  · exact hd_merge_impossible shared32_3.1 cls hHD hO v σ ε hA Mc hMc
  · exact hd_merge_impossible shared32_3.2 cls hHD hO v σ ε hA Mc hMc

end URTM.Five
