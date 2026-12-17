/-
  URTM(4,48)（ε 逆向きの 4 状態化 ∘ URTM(10,8)、`URTM.Gen.KE10_8`）の記号数 48 が、
  **ε 逆向きの 4 状態化の族の中で最小**であること。

  族（`EpsOpt` の冒頭）: (10,8) の状態への番号付け `off` と計数の最大値 `M` を `EGood T off M`
  （向きごとに単射、値は 1..M）の範囲で任意に選び、構文的に要る規則 `enb T off qs'` だけを置いた
  `econvWith T off M ss (enb T off qs')`。番兵 σ₊ = 1・σ₋ = M、ε₊ = +1・ε₋ = −1 は固定。
  (4,48) はこの族の 1 点（`attained`）。

  証明は表を使わない一般の議論（`EpsOpt.alphabet_ge`）: (10,8) には、8 記号すべてを読むか書く状態が
  Q₊ に 3 つ（copy_y_1_・copy_n_1_・copy_end_）、Q₋ に 2 つ（copy_y_2_・copy_n_2_）あり、Q₊ は 5 状態
  なので M ≥ 5。よって記号数 ≥ 8·(1 + min(M, 3 + 2)) = 48。

  主張しないこと: 番兵を端以外に置く・ε を同じ向きにする・範囲を分ける等の、この族の外の設計
  （docs/20 §1 の一般の枠組みの残り）。そちらの最小値は CP-SAT の OPTIMAL（証明ログなし）に依る。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.Gen.KE10_8
import URTM.EpsOpt

namespace URTM.Opt4_48

open URTM URTM.KState URTM.KStateEps URTM.EpsOpt URTM.Gen.K10_8
open URTM.Gen.KE10_8 (qsE hQE)

/-- 満の状態（8 記号すべてを読むか書く）: Q₊ に copy_y_1_ = q5・copy_n_1_ = q7・copy_end_ = q9、
    Q₋ に copy_y_2_ = q6・copy_n_2_ = q8。Q₊ は 5 状態。 -/
theorem facts :
    (∀ q ∈ [St.q5, .q7, .q9], dir T q = .R ∧ Full T ss q) ∧
    (∀ q ∈ [St.q6, .q8], dir T q = .L ∧ Full T ss q) ∧
    (plusList T qs).length = 5 ∧ (∀ q ∈ plusList T qs, dir T q = .R) ∧ (plusList T qs).Nodup ∧
    ss.Nodup ∧ ss.length = 8 := by
  unfold Full; decide +kernel

/-- **下界**: 族のどの番号付け `off`・最大値 `M`・状態の列挙 `qs'` でも、
    `econvWith T off M ss (enb T off qs')` の規則の記号をすべて含むリスト A は 48 要素以上。 -/
theorem optimal_all (off : St → Nat) (M : Nat) (hG : EGood T off M) (qs' : List St)
    (hQ' : ∀ q, q ∈ qs') (A : List (KSym Sy)) (hA : Covers (econvWith T off M ss (enb T off qs')) A) :
    48 ≤ A.length := by
  obtain ⟨hp, hm, h5, hpd, hpn, hss, h8⟩ := facts
  have hM : 5 ≤ M := h5 ▸ M_ge hG hpn hpd
  have := alphabet_ge hQ' hS hss hG (Fp := [.q5, .q7, .q9]) (Fm := [.q6, .q8]) (by decide) (by decide)
    (fun q h => (hp q h).1) (fun q h => (hm q h).1) (fun q h => (hp q h).2) (fun q h => (hm q h).2)
    (.inl (by decide)) hA
  simp only [List.length_cons, List.length_nil, h8] at this
  have : min M 5 = 5 := Nat.min_eq_right hM
  omega

/-- **到達**: (4,48) の T' = `econv T qsE ss` はこの族の 1 点で、記号は 48 要素の `symUniverse 5 ss` に収まる。 -/
theorem attained :
    econv T qsE ss = econvWith T (ecanonOff T qsE) (emax T qsE) ss (enb T (ecanonOff T qsE) qsE) ∧
    EGood T (ecanonOff T qsE) (emax T qsE) ∧
    Covers (econv T qsE ss) (symUniverse 5 ss) ∧ (symUniverse 5 ss).length = 48 := by
  obtain ⟨-, -, -, -, -, -, hsym, -⟩ := econv_main (ss := ss) hW hD hR hQE hS
  obtain ⟨hM, h48, -⟩ := URTM.Gen.KE10_8.card
  rw [hM] at hsym
  exact ⟨rfl, ecanon_good hQE, hsym, h48⟩

/-- 最小値はちょうど 48。 -/
theorem optimal :
    (∀ off M, EGood T off M → ∀ qs', (∀ q, q ∈ qs') → ∀ A : List (KSym Sy),
      Covers (econvWith T off M ss (enb T off qs')) A → 48 ≤ A.length) ∧
    (∃ off M, EGood T off M ∧ Covers (econvWith T off M ss (enb T off qsE)) (symUniverse 5 ss) ∧
      (symUniverse 5 ss).length = 48) :=
  ⟨optimal_all, ⟨_, _, attained.2.1, attained.1 ▸ attained.2.2.1, attained.2.2.2⟩⟩

end URTM.Opt4_48
