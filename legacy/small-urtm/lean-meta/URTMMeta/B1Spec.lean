/-
  **B1 の否定を `Spec.lean` の言葉だけで述べたもの**（論文の図に載せる形）。

  主定理 `URTM.Spec.no_two_state_simulates_some_RTM` の文に現れる `Deterministic`・`Reversible`・
  `TwoStateRTM`・`Simulates` はすべて `URTM.Spec` の定義（Prop、1 歩は関係、Def. 5.8 の TM どうしの形）。
  証明は `B1.lean` の可逆な表 `revU`（`RevHist.lean` の可逆化を `tblU` に当てたもの）と、
  `SpecThm.lean` の橋（`simulates_halting_computable`・`halts_toID_iff`・`isIDOf_of_IDOf`）でつなぐ。
-/
import URTMMeta.SpecThm
import URTMMeta.B1

namespace URTM.Spec
open URTM URTM.TwoState URTM.Meta

/-- `revU` は仕様の意味で決定的（Def. 5.3）。 -/
theorem revU_Deterministic : Deterministic revU := revT_det tblU

/-- `revU` は仕様の意味で可逆（Def. 5.4）。 -/
theorem revU_Reversible : Reversible revU := fun r₁ h₁ r₂ h₂ hne hq =>
  let ⟨hd, ht⟩ := revT_rev tblU r₁ h₁ r₂ h₂ hq
  ⟨hd, fun e => hne (ht e)⟩

/-- 仕様の意味で、`revU` の停止問題は ID(`revU`) の上で決定不能。 -/
theorem revU_halting_undecidable :
    ¬ ∃ f : Code → Bool, Computable f ∧
      ∀ a, IsIDOf revU (toID 0 a) → (Halts revU (toID 0 a) ↔ f a = true) := by
  rintro ⟨f, hf, hfe⟩
  apply tblU_undecidable
  refine ComputablePred.computable_iff.mpr ⟨fun x => f (zidR x), hf.comp zidR_primrec.to_comp, ?_⟩
  funext x
  apply propext
  rw [← revU_halts_iff_tblU, ← halts_toID_iff revU_Deterministic 0]
  exact hfe (zidR x) (isIDOf_of_IDOf (IDOf_revU_zidR x) 0)

/-- **定理（Morita B1 の否定的解決。`Spec.lean` の言葉だけで述べる）**:
    決定的かつ可逆な 1 テープ五つ組 TM `T` で、どの 2 状態の RTM にも模倣されないものがある。 -/
theorem no_two_state_simulates_some_RTM :
    ∃ T : List Quint, Deterministic T ∧ Reversible T ∧
      ∀ (U : List Quint) (q₀ q₁ qf : ℕ), TwoStateRTM U q₀ q₁ qf → ¬ Simulates U T :=
  ⟨revU, revU_Deterministic, revU_Reversible, fun _ _ _ _ hU hs =>
    revU_halting_undecidable (simulates_halting_computable hU hs)⟩

end URTM.Spec
