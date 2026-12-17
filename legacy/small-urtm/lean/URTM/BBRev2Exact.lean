import URTM.BBRev2ExactLower
import URTM.BBRev2HaltRootSmall
import URTM.BBRev2HaltRight
import URTM.BBRev2Transfer

namespace URTM.TwoState

/-- Every halting blank run of a reversible two-state L/R transition table
takes at most `bbrev2SharpBound m` steps, counting the final failed lookup. -/
theorem bbrev2_exact_upper (tbl : List Quint) {m T : Nat} (hm : 1 ≤ m)
    (hrev : reversible tbl = true) (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1)
    (hnz : ∀ r ∈ tbl, r.d ≠ Dir.Z) (hcl : QClosed tbl m)
    (hRun : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) : T + 1 ≤ bbrev2SharpBound m := by
  apply bbrev2_sharp_of_normalized _ tbl hm hrev hst hnz hcl hRun
  intro π width steps hwidth hZ hRev hClosed hNormalized
  have hwidthPos : 1 ≤ width := by omega
  rcases hNormalized.halt_pos_zero_or_one hZ rfl rfl (fun _ => rfl) with hroot | hright
  · exact hNormalized.root_sharp_bound_all hZ hRev hwidthPos hClosed rfl rfl (fun _ => rfl) hroot
  · exact hNormalized.cell_one_stop_sharp hZ hRev hwidthPos hClosed rfl rfl (fun _ => rfl) hright

/-- The upper bound holds for all eligible tables and is attained by a
deterministic reversible table with current and next states in `{0,1}`. -/
theorem bbrev2_exact {m : Nat} (hm : 1 ≤ m) :
    (∀ (tbl : List Quint) (T : Nat), reversible tbl = true →
      (∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) → (∀ r ∈ tbl, r.d ≠ Dir.Z) → QClosed tbl m →
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T → T + 1 ≤ bbrev2SharpBound m) ∧
    (∃ (tbl : List Quint) (T : Nat), reversible tbl = true ∧ deterministic tbl = true ∧
      (∀ r ∈ tbl, r.p = 0 ∨ r.p = 1) ∧ (∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ QClosed tbl m ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T ∧ T + 1 = bbrev2SharpBound m) := by
  exact ⟨fun tbl _ hrev hst hnz hcl hRun => bbrev2_exact_upper tbl hm hrev hst hnz hcl hRun,
    bbrev2_exact_lower hm⟩

#print axioms bbrev2_exact_upper
#print axioms bbrev2_exact

end URTM.TwoState
