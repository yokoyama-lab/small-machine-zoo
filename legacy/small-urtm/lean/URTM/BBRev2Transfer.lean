import URTM.BBRev2Upper
import URTM.BBRev2Budgets
import URTM.BBRev2One

namespace URTM.TwoState

/-- Transfer a sharp bound for blank left-oriented runs to the original transition
table model. The one-symbol boundary is handled directly in that model. -/
theorem bbrev2_sharp_of_normalized
    (bound : ∀ {π : Rule} {m T : Nat}, 2 ≤ m → NoZ π → Rev π → Closed π m →
      HaltRun π ⟨blankT, 0, Dir.L⟩ T → T + 1 ≤ bbrev2SharpBound m)
    (tbl : List Quint) {m T : Nat} (hm : 1 ≤ m) (hrev : reversible tbl = true)
    (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) (hnz : ∀ r ∈ tbl, r.d ≠ Dir.Z)
    (hcl : QClosed tbl m) (hRun : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) :
    T + 1 ≤ bbrev2SharpBound m := by
  by_cases hone : m = 1
  · subst m
    exact bbrev2_one_step_bound hst hcl hRun
  have hm2 : 2 ≤ m := by omega
  rcases table_reduce tbl hrev hst hnz hcl hRun with hmono | ⟨π, d, hZ, hRev, hClosed, hdZ, hDir⟩
  · have hproduct : 2 * 3 ≤ m * (m + 1) := Nat.mul_le_mul hm2 (by omega)
    have hleft : m * (m + 1) ≤ bbrev2SharpBound m := Nat.le_max_left ..
    omega
  · cases d with
    | L => exact bound hm2 hZ hRev hClosed hDir
    | Z => exact (hdZ rfl).elim
    | R =>
      have hmir : HaltRun (mirπ π) ⟨blankT, 0, Dir.L⟩ T := hDir.mir
      exact bound hm2 (NoZ_mir hZ) (Rev_mir hRev) (Closed_mir hClosed) hmir

#print axioms bbrev2_sharp_of_normalized

end URTM.TwoState
