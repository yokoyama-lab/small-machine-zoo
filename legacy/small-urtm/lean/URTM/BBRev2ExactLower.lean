import URTM.BBRev2One
import URTM.BBRevFam1

namespace URTM.TwoState

private theorem quadraticMoves {m : Nat} (hm : 4 ≤ m) :
    2 * m ^ 2 - 6 * m + 4 = 2 * ((m - 1) * (m - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.reduceMul]
  omega

private theorem familyMaxSteps {m : Nat} (hm : 4 ≤ m) :
    max (m * (m + 1) - 1) (2 * m ^ 2 - 6 * m + 4) + 1 =
      max (m * (m + 1)) (2 * ((m - 1) * (m - 2)) + 1) := by
  rw [quadraticMoves hm]
  have hpos : 0 < m * (m + 1) := Nat.mul_pos (by omega) (by omega)
  by_cases h : m * (m + 1) - 1 ≤ 2 * ((m - 1) * (m - 2))
  · rw [Nat.max_eq_right h, Nat.max_eq_right (by omega)]
  · rw [Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]
    omega

/-- Each positive alphabet width has a blank-tape run attaining the two-family maximum.
`T` counts moves, and `T + 1` includes the halting step. -/
theorem bbrev2_exact_lower {m : Nat} (hm : 1 ≤ m) :
    ∃ (tbl : List Quint) (T : Nat), reversible tbl = true ∧ deterministic tbl = true ∧
      (∀ r ∈ tbl, r.p = 0 ∨ r.p = 1) ∧ (∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ QClosed tbl m ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T ∧
      T + 1 = max (m * (m + 1)) (2 * ((m - 1) * (m - 2)) + 1) := by
  by_cases hlarge : 4 ≤ m
  · obtain ⟨tbl, hrev, hdet, hclosed, hdir, hst, hrun⟩ := bbrev2_lower_max hlarge
    exact ⟨tbl, _, hrev, hdet, fun r hr => (hst r hr).1, fun r hr => (hst r hr).2,
      hdir, hclosed, hrun, familyMaxSteps hlarge⟩
  · by_cases hone : m = 1
    · subst m
      obtain ⟨tbl, hrev, hdet, hp, hq, hdir, hclosed, hrun⟩ := bbrev2_one_attained
      exact ⟨tbl, 1, hrev, hdet, hp, hq, hdir, hclosed, hrun, by decide⟩
    · obtain ⟨tbl, hrev, hdet, hclosed, hdir, hst, hrun⟩ :=
        bbrev2_lower_fam1 (m := m) (by omega)
      refine ⟨tbl, _, hrev, hdet, fun r hr => (hst r hr).1, fun r hr => (hst r hr).2,
        hdir, hclosed, hrun, ?_⟩
      rcases show m = 2 ∨ m = 3 by omega with rfl | rfl <;> decide

#print axioms bbrev2_exact_lower

end URTM.TwoState
