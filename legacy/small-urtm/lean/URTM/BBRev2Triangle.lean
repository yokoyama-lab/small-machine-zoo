import URTM.BBRev2Upper

namespace URTM.TwoState

/-- The remaining triangle budget after accounting for the jump from two to zero. -/
private def triMissingOne (n : Nat) : Nat :=
  if 2 ≤ n then tri n - 1 else tri n

private theorem add_triMissingOne_le {a b : Nat}
    (hstep : b < a ∨ b = 0) (hjump : a = 2 → b = 0) :
    a + triMissingOne b ≤ triMissingOne a := by
  by_cases ha : 2 ≤ a
  · by_cases hb : 2 ≤ b
    · have htri := add_tri_le hstep
      have hpos := le_tri b
      simp only [triMissingOne, if_pos ha, if_pos hb]
      omega
    · simp only [triMissingOne, if_pos ha, if_neg hb]
      by_cases ha₂ : a = 2
      · subst a
        have hb₀ := hjump rfl
        subst b
        decide
      · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
        have htri := tri_mono (show 2 ≤ k by omega)
        have hsmall := tri_mono (show b ≤ 1 by omega)
        change 3 ≤ tri k at htri
        change tri b ≤ 1 at hsmall
        rw [tri_succ]
        omega
  · have hb : ¬ 2 ≤ b := by omega
    simpa only [triMissingOne, if_neg ha, if_neg hb] using add_tri_le hstep

private theorem sumB_add_triMissingOne_le (a : Nat → Nat)
    (hstep : ∀ j, a (j + 1) < a j ∨ a (j + 1) = 0)
    (hjump : ∀ j, a j = 2 → a (j + 1) = 0) :
    ∀ N, sumB a N + triMissingOne (a N) ≤ triMissingOne (a 0) := by
  intro N
  induction N with
  | zero => simp [sumB]
  | succ N ih =>
      have hnext := add_triMissingOne_le (hstep N) (hjump N)
      change sumB a N + a N + triMissingOne (a (N + 1)) ≤ triMissingOne (a 0)
      omega

/-- If the sequence starts at least at two and cannot go from two to one,
every prefix sum is at most the initial triangle minus one. -/
theorem sumB_add_one_le_tri (a : Nat → Nat) (hstart : 2 ≤ a 0)
    (hstep : ∀ j, a (j + 1) < a j ∨ a (j + 1) = 0)
    (hjump : ∀ j, a j = 2 → a (j + 1) = 0) (N : Nat) :
    sumB a N + 1 ≤ tri (a 0) := by
  have hbound := sumB_add_triMissingOne_le a hstep hjump N
  have hinitial : triMissingOne (a 0) = tri (a 0) - 1 := if_pos hstart
  rw [hinitial] at hbound
  have htri := le_tri (a 0)
  omega

#print axioms sumB_add_one_le_tri

end URTM.TwoState
