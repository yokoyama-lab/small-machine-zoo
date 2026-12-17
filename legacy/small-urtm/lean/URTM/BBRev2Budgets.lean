import URTM.BBRev2Upper

namespace URTM.TwoState

/-- The proposed sharp bound, in a form that agrees with the integer polynomial on all
positive widths. Both terms count the undefined terminating step. -/
def bbrev2SharpBound (m : Nat) : Nat :=
  max (m * (m + 1)) (2 * ((m - 1) * (m - 2)) + 1)

private theorem twice_tri_pred (m : Nat) (hm : 1 ≤ m) :
    2 * tri (m - 1) = (m - 1) * m := by
  rw [two_tri, show m - 1 + 1 = m by omega]

private theorem twice_tri_pred_pred (m : Nat) (hm : 2 ≤ m) :
    2 * tri (m - 2) = (m - 1) * (m - 2) := by
  rw [two_tri, show m - 2 + 1 = m - 1 by omega, Nat.mul_comm]

private theorem product_pred_add (m : Nat) (hm : 1 ≤ m) :
    (m - 1) * m + 2 * m = m * (m + 1) := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, m = j + 1 := ⟨m-1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

private theorem tri_add_one_le_of_lt {a b : Nat} (h : a < b) : tri a + 1 ≤ tri b := by
  have hm := tri_mono (show a + 1 ≤ b by omega)
  rw [tri_succ] at hm
  omega

/-- In the two saturated triangular budgets, only the upper corner can exceed the
product bound. The one-unit improvement is needed just at that corner. -/
private theorem settle_triangular_corner {m s t E : Nat} (hm : 4 ≤ m)
    (hs : s ≤ m - 3) (ht : t ≤ m - 2) (hsum : E ≤ (m - 1) + tri s + tri t)
    (hsave : s = m - 3 → t = m - 2 → E + 1 ≤ (m - 1) + tri s + tri t) :
    E ≤ (m - 1) * (m - 2) := by
  have hG := twice_tri_pred_pred m (by omega)
  have hstep : tri (m - 2) = tri (m - 3) + (m - 2) := by
    rw [← show m - 3 + 1 = m - 2 by omega, tri_succ]
  have hsm := tri_mono hs
  have htm := tri_mono ht
  by_cases hse : s = m - 3
  · by_cases hte : t = m - 2
    · have h := hsave hse hte
      omega
    · have h := tri_add_one_le_of_lt (show t < m - 2 by omega)
      omega
  · have h := tri_add_one_le_of_lt (show s < m - 3 by omega)
    omega

/-- Root stop with one visited side. The right entry at the root is at most `m - 1`. -/
theorem root_stop_one_side_budget {m a R : Nat} (hm : 1 ≤ m) (ha : a ≤ m - 1)
    (hR : R ≤ tri a) : 2 * R + 1 ≤ bbrev2SharpBound m := by
  have h := tri_mono ha
  have htri := twice_tri_pred m hm
  have hmul := product_pred_add m hm
  have hb : 2 * R + 1 ≤ m * (m + 1) := by omega
  exact Nat.le_trans hb (Nat.le_max_left _ _)

/-- Cell 1 stop with one visited side. Every counted move comes from the right side. -/
theorem cell_one_stop_one_side_budget {m a R : Nat} (ha : a ≤ m)
    (hR : R ≤ tri a) : 2 * R ≤ bbrev2SharpBound m := by
  have h := tri_mono ha
  have htri := two_tri m
  have hb : 2 * R ≤ m * (m + 1) := by omega
  exact Nat.le_trans hb (Nat.le_max_left _ _)

/-- Arithmetic after a root stop, writing `a=e(1)`, `b=e(-1)`, `c=e(2)`;
`R,L` are the numbers of outward moves on the right and left, respectively.
The orbit argument supplies the saturation constraints and the saving on the right. -/
theorem root_stop_budget {m a b c R L : Nat} (hm : 4 ≤ m)
    (ha : a ≤ m - 1) (hb : b ≤ a)
    (hR : R ≤ tri a) (hL : L ≤ tri b) (hRtail : R ≤ a + tri c)
    (hmerge : a = m - 1 → 0 < c → b ≤ m - 3 ∧ c ≤ m - 2)
    (hsave : a = m - 1 → b = m - 3 → c = m - 2 → R + 1 ≤ a + tri c) :
    2 * (R + L) + 1 ≤ bbrev2SharpBound m := by
  by_cases hae : a = m - 1
  · by_cases hc : c = 0
    · have hr : R ≤ m - 1 := by simpa [hae,hc,tri] using hRtail
      have hl := tri_mono (show b ≤ m - 1 by omega)
      have htri := twice_tri_pred m (by omega)
      have hprod := product_pred_add m (by omega)
      have h : 2 * (R + L) + 1 ≤ m * (m + 1) := by omega
      exact Nat.le_trans h (Nat.le_max_left _ _)
    · have hmrg := hmerge hae (by omega)
      have hg : R + L ≤ (m - 1) * (m - 2) := by
        apply settle_triangular_corner hm hmrg.1 hmrg.2
        · omega
        · intro hbe hce
          have h := hsave hae hbe hce
          omega
      have h : 2 * (R + L) + 1 ≤ 2 * ((m - 1) * (m - 2)) + 1 := by omega
      exact Nat.le_trans h (Nat.le_max_right _ _)
  · have har := tri_mono (show a ≤ m - 2 by omega)
    have hbl := tri_mono (show b ≤ m - 2 by omega)
    have hG := twice_tri_pred_pred m (by omega)
    have h : 2 * (R + L) + 1 ≤ 2 * ((m - 1) * (m - 2)) + 1 := by omega
    exact Nat.le_trans h (Nat.le_max_right _ _)

/-- Arithmetic after a stop at cell 1. In the saturated case with a positive right
tail the orbit gives either the disjoint-cycle bound, or the merge constraints
and the one-unit saving on the left at the exceptional corner. -/
theorem cell_one_stop_budget {m a b c R L : Nat} (hm : 4 ≤ m)
    (ha : a ≤ m - 1) (hb : b < a) (hc : c < a)
    (hR : R ≤ tri a) (hL : L ≤ tri b) (hRtail : R ≤ a + tri c)
    (horbit : a = m - 1 → 0 < c →
      2 * b ≤ a ∨ (c ≤ m - 3 ∧ (b = m - 2 → c = m - 3 → L + 1 ≤ tri b))) :
    2 * (R + L) ≤ bbrev2SharpBound m := by
  have hb₂ : b ≤ m - 2 := by omega
  have hc₂ : c ≤ m - 2 := by omega
  have hG := twice_tri_pred_pred m (by omega)
  have hbl := tri_mono hb₂
  have hcr := tri_mono hc₂
  have sharp (h : R + L ≤ (m - 1) * (m - 2)) : 2 * (R + L) ≤ bbrev2SharpBound m :=
    Nat.le_trans (show 2 * (R + L) ≤ 2 * ((m - 1) * (m - 2)) + 1 by omega) (Nat.le_max_right _ _)
  by_cases hae : a = m - 1
  · by_cases hcz : c = 0
    · have hr : R ≤ m - 1 := by simpa [hae,hcz,tri] using hRtail
      have hstep : tri (m - 2) = tri (m - 3) + (m - 2) := by
        rw [← show m - 3 + 1 = m - 2 by omega, tri_succ]
      have ht := le_tri (m - 3)
      exact sharp (by omega)
    · rcases horbit hae (by omega) with hcycle | hmerge
      · by_cases hm6 : 6 ≤ m
        · have hbl' := tri_mono (show b ≤ m - 4 by omega)
          have hstep₁ : tri (m - 2) = tri (m - 3) + (m - 2) := by
            rw [← show m - 3 + 1 = m - 2 by omega, tri_succ]
          have hstep₂ : tri (m - 3) = tri (m - 4) + (m - 3) := by
            rw [← show m - 4 + 1 = m - 3 by omega, tri_succ]
          exact sharp (by omega)
        · have hs : m = 4 ∨ m = 5 := by omega
          rcases hs with rfl | rfl
          · have htri : tri 2 = 3 := by decide
            have hl : L ≤ 3 := by omega
            have hr : R ≤ 6 := by omega
            exact Nat.le_trans (show 2 * (R + L) ≤ 4 * (4 + 1) by omega) (Nat.le_max_left _ _)
          · have htri₂ : tri 2 = 3 := by decide
            have htri₃ : tri 3 = 6 := by decide
            have hbl' := tri_mono (show b ≤ 2 by omega)
            have hl : L ≤ 3 := by omega
            have hr : R ≤ 10 := by omega
            exact Nat.le_trans (show 2 * (R + L) ≤ 5 * (5 + 1) by omega) (Nat.le_max_left _ _)
      · apply sharp
        apply settle_triangular_corner hm hmerge.1 hb₂
        · omega
        · intro hce hbe
          have h := hmerge.2 hbe hce
          omega
  · have har := tri_mono (show a ≤ m - 2 by omega)
    exact sharp (by omega)

#print axioms root_stop_one_side_budget
#print axioms cell_one_stop_one_side_budget
#print axioms root_stop_budget
#print axioms cell_one_stop_budget

end URTM.TwoState
