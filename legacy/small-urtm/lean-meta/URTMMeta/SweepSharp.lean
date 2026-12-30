/-
  The sharp sweep bound in the form with the natural logarithm: `d ≤ nsym * ln (Ent k T)`.
  The integer form `nsym ^ d ≤ (nsym - 1) ^ d * Ent k T` is in `URTM.TSDSweepSharp`.
-/
import URTM.TSDSweepSharp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace URTM.TwoState

/-- `m ^ d ≤ (m - 1) ^ d * e` implies `d ≤ m * ln e`. -/
theorem depth_le_mul_log {m d e : ℕ} (hm : 0 < m) (h : m ^ d ≤ (m - 1) ^ d * e) :
    (d : ℝ) ≤ m * Real.log e := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simpa using mul_nonneg (Nat.cast_nonneg m) (Real.log_natCast_nonneg e)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  have hpos : 0 < n ^ d * e := lt_of_lt_of_le (Nat.pow_pos hm) h
  have he : 0 < e := Nat.pos_of_mul_pos_left hpos
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [Nat.zero_pow hd, Nat.zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    · exact h0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hm1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hR : ((n : ℝ) + 1) ^ d ≤ (n : ℝ) ^ d * e := by exact_mod_cast h
  have h1 := Real.log_le_log (pow_pos hm1 d) hR
  rw [Real.log_mul (pow_pos hnR d).ne' heR.ne', Real.log_pow, Real.log_pow] at h1
  -- `ln (n / (n + 1)) ≤ n / (n + 1) - 1 = - 1 / (n + 1)`
  have h2 := Real.log_le_sub_one_of_pos (div_pos hnR hm1)
  rw [Real.log_div hnR.ne' hm1.ne'] at h2
  have h3 : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by field_simp; ring
  rw [h3] at h2
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : (d : ℝ) * (1 / (n + 1)) ≤ Real.log e := by nlinarith [mul_le_mul_of_nonneg_left h2 hdR]
  have h5 : (d : ℝ) = ((n : ℝ) + 1) * (d * (1 / (n + 1))) := by field_simp
  push_cast
  rw [h5]
  exact mul_le_mul_of_nonneg_left h4 hm1.le

/-- **Sweep depth, logarithmic form, for every reversible table with two states.** -/
theorem qsweep_depth_log_rev2 (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (hpos : 0 < nsym) {c : QConf} (hst : c.st = q₀ ∨ c.st = q₁) {T : Nat}
    (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) :
    (d : ℝ) ≤ nsym * Real.log (QEnt tbl c k T) :=
  depth_le_mul_log hpos
    (qsweep_depth_sharp_rev2 tbl hrev q₀ q₁ hstates hcl hpos hst hA k hblank h0 hT d hd)

end URTM.TwoState
