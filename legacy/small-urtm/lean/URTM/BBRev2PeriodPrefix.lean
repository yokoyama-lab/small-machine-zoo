import URTM.BBRev2Upper

namespace URTM.TwoState

private theorem cntB_padded_prefix (left : Nat → Bool) (hfirst : left 0 = false)
    (hgap : ∀ i j, i < j → j < i + 3 → left i = true → left j = true → False) :
    ∀ n, 3 * cntB left n ≤ n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [cntB]
    | succ k =>
      by_cases hk : left k = true
      · rw [cntB_succ, if_pos hk]
        by_cases hsmall : k < 2
        · rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
          · simp [hfirst] at hk
          · simp [cntB, hfirst]
        · have hfalse (d : Nat) (hlo : d < k) (hhi : k < d + 3) : left d = false := by
            cases hd : left d
            · rfl
            · exact False.elim (hgap d k hlo hhi hd hk)
          have hsub : cntB left k = cntB left (k - 2) := by
            have hprev := hfalse (k - 2) (by omega) (by omega)
            have hlast := hfalse (k - 2 + 1) (by omega) (by omega)
            calc
              cntB left k = cntB left ((k - 2 + 1) + 1) := congrArg (cntB left) (by omega)
              _ = cntB left (k - 2) := by simp [cntB_succ, hprev, hlast]
          have hb := ih (k - 2) (by omega)
          omega
      · rw [cntB_succ, if_neg hk]
        have hb := ih k (by omega)
        omega

private theorem cntB_complement (left : Nat → Bool) :
    ∀ n, cntB left n + cntB (fun i => !left i) n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntB_succ, cntB_succ]
    cases left n <;> simp <;> omega

private theorem exitB_next {π : Rule} {q : Dir × Nat} {d : Dir} {i : Nat}
    (h : exitB π d (oorb (clk π) q i) = true) :
    ∃ v, oorb (clk π) q (i + 1) = some (flipD d, v) := by
  obtain ⟨a, v, ha, hr, _⟩ := exitB_true h
  refine ⟨v, ?_⟩
  change (oorb (clk π) q i).bind (clk π) = _
  simp [ha, clk, hr]

/-- On a total reversible clock from `(L,0)`, if all left exits occur at the
same physical clock point, a prefix delimited by right exits has at least two
right exits per left exit. The last exit has index `n`. -/
theorem oc_right_ge_twice_left_of_unique_exit {π : Rule} (hrev : Rev π) (hZ : NoZ π)
    (htotal : ∀ i, oorb (clk π) (Dir.L, 0) i ≠ none)
    (huniq : ∀ i j,
      exitB π Dir.L (oorb (clk π) (Dir.L, 0) i) = true →
      exitB π Dir.L (oorb (clk π) (Dir.L, 0) j) = true →
      oorb (clk π) (Dir.L, 0) i = oorb (clk π) (Dir.L, 0) j)
    (hfirst : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0) = true) {n : Nat}
    (hlast : exitB π Dir.R (oorb (clk π) (Dir.L, 0) n) = true) :
    2 * oc π (Dir.L, 0) Dir.L (n + 1) ≤ oc π (Dir.L, 0) Dir.R (n + 1) := by
  let q : Dir × Nat := (Dir.L, 0)
  let left := fun i => exitB π Dir.L (oorb (clk π) q i)
  let right := fun i => exitB π Dir.R (oorb (clk π) q i)
  have hcomp (i : Nat) : right i = !left i := by
    cases ho : oorb (clk π) q i with
    | none => exact False.elim (htotal i ho)
    | some a =>
      cases hr : π a.1 a.2 with
      | none =>
        exfalso
        apply htotal (i + 1)
        change (oorb (clk π) q i).bind (clk π) = none
        simp [ho, clk, hr]
      | some r =>
        obtain ⟨v, d⟩ := r
        have hz := hZ _ _ _ _ hr
        cases d <;> simp_all [left, right, exitB]
  have hr0 : right 0 = true := hfirst
  have hrn : right n = true := hlast
  have hl0 : left 0 = false := by simpa [hcomp] using hr0
  have hln : left n = false := by simpa [hcomp] using hrn
  have hgap : ∀ i j, i < j → j < i + 3 → left i = true → left j = true → False := by
    intro i j hij hjp hi hj
    let p := j - i
    have hp : 0 < p := by dsimp [p]; omega
    have hp2 : p ≤ 2 := by dsimp [p]; omega
    have hback : oorb (clk π) q p = some q :=
      (oorb_back (fun _ _ _ => clk_inj hrev) q i j hij (huniq i j hi hj) (htotal j)).symm
    have hres : oorb (clk π) q i = oorb (clk π) q (i % p) := by
      have hdecomp : i / p * p + i % p = i := by
        simpa only [Nat.mul_comm p (i / p)] using Nat.div_add_mod i p
      exact (congrArg (oorb (clk π) q) hdecomp.symm).trans
        (oorb_per (clk π) q p hback (i / p) (i % p))
    have hleft : left (i % p) = true := by
      change exitB π Dir.L (oorb (clk π) q (i % p)) = true
      rw [← hres]
      exact hi
    have hmod := Nat.mod_lt i hp
    rcases show i % p = 0 ∨ i % p = 1 by omega with hzero | hone
    · rw [hzero, hl0] at hleft
      contradiction
    · rw [hone] at hleft
      have htwo : p = 2 := by omega
      obtain ⟨v, hv⟩ := exitB_next hleft
      rw [htwo] at hback
      have hdir := congrArg Prod.fst (Option.some.inj (hv.symm.trans hback))
      change Dir.R = Dir.L at hdir
      contradiction
  have hpref := cntB_padded_prefix left hl0 hgap n
  have hlastCount : cntB left (n + 1) = cntB left n := by simp [cntB_succ, hln]
  have hcounts : cntB left (n + 1) + cntB right (n + 1) = n + 1 := by
    rw [cntB_congr (n + 1) (fun i _ => hcomp i)]
    exact cntB_complement left (n + 1)
  change 2 * cntB left (n + 1) ≤ cntB right (n + 1)
  omega

#print axioms oc_right_ge_twice_left_of_unique_exit

end URTM.TwoState
