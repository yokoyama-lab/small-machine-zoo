import URTM.BBRev2UpperFocus
import URTM.BBRev2Triangle
import URTM.BBRev2Orbit
import URTM.BBRev2Budgets
import URTM.BBRev2PeriodPrefix

namespace URTM.TwoState

private theorem sumB_head (f : Nat → Nat) (n : Nat) :
    sumB f (n + 1) = f 0 + sumB (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp [sumB]
  | succ n ih =>
    change sumB f (n + 1) + f (n + 1) =
      f 0 + (sumB (fun j => f (j + 1)) n + f (n + 1))
    rw [ih, Nat.add_assoc]

/-- The first right boundary contributes its entry count, independently of the
triangle budget for the remaining boundaries. -/
theorem HaltRun.outR_le_first_add_tri_second {π : Rule} {C : Conf2} {T : Nat}
    (hR : HaltRun π C T) (hZ : NoZ π) (h0 : C.pos = 0)
    (hblank : ∀ x, C.tape x = 0) :
    outR π C T ≤ Ent π C 1 T + tri (Ent π C 2 T) := by
  have hdb := hR.depth_bound hZ 1 (fun x _ => hblank x) (by omega)
  have hsum := outR_eq_sum π C (Ent π C 1 T + 1) T
    (fun s hs => by have := hdb s (by omega); push_cast; omega)
  rw [hsum, sumB_head]
  let tail := fun j : Nat => Ent π C (1 + ((j + 1 : Nat) : Int)) T
  have hdec (j : Nat) : tail (j + 1) < tail j ∨ tail (j + 1) = 0 := by
    have he := hR.depth_step hZ (1 + ((j + 1 : Nat) : Int))
      (fun x _ => hblank x) (by omega)
    have heq : 1 + ((j + 1 + 1 : Nat) : Int) = 1 + ((j + 1 : Nat) : Int) + 1 := by
      push_cast
      omega
    simpa only [tail, heq] using he
  have htail := sumB_le_tri tail hdec (Ent π C 1 T)
  change sumB tail (Ent π C 1 T) + tri (tail (Ent π C 1 T)) ≤ tri (Ent π C 2 T) at htail
  change Ent π C 1 T + sumB tail (Ent π C 1 T) ≤ Ent π C 1 T + tri (Ent π C 2 T)
  omega

section Right

variable {π : Rule} {C : Conf2} {T : Nat}

/-- The three boundary counts in the normalized orientation, with the return count
at cell 1 included for the stopping orbit. -/
theorem HaltRun.cell_one_orbit_counts (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hx : P π C T = 1) :
    Ent π C 1 T = oc π (Dir.L, 0) Dir.R (Vis π C 0 T) ∧
    EntL π C 0 T = oc π (Dir.L, 0) Dir.L (Vis π C 0 T) ∧
    Ent π C 2 T = oc π (Dir.R, 0) Dir.R (Vis π C 1 T) ∧
    Ent π C 1 T = oc π (Dir.R, 0) Dir.L (Vis π C 1 T) + 1 := by
  have hleft := ip0_blank_nonpos C h0 hblank (Int.le_refl 0)
  have hright := ip0_blank_pos C h0 hblank (show (0 : Int) < 1 by decide)
  have ha := hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)
  have hb := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
  have hc := hR.Ent_eq_oc hZ hd 1 T (Nat.le_refl _)
  have hr := hR.EntL_eq_oc hZ hd 1 T (Nat.le_refl _)
  rw [hleft] at ha hb
  rw [hright] at hc hr
  exact ⟨ha, hb, hc, (hR.ent1_right hZ h0 (by omega)).trans
    (congrArg (· + 1) hr)⟩

/-- The right clock is a stopping path when the execution halts at cell 1. -/
theorem HaltRun.cell_one_orbit_stops (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hx : P π C T = 1) : oorb (clk π) (Dir.R, 0) (Vis π C 1 T + 1) = none := by
  have hh := hR.halt_orbit hZ hd
  rw [hx, ip0_blank_pos C h0 hblank (show (0 : Int) < 1 by decide)] at hh
  exact hh

/-- Cell 1 needs at most `m` right entries, and fewer if the left side is visited. -/
theorem HaltRun.cell_one_entries (hR : HaltRun π C T) (hZ : NoZ π) {m : Nat}
    (hm : 1 ≤ m) (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1) :
    Ent π C 1 T ≤ m ∧ (0 < EntL π C 0 T → Ent π C 1 T ≤ m - 1) := by
  have ⟨ha, hb, _, hr⟩ := hR.cell_one_orbit_counts hZ h0 hd hblank hx
  have hpath := hR.cell_one_orbit_stops hZ h0 hd hblank hx
  have hvR : QValid m (Dir.R, 0) := ⟨by decide, by omega⟩
  have hvL : QValid m (Dir.L, 0) := ⟨by decide, by omega⟩
  have hbudget := oc_initial_direction_of_path hZ hcl Dir.L hvR hpath (Vis π C 1 T)
  simp only [flipD] at hbudget
  refine ⟨by omega, fun hleft => ?_⟩
  by_cases hL : ∃ N, oorb (clk π) (Dir.L, 0) N = none
  · obtain ⟨N, hN⟩ := hL
    have ht := (oc_initial_direction_of_path hZ hcl Dir.R hvL hN (Vis π C 0 T)).1
    simp only [flipD] at ht
    omega
  · refine Classical.byContradiction fun hne => ?_
    have hsat : oc π (Dir.R, 0) Dir.L (Vis π C 1 T) + 1 = m := by omega
    obtain ⟨i, _, hi⟩ := cntB_pos (P := fun i => exitB π Dir.L (oorb (clk π) (Dir.L, 0) i))
      (Vis π C 0 T) (show 0 < oc π (Dir.L, 0) Dir.L (Vis π C 0 T) by omega)
    obtain ⟨p, v, hp, hπ, _⟩ := exitB_true hi
    have hpv := oorb_valid hZ hcl (Dir.L, 0) hvL i p hp
    have hv := hcl _ _ _ _ hpv.2 hπ
    obtain ⟨j, _, hj⟩ := hbudget.2 hsat v hv
    have hn : oorb (clk π) (Dir.L, 0) (i + 1) = some (Dir.R, v) := by
      change (oorb (clk π) (Dir.L, 0) i).bind (clk π) = _
      simp [hp, clk, hπ, flipD]
    exact oorb_total_of_meet (clk π) _ _ hj hn (fun n hn => hL ⟨n, hn⟩) _ hpath

/-- Aggregate the cell-1 calculation once the saturated orbit cases are supplied. -/
theorem HaltRun.cell_one_stop_bound_of_orbit_condition (hR : HaltRun π C T) (hZ : NoZ π)
    {m : Nat} (hm : 1 ≤ m) (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1)
    (horbit : 0 < EntL π C 0 T → Ent π C 1 T = m - 1 → 0 < Ent π C 2 T →
      2 * EntL π C 0 T ≤ Ent π C 1 T ∨
        (Ent π C 2 T ≤ m - 3 ∧ (EntL π C 0 T = m - 2 → Ent π C 2 T = m - 3 →
          outL π C T + 1 ≤ tri (EntL π C 0 T)))) : T + 1 ≤ bbrev2SharpBound m := by
  have hsteps := hR.ledger hZ h0 T (Nat.le_refl _)
  rw [hx] at hsteps
  change T + 1 = 2 * (outR π C T + outL π C T) at hsteps
  rw [hsteps]
  have ⟨ha, hab⟩ := hR.cell_one_entries hZ hm hcl h0 hd hblank hx
  have hRtri := hR.outR_le hZ h0 hblank
  have hLtri := hR.outL_le hZ h0 hblank
  by_cases hbz : EntL π C 0 T = 0
  · rw [hbz] at hLtri
    change outL π C T ≤ 0 at hLtri
    rw [show outL π C T = 0 by omega, Nat.add_zero]
    exact cell_one_stop_one_side_budget ha hRtri
  · have hbp : 0 < EntL π C 0 T := by omega
    have hb := hR.root_left hZ h0 hd hblank (by omega)
    have hdep := hR.depth_step hZ 1 (fun x _ => hblank x) (by omega)
    change Ent π C 2 T < Ent π C 1 T ∨ Ent π C 2 T = 0 at hdep
    have hc : Ent π C 2 T < Ent π C 1 T := by rcases hdep with hh | hh <;> omega
    have hRtail := hR.outR_le_first_add_tri_second hZ h0 hblank
    by_cases hm4 : 4 ≤ m
    · exact cell_one_stop_budget hm4 (hab hbp) hb hc hRtri hLtri hRtail (horbit hbp)
    · have hm3 : m = 3 := by have := hab hbp; omega
      subst m
      have htri : tri 1 = 1 := by decide
      have ha₂ := hab hbp
      have hL₁ : outL π C T ≤ 1 := by
        have ht := tri_mono (show EntL π C 0 T ≤ 1 by omega)
        omega
      have hR₃ : outR π C T ≤ 3 := by
        have ht := tri_mono (show Ent π C 2 T ≤ 1 by omega)
        omega
      calc
        2 * (outR π C T + outL π C T) ≤ 12 := by omega
        _ ≤ bbrev2SharpBound 3 := by decide

end Right

private theorem exitB_R_excludes_L {π : Rule} {p : Option (Dir × Nat)}
    (h : exitB π Dir.R p = true) : exitB π Dir.L p = false := by
  obtain ⟨q, v, hp, hπ, _⟩ := exitB_true h
  rw [hp]
  exact exitB_ne hπ (by decide)

private theorem oc_two_R_no_L {π : Rule} {q : Dir × Nat} {n : Nat}
    (hfirst : exitB π Dir.R (oorb (clk π) q 0) = true)
    (hsecond : exitB π Dir.R (oorb (clk π) q 1) = true)
    (hn : 0 < n) (hR : oc π q Dir.R n = 2)
    (hlast : exitB π Dir.R (oorb (clk π) q (n - 1)) = true) : oc π q Dir.L n = 0 := by
  have hone : oc π q Dir.R 1 = 1 := by
    change (0 + if exitB π Dir.R (oorb (clk π) q 0) then 1 else 0) = 1
    rw [if_pos hfirst]
  have htwo : oc π q Dir.R 2 = 2 := by
    rw [show (2 : Nat) = 1 + 1 by decide, oc_succ, hone, if_pos hsecond]
  have hbefore : oc π q Dir.R (n - 1) = 1 := by
    have hs := oc_succ π q Dir.R (n - 1)
    rw [show n - 1 + 1 = n by omega, hR, if_pos hlast] at hs
    omega
  have hnot : ¬ 2 ≤ n - 1 := by
    intro hh
    have he := oc_mono π q Dir.R hh
    omega
  have hn₂ : n = 2 := by
    refine Classical.byContradiction fun hne => ?_
    have hn₁ : n = 1 := by omega
    rw [hn₁] at hR
    omega
  subst n
  have hf := exitB_R_excludes_L hfirst
  have hs := exitB_R_excludes_L hsecond
  change (0 + (if exitB π Dir.L (oorb (clk π) q 0) then 1 else 0) +
    if exitB π Dir.L (oorb (clk π) q 1) then 1 else 0) = 0
  simp only [hf, hs, Bool.false_eq_true, if_false, Nat.add_zero]

private theorem exists_visit_of_Vis_pos (π : Rule) (C : Conf2) (x : Int) :
    ∀ t, 0 < Vis π C x t → ∃ s, s < t ∧ P π C s = x := by
  intro t
  induction t with
  | zero => intro h; exact False.elim (Nat.not_lt_zero _ h)
  | succ t ih =>
    intro h
    by_cases hh : P π C t = x
    · exact ⟨t, by omega, hh⟩
    · have hprev := Vis_succ_not π C x t hh
      obtain ⟨s, hs, hp⟩ := ih (by omega)
      exact ⟨s, by omega, hp⟩

/-- Remove two missing values from a bounded injection. -/
private theorem cntB_le_of_two_missing {n m u v : Nat} {p : Nat → Bool} {g : Nat → Nat}
    (hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hval : ∀ i, i < n → p i = true → g i < m ∧ g i ≠ u ∧ g i ≠ v)
    (hinj : ∀ i j, i < n → j < n → p i = true → p j = true → g i = g j → i = j) :
    cntB p n ≤ m - 2 := by
  let down := fun k : Nat => k - (if u < k then 1 else 0) - (if v < k then 1 else 0)
  apply cntB_le_of_inj n (m - 2) p (fun i => down (g i))
  · intro i hi hp
    have h := hval i hi hp
    by_cases hu' : u < g i <;> by_cases hv' : v < g i <;>
      simp only [down, hu', hv', if_true, if_false, Nat.sub_zero] <;> omega
  · intro i j hi hj hpi hpj he
    have hi' := hval i hi hpi
    have hj' := hval j hj hpj
    apply hinj i j hi hj hpi hpj
    by_cases h1 : u < g i <;> by_cases h2 : v < g i <;>
      by_cases h3 : u < g j <;> by_cases h4 : v < g j <;>
      simp only [down, h1, h2, h3, h4, if_true, if_false, Nat.sub_zero] at he <;> omega

private theorem exitB_left_next {π : Rule} {q : Dir × Nat} {i v : Nat}
    (h : exitB π Dir.L (oorb (clk π) q i) = true)
    (hv : wsym π (oorb (clk π) q i) = v) : oorb (clk π) q (i + 1) = some (Dir.R, v) := by
  obtain ⟨p, w, hp, hπ, hw⟩ := exitB_true h
  change (oorb (clk π) q i).bind (clk π) = _
  have he : w = v := hw.symm.trans hv
  simp [hp, clk, hπ, flipD, he]

/-- A stopping right orbit with `m - 2` left exits leaves room for at most one
right-coordinate symbol outside it. -/
theorem right_orbit_outside_symbol_unique {π : Rule} (hZ : NoZ π) {m : Nat}
    (hm : 2 ≤ m) (hcl : Closed π m) {N : Nat}
    (hpath : oorb (clk π) (Dir.R, 0) N = none) {n : Nat}
    (hcount : oc π (Dir.R, 0) Dir.L n = m - 2) {u v : Nat} (hu : u < m) (hv : v < m)
    (hou : ∀ i, oorb (clk π) (Dir.R, 0) i ≠ some (Dir.R, u))
    (hov : ∀ i, oorb (clk π) (Dir.R, 0) i ≠ some (Dir.R, v)) : u = v := by
  refine Classical.byContradiction fun hne => ?_
  have hu0 : u ≠ 0 := fun h => hou 0 (by simp [h, oorb])
  have hv0 : v ≠ 0 := fun h => hov 0 (by simp [h, oorb])
  let p := fun i => exitB π Dir.L (oorb (clk π) (Dir.R, 0) i)
  let g := fun i => wsym π (oorb (clk π) (Dir.R, 0) i) - 1
  have hpos (i : Nat) (hi : p i = true) : 0 < wsym π (oorb (clk π) (Dir.R, 0) i) :=
    Nat.pos_of_ne_zero (exitB_wsym_ne_zero_of_path (d := Dir.L) hpath hi)
  have hbudget := cntB_le_of_two_missing (n := n) (m := m - 1) (p := p) (g := g)
    (u := u - 1) (v := v - 1) (by omega) (by omega) (by omega)
    (by
      intro i _ hi
      obtain ⟨q, w, hq, hπ, hw⟩ := exitB_true hi
      have hqv := oorb_valid hZ hcl _ (show QValid m (Dir.R, 0) from ⟨by decide, by omega⟩) i q hq
      have hwm := hcl _ _ _ _ hqv.2 hπ
      have hw0 := hpos i hi
      have hnu : wsym π (oorb (clk π) (Dir.R, 0) i) ≠ u :=
        fun h => hou (i + 1) (exitB_left_next hi h)
      have hnv : wsym π (oorb (clk π) (Dir.R, 0) i) ≠ v :=
        fun h => hov (i + 1) (exitB_left_next hi h)
      dsimp [g]
      rw [hw] at hw0 hnu hnv ⊢
      omega)
    (by
      intro i j _ _ hi hj he
      have hpi := hpos i hi
      have hpj := hpos j hj
      dsimp [g] at he
      have hw : wsym π (oorb (clk π) (Dir.R, 0) i) =
          wsym π (oorb (clk π) (Dir.R, 0) j) := by omega
      have hsi := exitB_left_next hi hw
      have hsj := exitB_left_next hj rfl
      refine Classical.byContradiction fun hij => ?_
      rcases Nat.lt_or_gt_of_ne hij with hij | hij
      · exact oorb_ne_of_path _ _ hpath (Nat.succ_lt_succ hij) (by rw [hsj]; simp) (hsi.trans hsj.symm)
      · exact oorb_ne_of_path _ _ hpath (Nat.succ_lt_succ hij) (by rw [hsi]; simp) (hsj.trans hsi.symm))
  change oc π (Dir.R, 0) Dir.L n ≤ m - 1 - 2 at hbudget
  have hm3 : 3 ≤ m := by omega
  omega

/-- The disjoint saturated case gives the left-to-right exit ratio needed by
the cell-1 arithmetic bound. -/
theorem HaltRun.cell_one_disjoint_budget {π : Rule} {C : Conf2} {T : Nat}
    (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 2 ≤ m)
    (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1)
    (ha : Ent π C 1 T = m - 1) (hc : 0 < Ent π C 2 T)
    (hdisjoint : ∀ i j p, oorb (clk π) (Dir.L, 0) i = some p →
      oorb (clk π) (Dir.R, 0) j = some p → False) :
    2 * EntL π C 0 T ≤ Ent π C 1 T := by
  have ⟨haR, hbL, hcR, haL⟩ := hR.cell_one_orbit_counts hZ h0 hd hblank hx
  have hpath := hR.cell_one_orbit_stops hZ h0 hd hblank hx
  have hvL : QValid m (Dir.L, 0) := ⟨by decide, by omega⟩
  have hvR : QValid m (Dir.R, 0) := ⟨by decide, by omega⟩
  have htotal (i : Nat) : oorb (clk π) (Dir.L, 0) i ≠ none := by
    intro hn
    have hsat := (oc_initial_direction_of_path hZ hcl Dir.R hvL hn (Vis π C 0 T)).2
    simp only [flipD] at hsat
    obtain ⟨j, _, hj⟩ := cntB_pos
      (P := fun i => exitB π Dir.R (oorb (clk π) (Dir.R, 0) i))
      (Vis π C 1 T) (show 0 < oc π (Dir.R, 0) Dir.R (Vis π C 1 T) by omega)
    obtain ⟨p, v, hp, hπ, _⟩ := exitB_true hj
    have hpv := oorb_valid hZ hcl (Dir.R, 0) hvR j p hp
    have hv := hcl _ _ _ _ hpv.2 hπ
    obtain ⟨k, _, hk⟩ := hsat (by omega) v hv
    have hnext : oorb (clk π) (Dir.R, 0) (j + 1) = some (Dir.L, v) := by
      change (oorb (clk π) (Dir.R, 0) j).bind (clk π) = _
      simp [hp, clk, hπ, flipD]
    exact hdisjoint k (j + 1) _ hk hnext
  have huniq (i j : Nat)
      (hi : exitB π Dir.L (oorb (clk π) (Dir.L, 0) i) = true)
      (hj : exitB π Dir.L (oorb (clk π) (Dir.L, 0) j) = true) :
      oorb (clk π) (Dir.L, 0) i = oorb (clk π) (Dir.L, 0) j := by
    obtain ⟨p, u, hp, hπu, hwu⟩ := exitB_true hi
    obtain ⟨q, v, hq, hπv, hwv⟩ := exitB_true hj
    have hpu := oorb_valid hZ hcl (Dir.L, 0) hvL i p hp
    have hqv := oorb_valid hZ hcl (Dir.L, 0) hvL j q hq
    have hnexti := exitB_left_next hi hwu
    have hnextj := exitB_left_next hj hwv
    have huv := right_orbit_outside_symbol_unique hZ hm hcl hpath
      (n := Vis π C 1 T) (by omega)
      (hcl _ _ _ _ hpu.2 hπu) (hcl _ _ _ _ hqv.2 hπv)
      (fun k h => hdisjoint (i + 1) k _ hnexti h)
      (fun k h => hdisjoint (j + 1) k _ hnextj h)
    rw [huv] at hnexti
    exact oorb_meet_prev (fun _ _ _ hx hy => clk_inj hrev hx hy) hnexti hnextj
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso
      subst T
      exact (by omega : C.pos ≠ 1) hx
    · exact h
  obtain ⟨v, hv⟩ := hR.first_exit_right hZ hd h0 hblank hT
  have hfirst : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0) = true :=
    exitB_of (p := (Dir.L, 0)) hv
  have ⟨hvis, hlast⟩ := hR.root_last_R hZ h0 hd (by omega)
  rw [ip0_blank_nonpos C h0 hblank (Int.le_refl 0)] at hlast
  let n := Vis π C 0 T - 1
  have hne : n + 1 = Vis π C 0 T := by dsimp [n]; omega
  have hs := oc_succ π (Dir.L, 0) Dir.R n
  rw [hne] at hs
  have hl : exitB π Dir.R (oorb (clk π) (Dir.L, 0) n) = true := by
    cases he : exitB π Dir.R (oorb (clk π) (Dir.L, 0) n)
    · simp only [he, Bool.false_eq_true, if_false, Nat.add_zero] at hs
      change oc π (Dir.L, 0) Dir.R (Vis π C 0 T) = oc π (Dir.L, 0) Dir.R n + 1 at hlast
      omega
    · rfl
  have hh := oc_right_ge_twice_left_of_unique_exit hrev hZ htotal huniq hfirst hl
  rwa [hne, ← haR, ← hbL] at hh

/-- The two initial returns on the left forbid the step from two visits to one
in the depth counters. This is the missing unit at the merge corner. -/
theorem HaltRun.outL_add_one_le_of_two_initial_R {π : Rule} {C : Conf2} {T : Nat}
    (hR : HaltRun π C T) (hZ : NoZ π) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1) (hb : 2 ≤ EntL π C 0 T)
    (hfirst : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0) = true)
    (hsecond : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 1) = true) :
    outL π C T + 1 ≤ tri (EntL π C 0 T) := by
  have jump (j : Nat) (he : EntL π C (-(j : Int)) T = 2) :
      EntL π C (-(j : Int) - 1) T = 0 := by
    let x := -(j : Int) - 1
    have hxb : x + 1 = -(j : Int) := by dsimp [x]; omega
    have hip := ip0_blank_nonpos C h0 hblank (x := x) (by dsimp [x]; omega)
    have hbal := hR.balance hZ (x + 1) T (Nat.le_refl _)
    have hstart : P π C 0 = 0 := h0
    rw [hstart, hx, if_pos (show x + 1 ≤ 0 by omega), if_pos (show x + 1 ≤ 1 by omega)] at hbal
    rw [hxb] at hbal
    have hr := hR.Ent_eq_oc hZ hd x T (Nat.le_refl _)
    rw [hip, hxb] at hr
    have hl := hR.EntL_eq_oc hZ hd x T (Nat.le_refl _)
    rw [hip] at hl
    have hc : oc π (Dir.L, 0) Dir.R (Vis π C x T) = 2 := by omega
    have hn : 0 < Vis π C x T := by
      refine Classical.byContradiction fun hh => ?_
      rw [show Vis π C x T = 0 by omega] at hc
      change (0 : Nat) = 2 at hc
      omega
    have hvisit := exists_visit_of_Vis_pos π C x T hn
    have hlast := (hR.last_exit_towards_halt hZ hd (show P π C T ≠ x by omega) hvisit).2
    rw [hip, if_pos (show x < P π C T by omega)] at hlast
    exact hl.trans (oc_two_R_no_L hfirst hsecond hn hc hlast)
  let f := fun j : Nat => EntL π C (-(j : Int)) T
  have hdec (j : Nat) : f (j + 1) < f j ∨ f (j + 1) = 0 := by
    have hh := hR.depth_step_left hZ (-(j : Int)) (fun x _ => hblank x) (by omega)
    change EntL π C (-((j + 1 : Nat) : Int)) T < EntL π C (-(j : Int)) T ∨
      EntL π C (-((j + 1 : Nat) : Int)) T = 0
    rwa [show -((j + 1 : Nat) : Int) = -(j : Int) - 1 by push_cast; omega]
  have hjump (j : Nat) (he : f j = 2) : f (j + 1) = 0 := by
    change EntL π C (-((j + 1 : Nat) : Int)) T = 0
    rw [show -((j + 1 : Nat) : Int) = -(j : Int) - 1 by push_cast; omega]
    exact jump j he
  have hrb := hR.mir.depth_bound (NoZ_mir hZ) 1
    (fun x _ => show C.tape (-x) = 0 from hblank (-x)) (by show -C.pos < 1; omega)
  have hsum := outR_eq_sum (mirπ π) (mirC C) (Ent (mirπ π) (mirC C) 1 T + 1) T
    (fun s hs => by have := hrb s (by omega); push_cast; omega)
  rw [outL_eq_mir, hsum]
  have hrewrite : (fun j : Nat => Ent (mirπ π) (mirC C) (1 + (j : Int)) T) = f := by
    funext j
    change Ent (mirπ π) (mirC C) (1 + (j : Int)) T = EntL π C (-(j : Int)) T
    rw [EntL_eq_mir, show 1 - -(j : Int) = 1 + (j : Int) by omega]
  rw [hrewrite]
  exact sumB_add_one_le_tri f (by simpa [f] using hb) hdec hjump _

private theorem oc_shift {π : Rule} {q p : Dir × Nat} {k : Nat}
    (hk : oorb (clk π) q k = some p) (d : Dir) : ∀ n,
    oc π q d (k + n) = oc π q d k + oc π p d n := by
  intro n
  induction n with
  | zero => simp [oc, cntB]
  | succ n ih =>
    have hshift := oorb_add (clk π) q k n
    rw [hk] at hshift
    change oorb (clk π) q (k + n) = oorb (clk π) p n at hshift
    rw [show k + (n + 1) = k + n + 1 by omega, oc_succ, oc_succ, ih, hshift, Nat.add_assoc]

private theorem oc_all_defined {π : Rule} (hZ : NoZ π) (q : Dir × Nat) : ∀ n,
    oorb (clk π) q n ≠ none → oc π q Dir.L n + oc π q Dir.R n = n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hi := oorb_ne_none_of_le _ _ (show n ≤ n + 1 by omega) hn
    have hcount := ih hi
    cases hp : oorb (clk π) q n with
    | none => exact False.elim (hi hp)
    | some p =>
      cases hr : π p.1 p.2 with
      | none =>
        apply False.elim
        apply hn
        change (oorb (clk π) q n).bind (clk π) = none
        simp [hp, clk, hr]
      | some r =>
        obtain ⟨v, d⟩ := r
        rw [oc_succ, oc_succ, hp]
        cases d with
        | Z => exact False.elim (hZ _ _ _ _ hr rfl)
        | L => simp [exitB, hr]; omega
        | R => simp [exitB, hr]; omega

private theorem oorb_meet_at_start_le {α : Type} {G : α → Option α}
    (hinj : ∀ a b c, G a = some c → G b = some c → a = b)
    {a b p : α} {i j : Nat} (ha : oorb G a i = some p) (hb : oorb G b j = some p) :
    (∃ k, k ≤ i ∧ oorb G a k = some b) ∨ ∃ k, k ≤ j ∧ oorb G b k = some a := by
  induction i generalizing j p with
  | zero =>
    have h : a = p := Option.some.inj ha
    exact Or.inr ⟨j, Nat.le_refl _, hb.trans (congrArg some h.symm)⟩
  | succ i ih =>
    cases j with
    | zero =>
      have h : b = p := Option.some.inj hb
      exact Or.inl ⟨i + 1, Nat.le_refl _, ha.trans (congrArg some h.symm)⟩
    | succ j =>
      have hprev := oorb_meet_prev hinj ha hb
      cases h : oorb G b j with
      | none =>
        change (oorb G b j).bind G = some p at hb
        simp [h] at hb
      | some q =>
        rcases ih (hprev.trans h) h with ⟨k, hk, he⟩ | ⟨k, hk, he⟩
        · exact Or.inl ⟨k, by omega, he⟩
        · exact Or.inr ⟨k, by omega, he⟩

private theorem index_eq_of_path {α : Type} (G : α → Option α) (q : α)
    {N i j : Nat} {p : α} (hN : oorb G q N = none)
    (hi : oorb G q i = some p) (hj : oorb G q j = some p) : i = j := by
  refine Classical.byContradiction fun hn => ?_
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · exact oorb_ne_of_path _ _ hN h (by rw [hj]; simp) (hi.trans hj.symm)
  · exact oorb_ne_of_path _ _ hN h (by rw [hi]; simp) (hj.trans hi.symm)

private theorem cntB_join (p q : Nat → Bool) (k : Nat) : ∀ n,
    cntB (fun i => if i < k then p i else q (i - k)) (k + n) = cntB p k + cntB q n := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero, cntB]
    exact cntB_congr k (by intro i hi; simp [hi])
  | succ n ih =>
    rw [show k + (n + 1) = k + n + 1 by omega, cntB_succ, cntB_succ, ih]
    simp only [if_neg (show ¬ k + n < k by omega), show k + n - k = n by omega, Nat.add_assoc]

private theorem oc_joint_R_budget {π : Rule} (hZ : NoZ π) (hrev : Rev π) {m : Nat}
    (hm : 1 ≤ m) (hcl : Closed π m) {N M k n : Nat}
    (hL : oorb (clk π) (Dir.L, 0) N = none) (hR : oorb (clk π) (Dir.R, 0) M = none)
    (hdis : ∀ i j p, i < k → oorb (clk π) (Dir.L, 0) i = some p →
      oorb (clk π) (Dir.R, 0) j ≠ some p)
    (hno : ∀ j, oorb (clk π) (Dir.R, 0) j ≠ some (Dir.L, 0)) :
    oc π (Dir.L, 0) Dir.R k + oc π (Dir.R, 0) Dir.R n ≤ m - 1 := by
  let pt := fun i => if i < k then oorb (clk π) (Dir.L, 0) i else oorb (clk π) (Dir.R, 0) (i - k)
  let predicate := fun i => exitB π Dir.R (pt i)
  let value := fun i => wsym π (pt i) - 1
  have hpred : cntB predicate (k + n) =
      oc π (Dir.L, 0) Dir.R k + oc π (Dir.R, 0) Dir.R n := by
    unfold oc
    rw [← cntB_join]
    apply cntB_congr
    intro i _
    by_cases hi : i < k <;> simp [predicate, pt, hi]
  have hpos (i : Nat) (hi : predicate i = true) : 0 < wsym π (pt i) := by
    by_cases hik : i < k
    · simp only [predicate, pt, if_pos hik] at hi
      simpa only [pt, if_pos hik, flipD] using Nat.pos_of_ne_zero (exitB_wsym_ne_zero_of_path (d := Dir.R) hL hi)
    · refine Classical.byContradiction fun hzero => ?_
      simp only [predicate, pt, if_neg hik] at hi
      simp only [pt, if_neg hik] at hzero
      obtain ⟨p, v, hp, hπ, hw⟩ := exitB_true hi
      have hv : v = 0 := hw.symm.trans (Nat.eq_zero_of_not_pos hzero)
      apply hno (i - k + 1)
      change (oorb (clk π) (Dir.R, 0) (i - k)).bind (clk π) = _
      simp [hp, clk, hπ, flipD, hv]
  rw [← hpred]
  apply cntB_le_of_inj (k + n) (m - 1) predicate value
  · intro i _ hi
    obtain ⟨p, v, hp, hπ, hw⟩ := exitB_true hi
    have hvp : QValid m p := by
      by_cases hik : i < k
      · simp only [pt, if_pos hik] at hp
        exact oorb_valid hZ hcl (Dir.L, 0) ⟨by decide, by omega⟩ _ _ hp
      · simp only [pt, if_neg hik] at hp
        exact oorb_valid hZ hcl (Dir.R, 0) ⟨by decide, by omega⟩ _ _ hp
    have hv := hcl _ _ _ _ hvp.2 hπ
    have hv0 := hpos i hi
    dsimp [value]
    rw [hw] at hv0 ⊢
    omega
  · intro i j _ _ hi hj he
    obtain ⟨p, u, hp, hπu, hwu⟩ := exitB_true hi
    obtain ⟨q, v, hq, hπv, hwv⟩ := exitB_true hj
    have hu := hpos i hi
    have hv := hpos j hj
    dsimp [value] at he
    rw [hwu] at hu he
    rw [hwv] at hv he
    have e : u = v := by omega
    rw [← e] at hπv
    have hsame := hrev _ _ _ _ _ _ hπu hπv
    have epq : p = q := Prod.ext hsame.1 hsame.2
    subst q
    by_cases hik : i < k <;> by_cases hjk : j < k
    · exact index_eq_of_path _ _ hL (by simpa [pt, hik] using hp) (by simpa [pt, hjk] using hq)
    · exact False.elim (hdis i (j - k) p hik (by simpa [pt, hik] using hp) (by simpa [pt, hjk] using hq))
    · exact False.elim (hdis j (i - k) p hjk (by simpa [pt, hjk] using hq) (by simpa [pt, hik] using hp))
    · have eq := index_eq_of_path _ _ hR (show oorb (clk π) (Dir.R, 0) (i - k) = some p by simpa [pt, hik] using hp)
        (show oorb (clk π) (Dir.R, 0) (j - k) = some p by simpa [pt, hjk] using hq)
      omega

private theorem exitB_L_of_next_R {π : Rule} {q : Dir × Nat} {i v : Nat}
    (h : oorb (clk π) q (i + 1) = some (Dir.R, v)) :
    exitB π Dir.L (oorb (clk π) q i) = true := by
  change (oorb (clk π) q i).bind (clk π) = some (Dir.R, v) at h
  cases hp : oorb (clk π) q i with
  | none => simp [hp] at h
  | some p =>
    cases hπ : π p.1 p.2 with
    | none => simp [hp, clk, hπ] at h
    | some r =>
      obtain ⟨w, d⟩ := r
      have hm : some (flipD d, w) = some (Dir.R, v) := by simpa [hp, clk, hπ] using h
      have hf : flipD d = flipD Dir.L := congrArg Prod.fst (Option.some.inj hm)
      have he := flipD_inj hf
      rw [he] at hπ
      exact exitB_of hπ

private theorem left_prefix_to_right_bounds {π : Rule} (hZ : NoZ π) {m : Nat} (hm : 2 ≤ m)
    (hcl : Closed π m) {N M k n : Nat}
    (hL : oorb (clk π) (Dir.L, 0) N = none) (hR : oorb (clk π) (Dir.R, 0) M = none)
    (hcount : oc π (Dir.R, 0) Dir.L n = m - 2)
    (hk : oorb (clk π) (Dir.L, 0) k = some (Dir.R, 0))
    (hdis : ∀ i j p, i < k → oorb (clk π) (Dir.L, 0) i = some p →
      oorb (clk π) (Dir.R, 0) j ≠ some p) :
    1 ≤ oc π (Dir.L, 0) Dir.L k ∧ oc π (Dir.L, 0) Dir.L k ≤ 2 := by
  have hk0 : 0 < k := by
    cases k with
    | zero => simp [oorb] at hk
    | succ k => omega
  have hprev : oorb (clk π) (Dir.L, 0) ((k - 1) + 1) = some (Dir.R, 0) := by
    rwa [show (k - 1) + 1 = k by omega]
  have hlast := exitB_L_of_next_R hprev
  constructor
  · have hs := oc_succ π (Dir.L, 0) Dir.L (k - 1)
    rw [if_pos hlast, show k - 1 + 1 = k by omega] at hs
    omega
  · let p := fun i => exitB π Dir.L (oorb (clk π) (Dir.L, 0) i)
    let g := fun i => if wsym π (oorb (clk π) (Dir.L, 0) i) = 0 then 0 else 1
    have valid (i v : Nat) (ih : p i = true) (hw : wsym π (oorb (clk π) (Dir.L, 0) i) = v) : v < m := by
      have hn := exitB_left_next ih hw
      exact (oorb_valid hZ hcl (Dir.L, 0) ⟨by decide, by omega⟩ (i+1) _ hn).2
    have outside (i v : Nat) (hi : i < k) (ih : p i = true)
        (hw : wsym π (oorb (clk π) (Dir.L, 0) i) = v) (hv : v ≠ 0) (j : Nat) :
        oorb (clk π) (Dir.R, 0) j ≠ some (Dir.R, v) := by
      have hn := exitB_left_next ih hw
      have hil : i + 1 < k := by
        refine Classical.byContradiction fun h => ?_
        rw [show i + 1 = k by omega, hk] at hn
        cases hn
        exact hv rfl
      exact hdis (i + 1) j _ hil hn
    apply cntB_le_of_inj k 2 p g
    · intro i _ _
      dsimp [g]
      split <;> decide
    · intro i j hi hj hpi hpj he
      let u := wsym π (oorb (clk π) (Dir.L, 0) i)
      let v := wsym π (oorb (clk π) (Dir.L, 0) j)
      change (if u = 0 then 0 else 1) = (if v = 0 then 0 else 1) at he
      have hvu : u = v := by
        by_cases hu : u = 0 <;> by_cases hv : v = 0
        · exact hu.trans hv.symm
        · simp [hu, hv] at he
        · simp [hu, hv] at he
        · exact right_orbit_outside_symbol_unique hZ hm hcl hR hcount
            (valid i u hpi rfl) (valid j v hpj rfl)
            (outside i u hi hpi rfl hu) (outside j v hj hpj rfl hv)
      have hs := index_eq_of_path _ _ hL (exitB_left_next hpi hvu) (exitB_left_next hpj rfl)
      omega

/-- The intersecting saturated right-stop case: the second right boundary is at
most `m - 3`, and the remaining triangular corner loses one move on the left. -/
theorem HaltRun.cell_one_merge_budget {π : Rule} {C : Conf2} {T : Nat}
    (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 4 ≤ m)
    (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1)
    (ha : Ent π C 1 T = m - 1) (hc : 0 < Ent π C 2 T)
    (hmeet : ∃ i j p, oorb (clk π) (Dir.L, 0) i = some p ∧
      oorb (clk π) (Dir.R, 0) j = some p) :
    Ent π C 2 T ≤ m - 3 ∧ (EntL π C 0 T = m - 2 → Ent π C 2 T = m - 3 →
      outL π C T + 1 ≤ tri (EntL π C 0 T)) := by
  have ⟨haR, hbL, hcR, haL⟩ := hR.cell_one_orbit_counts hZ h0 hd hblank hx
  have hpath := hR.cell_one_orbit_stops hZ h0 hd hblank hx
  have hb := hR.root_left hZ h0 hd hblank (by omega)
  have hno (j : Nat) : oorb (clk π) (Dir.R, 0) j ≠ some (Dir.L, 0) := by
    intro hj
    have hshift := oc_shift hj Dir.R (Vis π C 0 T)
    have hc' := oc_le_before_undefined hpath Dir.R (j + Vis π C 0 T)
    have hdep := hR.depth_step hZ 1 (fun x _ => hblank x) (by omega)
    change Ent π C 2 T < Ent π C 1 T ∨ Ent π C 2 T = 0 at hdep
    rcases hdep with h | h <;> omega
  have hlam : ∃ k, oorb (clk π) (Dir.L, 0) k = some (Dir.R, 0) := by
    obtain ⟨i, j, p, hi, hj⟩ := hmeet
    rcases oorb_meet_at_start (fun _ _ _ hx hy => clk_inj hrev hx hy) hi hj with h | ⟨s, hs⟩
    · exact h
    · exact False.elim (hno s hs)
  obtain ⟨K, hK⟩ := hlam
  obtain ⟨k, _, _, hk, hfirst⟩ := exists_first
    (fun i => oorb (clk π) (Dir.L, 0) i = some (Dir.R, 0)) K 0 (by simpa using hK)
  have hLp : oorb (clk π) (Dir.L, 0) (k + (Vis π C 1 T + 1)) = none := by
    have he := oorb_add (clk π) (Dir.L, 0) k (Vis π C 1 T + 1)
    rw [hk] at he
    exact he.trans hpath
  have hdis (i j : Nat) (p : Dir × Nat) (hi : i < k)
      (hp : oorb (clk π) (Dir.L, 0) i = some p) :
      oorb (clk π) (Dir.R, 0) j ≠ some p := by
    intro hq
    rcases oorb_meet_at_start_le (fun _ _ _ hx hy => clk_inj hrev hx hy) hp hq with
      ⟨s, hs, hh⟩ | ⟨s, _, hh⟩
    · exact hfirst s (Nat.zero_le _) (by omega) hh
    · exact hno s hh
  have hpre := oc_joint_R_budget hZ hrev (by omega : 1 ≤ m) hcl hLp hpath
    (n := Vis π C 1 T) hdis hno
  have hkn : k ≤ Vis π C 0 T := by
    refine Classical.byContradiction fun hn => ?_
    have hmon := oc_mono π (Dir.L, 0) Dir.R (show Vis π C 0 T ≤ k by omega)
    omega
  let s := Vis π C 0 T - k
  have hs : k + s = Vis π C 0 T := by dsimp [s]; omega
  have hsr := oc_shift hk Dir.R s
  have hsl := oc_shift hk Dir.L s
  rw [hs, ← haR] at hsr
  rw [hs, ← hbL] at hsl
  have hused : oc π (Dir.R, 0) Dir.R s = Ent π C 2 T := by
    have hle := oc_le_before_undefined hpath Dir.R s
    omega
  have hn₂ := hR.Ent_eq_oc hZ hd 2 T (Nat.le_refl _)
  have hl₂ := hR.EntL_eq_oc hZ hd 2 T (Nat.le_refl _)
  rw [ip0_blank_pos C h0 hblank (by decide : (0 : Int) < 2)] at hn₂ hl₂
  change Ent π C 3 T = oc π (Dir.R, 0) Dir.R (Vis π C 2 T) at hn₂
  have hbal := hR.balance hZ 2 T (Nat.le_refl _)
  have hstart : P π C 0 = 0 := h0
  rw [hstart,hx,if_neg (by decide : ¬ (2 : Int) ≤ 0),if_neg (by decide : ¬ (2 : Int) ≤ 1)] at hbal
  have hdep := hR.depth_step hZ 2 (fun x _ => hblank x) (by omega)
  change Ent π C 3 T < Ent π C 2 T ∨ Ent π C 3 T = 0 at hdep
  have hs₂ : Vis π C 2 T ≤ s := by
    refine Classical.byContradiction fun hn => ?_
    have hmon := oc_mono π (Dir.R, 0) Dir.R (show s ≤ Vis π C 2 T by omega)
    rcases hdep with h | h <;> omega
  have hLused := oc_mono π (Dir.R, 0) Dir.L hs₂
  have hpreL := left_prefix_to_right_bounds hZ (by omega : 2 ≤ m) hcl hLp hpath
    (n := Vis π C 1 T) (by omega) hk hdis
  refine ⟨by omega, fun hbe hce => ?_⟩
  have hpreL1 : oc π (Dir.L, 0) Dir.L k = 1 := by omega
  have hpreR2 : oc π (Dir.L, 0) Dir.R k = 2 := by omega
  have hk3 : k = 3 := by have hh := oc_all_defined hZ (Dir.L, 0) k (by rw [hk]; simp); omega
  have hlast : exitB π Dir.L (oorb (clk π) (Dir.L, 0) 2) = true := by
    apply exitB_L_of_next_R
    rwa [← show k = 2 + 1 by exact hk3]
  have hlastR : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 2) = false := by
    obtain ⟨p, v, hp, hπ, _⟩ := exitB_true hlast
    rw [hp]
    exact exitB_ne hπ (by decide)
  rw [hk3] at hpreR2
  change (0 + (if exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0) then 1 else 0) +
    (if exitB π Dir.R (oorb (clk π) (Dir.L, 0) 1) then 1 else 0) +
    if exitB π Dir.R (oorb (clk π) (Dir.L, 0) 2) then 1 else 0) = 2 at hpreR2
  have hfirst : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0) = true := by
    cases he : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 0)
    · simp only [he, hlastR, Bool.false_eq_true, if_false, Nat.add_zero] at hpreR2
      split at hpreR2 <;> omega
    · rfl
  have hsecond : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 1) = true := by
    cases he : exitB π Dir.R (oorb (clk π) (Dir.L, 0) 1)
    · simp [he, hfirst, hlastR] at hpreR2
    · rfl
  exact hR.outL_add_one_le_of_two_initial_R hZ h0 hd hblank hx (by omega) hfirst hsecond

/-- Sharp bound for a run whose halting cell is immediately right of the initial cell. -/
theorem HaltRun.cell_one_stop_sharp {π : Rule} {C : Conf2} {T : Nat}
    (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m)
    (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hx : P π C T = 1) : T + 1 ≤ bbrev2SharpBound m := by
  apply hR.cell_one_stop_bound_of_orbit_condition hZ hm hcl h0 hd hblank hx
  intro hleft ha hc
  have hentry := (hR.cell_one_entries hZ hm hcl h0 hd hblank hx).2 hleft
  have hb := hR.root_left hZ h0 hd hblank (by omega)
  by_cases hmeet : ∃ i j p, oorb (clk π) (Dir.L, 0) i = some p ∧
      oorb (clk π) (Dir.R, 0) j = some p
  · by_cases hm4 : 4 ≤ m
    · exact Or.inr (hR.cell_one_merge_budget hZ hrev hm4 hcl h0 hd hblank hx ha hc hmeet)
    · have h3 : m = 3 := by omega
      omega
  · exact Or.inl (hR.cell_one_disjoint_budget hZ hrev (by omega) hcl h0 hd hblank hx ha hc
      (fun i j p hi hj => hmeet ⟨i,j,p,hi,hj⟩))

end URTM.TwoState
