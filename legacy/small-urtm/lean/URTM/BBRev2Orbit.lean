import URTM.BBRev2Upper

namespace URTM.TwoState

/-- Two noninitial occurrences of a common point have the same predecessor. -/
theorem oorb_meet_prev {α : Type} {G : α → Option α}
    (hinj : ∀ a b c, G a = some c → G b = some c → a = b)
    {a b p : α} {i j : Nat}
    (ha : oorb G a (i + 1) = some p) (hb : oorb G b (j + 1) = some p) :
    oorb G a i = oorb G b j := by
  change (oorb G a i).bind G = some p at ha
  change (oorb G b j).bind G = some p at hb
  cases hleft : oorb G a i with
  | none => simp [hleft] at ha
  | some left =>
    cases hright : oorb G b j with
    | none => simp [hright] at hb
    | some right =>
      have hl : G left = some p := by simpa [hleft] using ha
      have hr : G right = some p := by simpa [hright] using hb
      exact congrArg some (hinj left right p hl hr)

/-- In a partial injection, intersecting orbits contain one of their two initial points. -/
theorem oorb_meet_at_start {α : Type} {G : α → Option α}
    (hinj : ∀ a b c, G a = some c → G b = some c → a = b)
    {a b p : α} {i j : Nat} (ha : oorb G a i = some p) (hb : oorb G b j = some p) :
    (∃ k, oorb G a k = some b) ∨ ∃ k, oorb G b k = some a := by
  induction i generalizing j p with
  | zero =>
    have h : a = p := Option.some.inj ha
    exact Or.inr ⟨j, hb.trans (congrArg some h.symm)⟩
  | succ i ih =>
    cases j with
    | zero =>
      have h : b = p := Option.some.inj hb
      exact Or.inl ⟨i + 1, ha.trans (congrArg some h.symm)⟩
    | succ j =>
      have hprev := oorb_meet_prev hinj ha hb
      cases horb : oorb G b j with
      | none =>
        change (oorb G b j).bind G = some p at hb
        simp [horb] at hb
      | some q => exact ih (hprev.trans horb) horb

private theorem exitB_oorb_succ {π : Rule} {q₀ : Dir × Nat} {d : Dir} {i : Nat}
    (hi : exitB π d (oorb (clk π) q₀ i) = true) :
    oorb (clk π) q₀ (i + 1) =
      some (flipD d, wsym π (oorb (clk π) q₀ i)) := by
  obtain ⟨p, v, hp, hr, hw⟩ := exitB_true hi
  change (oorb (clk π) q₀ i).bind (clk π) = _
  rw [hw, hp]
  simp [clk, hr]

/-- An exit whose image has the initial direction cannot write zero on a stopping orbit. -/
theorem exitB_wsym_ne_zero_of_path {π : Rule} {d : Dir} {N i : Nat}
    (hN : oorb (clk π) (flipD d, 0) N = none)
    (hi : exitB π d (oorb (clk π) (flipD d, 0) i) = true) :
    wsym π (oorb (clk π) (flipD d, 0) i) ≠ 0 := by
  intro hz
  have hs := exitB_oorb_succ hi
  rw [hz] at hs
  apply oorb_ne_of_path _ _ hN (show 0 < i + 1 by omega) (by rw [hs]; simp)
  exact hs.symm

/-- Reserve the initial zero point in the exit count. At equality the orbit
contains every valid point with the initial direction, by the `n`th point. -/
theorem oc_initial_direction_of_path {π : Rule} (hZ : NoZ π) {m : Nat}
    (hcl : Closed π m) (d : Dir) (hstart : QValid m (flipD d, 0)) {N : Nat}
    (hN : oorb (clk π) (flipD d, 0) N = none) (n : Nat) :
    oc π (flipD d, 0) d n + 1 ≤ m ∧
      (oc π (flipD d, 0) d n + 1 = m → ∀ v, v < m →
        ∃ i, i ≤ n ∧ oorb (clk π) (flipD d, 0) i = some (flipD d, v)) := by
  let P : Nat → Bool := fun i => exitB π d (oorb (clk π) (flipD d, 0) i)
  let g : Nat → Nat := fun i => wsym π (oorb (clk π) (flipD d, 0) i) - 1
  have hcount : cntB P n = oc π (flipD d, 0) d n := rfl
  have hpos : ∀ i, P i = true → 0 < wsym π (oorb (clk π) (flipD d, 0) i) := by
    intro i hi
    exact Nat.pos_of_ne_zero (exitB_wsym_ne_zero_of_path hN hi)
  have hlt : ∀ i, P i = true → g i < m - 1 := by
    intro i hi
    obtain ⟨p, v, hp, hr, hw⟩ := exitB_true hi
    have hpvalid := oorb_valid hZ hcl (flipD d, 0) hstart i p hp
    have hv := hcl _ _ _ _ hpvalid.2 hr
    have hvpos := hpos i hi
    dsimp [g]
    rw [hw] at hvpos ⊢
    omega
  have hinj : ∀ i j, P i = true → P j = true → g i = g j → i = j := by
    intro i j hi hj he
    have hpi := hpos i hi
    have hpj := hpos j hj
    dsimp [g] at he
    have hv : wsym π (oorb (clk π) (flipD d, 0) i) =
        wsym π (oorb (clk π) (flipD d, 0) j) := by omega
    have hsi := exitB_oorb_succ hi
    have hsj := exitB_oorb_succ hj
    have hsame : oorb (clk π) (flipD d, 0) (i + 1) =
        oorb (clk π) (flipD d, 0) (j + 1) := by rw [hsi, hsj, hv]
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact oorb_ne_of_path _ _ hN (Nat.succ_lt_succ h) (by rw [hsj]; simp) hsame
    · exact oorb_ne_of_path _ _ hN (Nat.succ_lt_succ h) (by rw [hsi]; simp) hsame.symm
  have hbudget := cntB_le_of_inj n (m - 1) P g
    (fun i _ hi => hlt i hi) (fun i j _ _ hi hj he => hinj i j hi hj he)
  have hm : 0 < m := hstart.2
  constructor
  · omega
  · intro hsat v hv
    by_cases hz : v = 0
    · subst v
      exact ⟨0, Nat.zero_le n, rfl⟩
    refine Classical.byContradiction fun hmiss => ?_
    have havoid : ∀ i, i < n → P i = true → g i ≠ v - 1 := by
      intro i hi hp he
      have hip := hpos i hp
      dsimp [g] at he
      have hw : wsym π (oorb (clk π) (flipD d, 0) i) = v := by omega
      have hs := exitB_oorb_succ hp
      rw [hw] at hs
      exact hmiss ⟨i + 1, by omega, hs⟩
    let P' : Nat → Bool := fun i => decide (i = n) || P i
    let g' : Nat → Nat := fun i => if i = n then v - 1 else g i
    have hlast : P' n = true := by simp [P']
    have hcnt : cntB P' (n + 1) = cntB P n + 1 := by
      rw [cntB_succ, if_pos hlast]
      congr 1
      apply cntB_congr
      intro i hi
      simp [P', show i ≠ n by omega]
    have hbudget' : cntB P' (n + 1) ≤ m - 1 := by
      apply cntB_le_of_inj (n + 1) (m - 1) P' g'
      · intro i hi hp
        by_cases hin : i = n
        · simp only [g', hin, if_true]; omega
        · have hp' : P i = true := by simpa [P', hin] using hp
          simpa [g', hin] using hlt i hp'
      · intro i j hi hj hp hq he
        by_cases hin : i = n <;> by_cases hjn : j = n
        · exact hin.trans hjn.symm
        · have hq' : P j = true := by simpa [P', hjn] using hq
          have h := havoid j (by omega) hq'
          exact False.elim (h (by simpa [g', hin, hjn] using he.symm))
        · have hp' : P i = true := by simpa [P', hin] using hp
          have h := havoid i (by omega) hp'
          exact False.elim (h (by simpa [g', hin, hjn] using he))
        · have hp' : P i = true := by simpa [P', hin] using hp
          have hq' : P j = true := by simpa [P', hjn] using hq
          exact hinj i j hp' hq' (by simpa [g', hin, hjn] using he)
    omega

end URTM.TwoState
