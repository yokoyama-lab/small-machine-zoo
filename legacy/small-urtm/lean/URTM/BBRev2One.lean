import URTM.TSDMono

namespace URTM.TwoState

/-- With one symbol and two possible next states, a blank run that halts
    makes at most one successful step. -/
theorem bbrev2_one_step_bound {tbl : List Quint}
    (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) (hcl : QClosed tbl 1)
    {T : Nat} (hR : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) : T + 1 ≤ 2 := by
  let C := qtr tbl (⟨0, 0, fun _ => 0⟩ : QConf)
  have step (t : Nat) (ht : t < T) : qstep tbl (C t) = some (C (t + 1)) :=
    hR.step t ht
  have valid : ∀ t ≤ T, (∀ x, (C t).tape x = 0) ∧ ((C t).st = 0 ∨ (C t).st = 1) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨fun _ => rfl, Or.inl rfl⟩
    | succ t ih =>
      intro ht
      have hb := (ih (by omega : t ≤ T)).1
      obtain ⟨r, hr, hf, hnext⟩ := qstep_some (step t (by omega))
      have hread : r.s = 0 := (find?_spec hf).2.2.trans (hb (C t).pos)
      have hw : r.t = 0 := by
        have hlt := hcl r hr (by rw [hread]; decide)
        omega
      change (∀ x, (C (t + 1)).tape x = 0) ∧ _
      rw [hnext]
      exact ⟨fun x => by simp [write, hw, hb], hst r hr⟩
  have halted : find? tbl (C T).st 0 = none := by
    have hd := hR.dead
    rw [qrun_succ_right, hR.run T (Nat.le_refl T)] at hd
    change qstep tbl (C T) = none at hd
    unfold qstep at hd
    rw [(valid T (Nat.le_refl T)).1 (C T).pos] at hd
    cases h : find? tbl (C T).st 0 with
    | none => rfl
    | some r => simp [h] at hd
  have transition (t : Nat) (ht : t < T) :
      ∃ r, find? tbl (C t).st 0 = some r ∧ (C (t + 1)).st = r.q := by
    obtain ⟨r, _, hf, hnext⟩ := qstep_some (step t ht)
    rw [(valid t (by omega)).1 (C t).pos] at hf
    exact ⟨r, hf, congrArg QConf.st hnext⟩
  by_cases hbound : T + 1 ≤ 2
  · exact hbound
  exfalso
  let i := T - 2
  let j := T - 1
  have hiT : i < T := by dsimp [i]; omega
  have hjT : j < T := by dsimp [j]; omega
  have hij : i + 1 = j := by dsimp [i, j]; omega
  have hjend : j + 1 = T := by dsimp [j]; omega
  obtain ⟨ri, hri, houti⟩ := transition i hiT
  obtain ⟨rj, hrj, houtj⟩ := transition j hjT
  have hi_ne : (C i).st ≠ (C T).st := by
    intro h
    rw [h, halted] at hri
    cases hri
  have hj_ne : (C j).st ≠ (C T).st := by
    intro h
    rw [h, halted] at hrj
    cases hrj
  have heq : (C i).st = (C j).st := by
    have hi := (valid i (Nat.le_of_lt hiT)).2
    have hj := (valid j (Nat.le_of_lt hjT)).2
    have hend := (valid T (Nat.le_refl T)).2
    omega
  have hr : ri = rj := by
    rw [heq, hrj] at hri
    exact (Option.some.inj hri).symm
  apply hj_ne
  calc
    (C j).st = ri.q := by rwa [hij] at houti
    _ = rj.q := congrArg Quint.q hr
    _ = (C T).st := by rw [hjend] at houtj; exact houtj.symm

/-- A single right-moving rule reaches the bound in the reversible model. -/
theorem bbrev2_one_attained :
    ∃ tbl : List Quint, reversible tbl = true ∧ deterministic tbl = true ∧
      (∀ r ∈ tbl, r.p = 0 ∨ r.p = 1) ∧ (∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ QClosed tbl 1 ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ 1 := by
  let tbl : List Quint := [⟨0, 0, 0, Dir.R, 1⟩]
  refine ⟨tbl, by decide, by decide, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩⟩
  · intro r hr
    simp [tbl] at hr
    subst r
    exact Or.inl rfl
  · intro r hr
    simp [tbl] at hr
    subst r
    exact Or.inr rfl
  · intro r hr
    simp [tbl] at hr
    subst r
    decide
  · unfold QClosed
    decide

#print axioms bbrev2_one_step_bound
#print axioms bbrev2_one_attained

end URTM.TwoState
