import URTM.BBRev2Upper

namespace URTM.TwoState

/-- A terminal clock point contributes no exit, and neither do later indices. -/
theorem oc_le_before_undefined {π : Rule} {q : Dir × Nat} {k : Nat}
    (h : oorb (clk π) q (k + 1) = none) (d : Dir) :
    ∀ n, oc π q d n ≤ oc π q d k := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases hn : n < k
    · exact oc_mono π q d (by omega)
    · have hnone : oorb (clk π) q (n + 1) = none := by
        have hh := oorb_none_mono (clk π) q (k + 1) (n - k) h
        rwa [show k + 1 + (n - k) = n + 1 by omega] at hh
      have hex : exitB π d (oorb (clk π) q n) = false := by
        cases hx : exitB π d (oorb (clk π) q n)
        · rfl
        · obtain ⟨p,v,hp,hπ,_⟩ := exitB_true hx
          change (oorb (clk π) q n).bind (clk π) = none at hnone
          rw [hp] at hnone
          simp [clk,hπ] at hnone
      rw [oc_succ]
      simpa [hex] using ih

variable {π : Rule} {C : Conf2} {T : Nat}

/-- Counters on the blank right half-line are nonincreasing with depth. -/
theorem HaltRun.ent_depth_mono (hR : HaltRun π C T) (hZ : NoZ π)
    (hblank : ∀ x, C.tape x = 0) (k : Int) (hk : C.pos < k) :
    ∀ n : Nat, Ent π C (k + (n : Int)) T ≤ Ent π C k T := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := hR.depth_step hZ (k + (n : Int)) (fun x _ => hblank x) (by omega)
    rw [show k + ((n + 1 : Nat) : Int) = k + (n : Int) + 1 by omega]
    rcases hd with hd | hd <;> omega

/-- The corresponding nonincreasing counters on the blank left half-line. -/
theorem HaltRun.entL_depth_mono (hR : HaltRun π C T) (hZ : NoZ π)
    (hblank : ∀ x, C.tape x = 0) (k : Int) (hk : k ≤ C.pos) (n : Nat) :
    EntL π C (k - (n : Int)) T ≤ EntL π C k T := by
  rw [EntL_eq_mir, EntL_eq_mir]
  have hh := hR.mir.ent_depth_mono (NoZ_mir hZ)
    (fun x => show C.tape (-x) = 0 from hblank (-x))
    (1 - k) (by show -C.pos < 1 - k; omega) n
  rwa [show 1 - (k - (n : Int)) = (1 - k) + (n : Int) by omega]

/-- A cell with the same initial clock point as the halting cell cannot use more
exits of either direction. -/
theorem HaltRun.oc_le_halt_cell (hR : HaltRun π C T) (hZ : NoZ π) (hd : C.dir = Dir.L)
    {x : Int} (hinit : ip0 C x = ip0 C (P π C T)) (d : Dir) :
    oc π (ip0 C x) d (Vis π C x T) ≤
      oc π (ip0 C (P π C T)) d (Vis π C (P π C T) T) := by
  rw [hinit]
  exact oc_le_before_undefined (hR.halt_orbit hZ hd) d _

/-- After normalization to initial direction L, the head halts at the root or at cell 1. -/
theorem HaltRun.halt_pos_zero_or_one (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0) :
    P π C T = 0 ∨ P π C T = 1 := by
  have start : P π C 0 = 0 := h0
  by_cases hleft : P π C T < 0
  · exfalso
    have hbal := hR.balance hZ 0 T (Nat.le_refl _)
    rw [if_pos (show (0 : Int) ≤ P π C 0 by omega), if_neg (show ¬ (0 : Int) ≤ P π C T by omega)] at hbal
    have hpos : 0 < EntL π C 0 T := by omega
    have hinit : ip0 C 0 = ip0 C (P π C T) := by
      rw [ip0_blank_nonpos C h0 hblank (by omega), ip0_blank_nonpos C h0 hblank (by omega)]
    have he0 := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
    have heh := hR.EntL_eq_oc hZ hd (P π C T) T (Nat.le_refl _)
    have hle : EntL π C 0 T ≤ EntL π C (P π C T) T := by
      rw [he0,heh]
      exact hR.oc_le_halt_cell hZ hd hinit Dir.L
    have hone := hR.depth_step_left hZ 0 (fun x _ => hblank x) (by omega)
    rw [show (0 : Int) - 1 = -1 by omega] at hone
    have htail := hR.entL_depth_mono hZ hblank (-1) (by omega) ((-1 - P π C T).toNat)
    rw [show (-1 : Int) - (((-1 - P π C T).toNat : Nat) : Int) = P π C T by omega] at htail
    clear he0 heh
    rcases hone with hone | hone <;> omega
  · by_cases hright : 2 ≤ P π C T
    · exfalso
      have hbal := hR.balance hZ 2 T (Nat.le_refl _)
      rw [if_neg (show ¬ (2 : Int) ≤ P π C 0 by omega), if_pos hright] at hbal
      have hpos : 0 < Ent π C 2 T := by omega
      have hinit : ip0 C 1 = ip0 C (P π C T) := by
        rw [ip0_blank_pos C h0 hblank (by omega), ip0_blank_pos C h0 hblank (by omega)]
      have he1 := hR.Ent_eq_oc hZ hd 1 T (Nat.le_refl _)
      have heh := hR.Ent_eq_oc hZ hd (P π C T) T (Nat.le_refl _)
      have hle : Ent π C 2 T ≤ Ent π C (P π C T + 1) T := by
        rw [show (2 : Int) = 1 + 1 by omega,he1,heh]
        exact hR.oc_le_halt_cell hZ hd hinit Dir.R
      have hone := hR.depth_step hZ 2 (fun x _ => hblank x) (by omega)
      rw [show (2 : Int) + 1 = 3 by omega] at hone
      have htail := hR.ent_depth_mono hZ hblank 3 (by omega) ((P π C T - 2).toNat)
      rw [show (3 : Int) + (((P π C T - 2).toNat : Nat) : Int) = P π C T + 1 by omega] at htail
      clear he1 heh
      rcases hone with hone | hone <;> omega
    · omega

/-- The last visited point of a nonhalting cell exits on the side of the halting cell. -/
theorem HaltRun.last_exit_towards_halt (hR : HaltRun π C T) (hZ : NoZ π)
    (hd : C.dir = Dir.L) {x : Int} (hx : P π C T ≠ x)
    (hvisit : ∃ t, t < T ∧ P π C t = x) :
    0 < Vis π C x T ∧
      exitB π (if x < P π C T then Dir.R else Dir.L)
        (oorb (clk π) (ip0 C x) (Vis π C x T - 1)) = true := by
  obtain ⟨t,ht,htx⟩ := hvisit
  obtain ⟨s,_,hbound,hsx,hlast⟩ := exists_last (fun u => P π C u = x) (T - 1 - t) t htx
  have hsT : s < T := by omega
  have hfresh (u : Nat) (hsu : s < u) (huT : u ≤ T) : P π C u ≠ x := by
    by_cases he : u = T
    · rwa [he]
    · exact hlast u hsu (by omega)
  have hv : Vis π C x T = Vis π C x s + 1 := by
    have e : T = s + 1 + (T - (s + 1)) := by omega
    rw [e, Vis_const π C x (s + 1) _ (fun u hu hT => hfresh u (by omega) (by omega)),
      Vis_succ_of π C x s hsx]
  have hidx : Vis π C x T - 1 = Vis π C x s := by omega
  have hclock := hR.clockL hZ hd x (s + 1) s (by omega) (by omega) hsx
  obtain ⟨v,d',hπ,_,hpos,_⟩ := step2_some π (hR.step s hsT)
  change π (tr π C s).dir ((tr π C s).tape (P π C s)) = some (v,d') at hπ
  rw [hsx] at hπ
  have hpnext : P π C (s + 1) = move d' x := by
    show (tr π C (s + 1)).pos = move d' x
    rw [hpos, show (tr π C s).pos = x from hsx]
  have hside := hR.same_side hZ x (s + 1) (T - (s + 1)) (by omega)
    (fun u hu hT => hfresh u (by omega) (by omega))
  rw [show s + 1 + (T - (s + 1)) = T by omega] at hside
  have he : (if x < P π C T then Dir.R else Dir.L) = d' := by
    cases d' with
    | Z => exact (hZ _ _ _ _ hπ rfl).elim
    | L =>
      have hLT := hside.1 (by rw [hpnext,move_L]; omega)
      exact if_neg (by omega)
    | R =>
      have hGT := hside.2 (by rw [hpnext,move_R]; omega)
      exact if_pos hGT
  refine ⟨by omega,?_⟩
  rw [hidx,hclock,he]
  exact exitB_of (p := ((tr π C s).dir,(tr π C s).tape x)) hπ

/-- With initially blank tape and direction L, the initial rule cannot move left
in a halting run. It would repeat on fresh blank cells at every step. -/
theorem HaltRun.initial_left_impossible (hR : HaltRun π C T) (hd : C.dir = Dir.L)
    (h0 : C.pos = 0) (hblank : ∀ x, C.tape x = 0) {v : Nat} :
    π Dir.L 0 ≠ some (v, Dir.L) := by
  intro hL
  have traj : ∀ n, n ≤ T →
      P π C n = -(n : Int) ∧ (tr π C n).dir = Dir.L ∧ (tr π C n).tape (P π C n) = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      cases n with
      | zero => exact ⟨h0,hd,hblank _⟩
      | succ n =>
        obtain ⟨hp,hdir,hread⟩ := ih n (by omega) (by omega)
        obtain ⟨w,d',hπ,_,hpos,hd'⟩ := step2_some π (hR.step n (by omega))
        change π (tr π C n).dir ((tr π C n).tape (P π C n)) = some (w,d') at hπ
        rw [hdir,hread,hL] at hπ
        have he : d' = Dir.L := (Prod.mk.inj (Option.some.inj hπ)).2.symm
        rw [he] at hpos hd'
        have hp' : P π C (n + 1) = -((n + 1 : Nat) : Int) := by
          change (tr π C (n + 1)).pos = _
          rw [hpos,move_L,show (tr π C n).pos = -(n : Int) from hp]
          omega
        have hno (u : Nat) (hu : u < n + 1) : P π C u ≠ P π C (n + 1) := by
          have hpU := (ih u (by omega) (by omega)).1
          rw [hpU,hp']
          omega
        have htape := hR.cell_frozen (P π C (n + 1)) 0 (n + 1) (by omega)
          (fun u _ hu => hno u (by omega))
        rw [Nat.zero_add, tr_zero] at htape
        exact ⟨hp',hd',htape.trans (hblank _)⟩
  obtain ⟨_,hdir,hread⟩ := traj T (Nat.le_refl _)
  have stopped := hR.clk_halt
  rw [hdir,hread] at stopped
  simp [clk,hL] at stopped

/-- A non-immediate halting run in the normalized orientation begins with R. -/
theorem HaltRun.first_exit_right (hR : HaltRun π C T) (hZ : NoZ π)
    (hd : C.dir = Dir.L) (h0 : C.pos = 0) (hblank : ∀ x, C.tape x = 0) (hT : 0 < T) :
    ∃ v, π Dir.L 0 = some (v, Dir.R) := by
  obtain ⟨v,d,hπ,_,_,_⟩ := step2_some π (hR.step 0 hT)
  rw [tr_zero,hd,hblank] at hπ
  cases d with
  | Z => exact (hZ _ _ _ _ hπ rfl).elim
  | L => exact (hR.initial_left_impossible hd h0 hblank hπ).elim
  | R => exact ⟨v,hπ⟩

#print axioms oc_le_before_undefined
#print axioms HaltRun.halt_pos_zero_or_one
#print axioms HaltRun.last_exit_towards_halt
#print axioms HaltRun.first_exit_right

end URTM.TwoState
