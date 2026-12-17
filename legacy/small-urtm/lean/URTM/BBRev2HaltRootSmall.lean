import URTM.BBRev2HaltRoot

namespace URTM.TwoState

variable {π : Rule} {C : Conf2} {T : Nat}

/-- The product upper bound at widths one through three, for a root stop. -/
theorem HaltRun.root_small_bound (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π)
    {m : Nat} (hm : 1 ≤ m) (hsmall : m ≤ 3) (hcl : Closed π m)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hhalt : P π C T = 0) : T + 1 ≤ m * (m + 1) := by
  let a := Ent π C 1 T
  let b := EntL π C 0 T
  obtain ⟨ha, hba, _⟩ := hR.root_entry_budget hZ hm hcl h0 hd hblank hhalt
  have hledger := hR.ledger hZ h0 T (Nat.le_refl _)
  rw [hhalt] at hledger
  change T + 0 = 2 * (outR π C T + outL π C T) at hledger
  have hright := hR.outR_le hZ h0 hblank
  have hleft := hR.outL_le hZ h0 hblank
  change a + 1 ≤ m at ha
  change b ≤ a at hba
  change outR π C T ≤ tri a at hright
  change outL π C T ≤ tri b at hleft
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with h | h | h
  · rw [h]
    have hRa := tri_mono (show a ≤ 0 by omega)
    have hLb := tri_mono (show b ≤ 0 by omega)
    change tri a ≤ 0 at hRa
    change tri b ≤ 0 at hLb
    omega
  · rw [h]
    have hRa := tri_mono (show a ≤ 1 by omega)
    have hLb := tri_mono (show b ≤ 1 by omega)
    change tri a ≤ 1 at hRa
    change tri b ≤ 1 at hLb
    omega
  · rw [h]
    have hRa := tri_mono (show a ≤ 2 by omega)
    change tri a ≤ 3 at hRa
    by_cases hb : b ≤ 1
    · have hLb := tri_mono hb
      change tri b ≤ 1 at hLb
      omega
    · have hLc := tri_mono (show b ≤ 2 by omega)
      change tri b ≤ 3 at hLc
      have hzero : Ent π C 2 T = 0 := by
        by_cases hc : 0 < Ent π C 2 T
        · have hmerge := hR.root_merge_constraints hZ hrev hm hcl h0 hd hblank hhalt
            (show a + 1 = m by omega) (show 0 < b by omega) hc
          have hb' := hmerge.1
          change b ≤ m - 3 at hb'
          omega
        · omega
      have htail := hR.outR_le_head_tri_tail hZ h0 hblank
      rw [hzero] at htail
      change outR π C T ≤ a + 0 at htail
      omega

/-- The sharp upper bound for a root stop at every positive width. -/
theorem HaltRun.root_sharp_bound_all (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π)
    {m : Nat} (hm : 1 ≤ m) (hcl : Closed π m)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hhalt : P π C T = 0) : T + 1 ≤ bbrev2SharpBound m := by
  by_cases hsmall : m ≤ 3
  · exact Nat.le_trans (hR.root_small_bound hZ hrev hm hsmall hcl h0 hd hblank hhalt)
      (Nat.le_max_left _ _)
  · exact hR.root_sharp_bound hZ hrev (by omega) hcl h0 hd hblank hhalt

#print axioms HaltRun.root_small_bound
#print axioms HaltRun.root_sharp_bound_all

end URTM.TwoState
