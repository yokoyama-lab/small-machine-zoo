/-
  **The sample inputs of the lockstep theorems are Morita's encodings** (T36, 2026-11-11).

  `LockstepBridge.idOf st pos xs` is an ID with an explicit tape. For URTM(10,7) the initial configuration of
  the simulation of a CTSH `C` on a word `w` is `URTM.CTSH.U10_7.encC10 C w` (typed; the same as Morita's
  encoding for (13,7), `encC10_eq`), and its Spec ID is `numCfg U13_7.num δ` of it. `encC10_idOf`: with `δ = 0`
  (cells counted from the left end of the encoding) this is `idOf 0 p xs`, where `p` is the position of the
  first symbol of `w` and `xs` the numbered tape list.
-/
import LeanUniv.LockstepBridge
import LeanUniv.U10_7

namespace URTM.Univ.LockstepInput
open URTM URTM.Spec URTM.KState URTM.CTSH URTM.Gen.K13_7 URTM.Univ.KToSpec URTM.Univ.LockstepBridge
open URTM.CTSH.U13_7 (nm13)
open URTM.CTSH.U10_7 (encC10 rep10 tapeList10)

/-- A numbered list tape (`CTSH.Sim.tp`, blank outside) is `tapeOf` of the numbered list. -/
theorem sym_tp {Q P S : Type} (N : Numbering Q P S) (b : S) (hb : N.sym b = 0) (L : List S) (x : ℤ) :
    N.sym (Sim.tp b L x) = tapeOf (L.map N.sym) x := by
  cases x with
  | ofNat i =>
    simp only [Sim.tp, tapeOf, Int.ofNat_eq_natCast, Int.natCast_nonneg, if_true, Int.toNat_natCast,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[i]? <;> simp [hb]
  | negSucc i =>
    have h : ¬ (0 : ℤ) ≤ Int.negSucc i := by omega
    simp [Sim.tp, tapeOf, h, hb]

/-- **The initial configuration of URTM(10,7) for the CTSH `C` and the word `w`**, as a Spec ID with cells
    counted from the left end: state 0 (`begin`), head on the first symbol of `w`, the numbered tape list. -/
theorem encC10_idOf (C : CTSH) (w : List Ch) :
    numCfg U13_7.num 0 (encC10 C w) =
      idOf 0 ((U13_7.RA nm13 C 0).length + 2) ((tapeList10 C 0 [] w).map U13_7.num.sym) := by
  simp only [numCfg, encC10, rep10, idOf, ID.mk.injEq]
  refine ⟨by decide, by simp, ?_⟩
  funext x
  rw [add_zero]
  exact sym_tp _ _ (by decide) _ x

end URTM.Univ.LockstepInput
