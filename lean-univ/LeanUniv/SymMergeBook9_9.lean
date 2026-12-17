/-
  **URTM(9,9) without the halting quintuples** (the analogue of `Book.lean` for `SymMerge9_9.U`).
  `H` lists the 2 quintuples of `U` that enter a state without outgoing quintuples (0-shift, into the
  pseudo-states 10 and 11: the images of the halting quintuples of URTM(9,14); the merge sends
  the written tagged blank to `n′`), and `B = dropT U H` (58 quintuples).

  * `B_book`: `H` is exactly that list, `B` has 2 quintuples fewer than `U`, and every quintuple of `B`
    enters a state with outgoing quintuples (no pseudo-state is left).
  * `B_counts`: 9 states and 9 symbols, as `U`.
  * `isUTMStrict_B`: `DropGen.isUTMStrict_drop` applied to the body `SymMergeState.strictBody_mapQ_st`
    of the merged list `SymMerge9_9.U0` (the encoder of (10,8) with the merge applied, which starts in
    the state 0; the decoder first puts the halting ID back into the pseudo-state). The theorem is
    proved for `dropT SymMerge9_9.U0 H` and carried to `B` by `SymMergeDedup.isUTMStrict_congr`.
  * `B_blank`, `U_blank`, `U_countDesc`: the blank and the counts read off the tables.
  The finite facts are checked by `decide +kernel`.
-/
import LeanUniv.SymMerge9_9
import LeanUniv.SymMergeBook
import LeanUniv.MoritaCount

namespace URTM.Univ.SymMergeBook9_9
open URTM URTM.Univ.DropGen URTM.Univ.SymMerge URTM.Univ.SymMergeState URTM.Univ.MoritaCount
open URTM.Univ.SymMerge9_9 (U U0 U_det U_rev U_mem h s F hP hseh s0 s_primrec)

/-- The quintuples of `U` that enter a state without outgoing quintuples (0-shift). -/
def H : List Quint := [⟨0, 0, 3, .Z, 10⟩, ⟨1, 0, 3, .Z, 11⟩]

/-- **URTM(9,9) without the halting quintuples** (58 quintuples). -/
def B : List Quint := dropT U H

theorem B_book :
    H = U.filter (fun r => decide (r.q ∉ U.map Quint.p)) ∧
    B.length + 2 = U.length ∧ ∀ r ∈ B, r.q ∈ B.map Quint.p := by decide +kernel
theorem B_counts : Spec.NStates B = 9 ∧ Spec.NSyms B = 9 := by decide +kernel
theorem B_det : Spec.Deterministic B := deterministic_dropT _ U_det
theorem B_rev : Spec.Reversible B := reversible_dropT _ U_rev

/-- **URTM(9,9) without the halting quintuples is a UTM in the strict sense of Morita Def. 7.1.** -/
theorem isUTMStrict_B : Spec.IsUTMStrict B :=
  (SymMergeDedup.isUTMStrict_congr (SymMergeDedup.mem_dropT_congr U_mem H)).mpr
    (isUTMStrict_drop ((mapCode_primrec (symMap_primrec _)).to_comp.comp ComputableEnc.c10_8_computable)
      (U9_14.d9_14_computable.comp (mapCodeSt_primrec s_primrec).to_comp)
      ((SymMergeDedup.deterministic_congr U_mem).mp U_det)
      (by decide +kernel) (fun _ _ _ => by show (0 : ℕ) ∈ _; decide +kernel) (by decide +kernel)
      (strictBody_mapQ_st (s := s) (e := (· % 8)) U9_14.strictBody_U9_14
        (fun n a _ γ hγ => hP n a γ hγ) ((SymMergeDedup.deterministic_congr U_mem).mp U_det)
        (by decide) s0 SymMerge9_10.hd hseh))

/-- The blank is read in `B`, every symbol of `B` is read and written, and the counts of `B` are
    the numbers of distinct symbols and states that occur. -/
theorem B_blank :
    (∃ r ∈ B, r.s = 0) ∧ (Spec.symbols B).dedup.length = Spec.NSyms B ∧
    (∀ x ∈ Spec.symbols B, (∃ r ∈ B, r.s = x) ∧ (∃ r ∈ B, r.t = x)) ∧
    (Spec.states B).dedup.length = Spec.NStates B := by decide +kernel

/-- The same for `U` (the pseudo-states occur only as targets, so the state clause is left out). -/
theorem U_blank :
    (∃ r ∈ U, r.s = 0) ∧ (Spec.symbols U).dedup.length = Spec.NSyms U ∧
    (∀ x ∈ Spec.symbols U, (∃ r ∈ U, r.s = x) ∧ (∃ r ∈ U, r.t = x)) := by decide +kernel

/-- Morita's counts of `B` and of `U` (in `U` the two pseudo-states are counted). -/
theorem B_count : NStatesMorita B = 9 ∧ NSymsMorita B = 9 ∧ 0 ∈ Spec.symbols B := by decide +kernel
theorem U_countDesc : NStatesMorita U = 9 + 2 ∧ NSymsMorita U = 9 := by decide +kernel

end URTM.Univ.SymMergeBook9_9
