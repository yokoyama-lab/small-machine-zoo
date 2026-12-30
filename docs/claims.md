# Claims and Lean entry points

This table maps the statements of the paper ([note.tex](../paper/note.tex)) to
formal statements. Read the theorem hypotheses in the linked source. The
identifiers refer to formal statements, not to an independent guarantee that
the definitions match the intended mathematics.

## Definitions

| Paper | Lean |
|---|---|
| Quintuples, IDs, runs, halting, determinism, reversibility, `NStates`, `NSyms`, `toID`, `IsIDOf`, the enumeration `tm`, `IsUTM` | [Spec.lean](../lean-univ/LeanUniv/Spec.lean) (byte-identical copy in [lean-meta](../legacy/small-urtm/lean-meta/URTMMeta/Spec.lean)) |
| `IsUTMStrict` (definition of universality) | [Strict.lean](../lean-univ/LeanUniv/Strict.lean) (copy in [lean-meta](../legacy/small-urtm/lean-meta/URTMMeta/Strict.lean), identical up to imports) |
| Cyclic tag systems with halting condition | `URTM.CTSH` in [CTSH.lean](../lean/URTM/CTSH.lean) |
| For deterministic tables, `IsUTMStrict` implies the formulation on string IDs | `URTM.Univ.StringID.isUTM_Morita`, `isUTM_MoritaStrict` in [StringID.lean](../lean-univ/LeanUniv/StringID.lean); applied to the witnesses in [FinalString.lean](../lean-univ/LeanUniv/FinalString.lean) |

The paper's `rho` is named `s` in the symbol-merging source. Its machine index
`i` is named `n` in several Lean definitions. These are notation changes only.

## Constructions (Section 3)

| Paper statement | Lean identifier / module |
|---|---|
| Symbol-count formulas: `(2m+1)n`, `(m+1)n`, the reverse-counting bound `(max(m+,m-)+1)n`, the block formula, `N(2M-1)`, and the formula of the improved three-state conversion | `URTM.Univ.FinalFormulas.morita4_formula`, `kstate4_formula`, `eps4_formula`, `blocks_formula`, `morita3_formula`, `three_formula` in [FinalFormulas.lean](../lean-univ/LeanUniv/FinalFormulas.lean); `URTM.Univ.FinalValues.three_formula_eq` in [FinalValues.lean](../lean-univ/LeanUniv/FinalValues.lean) |
| State count of the `k`-bit two-symbol conversion | `morita2_formula` (two bits) in FinalFormulas.lean; `morita2k_formula` in FinalValues.lean |
| `(10,8)` gives 168, 88, and 48 symbols under the three four-state conversions | `morita4_10_8`, `kstate4_10_8`, `eps4_10_8` in FinalFormulas.lean |
| The disjoint-ranges machine with four states and 88 symbols is universal in the sense of the definition | `URTM.Univ.Final4_88.exists_urtm_4_88` in [Final4_88.lean](../lean-univ/LeanUniv/Final4_88.lean); the witness is the four-state conversion of `(10,8)` with its states renamed to `Fin 4` (`URTM.Univ.U4_88.U_is_conv` in [U4_88.lean](../lean-univ/LeanUniv/U4_88.lean)); CTSH simulation `URTM.CTSH.U4_88B.urtm4_88B_simulates_ctsh` in [CTSH4_88BMain.lean](../lean/URTM/CTSH4_88BMain.lean), carried over by the renaming lemmas of [KStateRen.lean](../lean/URTM/KStateRen.lean) |
| The reverse-counting machine with four states and 48 symbols simulates an arbitrary CTSH, and it is universal in the sense of the definition | `URTM.CTSH.U4_48.urtm4_48_simulates_ctsh` in [CTSH4_48Main.lean](../lean/URTM/CTSH4_48Main.lean); general theorem `URTM.KStateEps.econv_main` in [KStateEps.lean](../lean/URTM/KStateEps.lean); universality `URTM.Univ.Final4_48.exists_urtm_4_48` in [Final4_48.lean](../lean-univ/LeanUniv/Final4_48.lean), through the same table as a block conversion (`URTM.CTSH.U4_48B.same_as_eps` in [CTSH4_48BMain.lean](../lean/URTM/CTSH4_48BMain.lean)) |
| The six machines of the block-decomposition table, their counts, and their universality | `URTM.Univ.FinalBlocks.exists_urtm_<m>_<n>` in [FinalBlocks.lean](../lean-univ/LeanUniv/FinalBlocks.lean); `blocks_<m>_<n>` in FinalFormulas.lean |
| Merging the fixed tables of the block-decomposition table removes one to three symbols | `URTM.Univ.FinalMerge.exists_urtm_4_45`, `5_42`, `6_36`, `7_31`, `8_26` in [FinalMerge.lean](../lean-univ/LeanUniv/FinalMerge.lean) (five of the six tables; see the list at the end) |
| Theorem (symbol merging) | `URTM.Univ.SymMerge.isUTMStrict_mapQ` in [SymMerge.lean](../lean-univ/LeanUniv/SymMerge.lean) |
| Relaxed conflict condition: quintuples that become the same quintuple after merging are kept as one | `URTM.Univ.SymMergeDedup.isUTMStrict_congr` in [SymMergeDedup.lean](../lean-univ/LeanUniv/SymMergeDedup.lean) (tables with the same members agree on `IsUTMStrict`); used for `(4,41)`, `(5,37)`, and `(5,38)`, whose table `U` is the merged table with its repeated quintuples removed ([SymMerge4_41.lean](../lean-univ/LeanUniv/SymMerge4_41.lean), [SymMerge5_37.lean](../lean-univ/LeanUniv/SymMerge5_37.lean), [SymMerge5_38.lean](../lean-univ/LeanUniv/SymMerge5_38.lean)) |
| Numbers of symbols before and after symbol merging | `UB_counts` and `U_counts` in `SymMerge<m>_<n>.lean`, for example [SymMerge4_41.lean](../lean-univ/LeanUniv/SymMerge4_41.lean) |
| Three states: 36,654, 18,476, 1,820, 659, and 600 symbols for `(32,3)` | `morita3_32_3`, `three_32_3` in FinalFormulas.lean; `shared3_32_3`, `pruned3_32_3`, `three_32_3_659`, `three_32_3_600_eq` in FinalValues.lean |
| The 18,476-symbol three-state machine (Morita's three-state conversion of `(32,3)` with the up and down marks shared and all counters kept) is universal in the sense of the definition | `URTM.Univ.Final3_18476.exists_urtm_3_18476` in [Final3_18476.lean](../lean-univ/LeanUniv/Final3_18476.lean); the witness is the numbering of that conversion (`URTM.Univ.U3_18476.U_is_conv` in [Num3_18476.lean](../lean-univ/LeanUniv/Num3_18476.lean)); CTSH simulation `URTM.CTSH.U3_18476.urtm3_18476_simulates_ctsh` in [CTSH3_18476Main.lean](../lean/URTM/CTSH3_18476Main.lean); universality proof in [U3_18476.lean](../lean-univ/LeanUniv/U3_18476.lean). The table is not written out; its counts, determinism, and reversibility are carried through an injective numbering ([NumCount.lean](../lean-univ/LeanUniv/NumCount.lean)) |
| The 659-symbol three-state table from `(32,3)` (without reflection) is universal in the sense of the definition | `URTM.Univ.Final3_659.exists_urtm_3_659` in [Final3_659.lean](../lean-univ/LeanUniv/Final3_659.lean); the witness is the conversion (`URTM.Univ.U3_659.U_is_conv` in [Num3_659.lean](../lean-univ/LeanUniv/Num3_659.lean)); CTSH simulation `URTM.Univ.Sim3_659.urtm3_659_simulates_ctsh` in [Sim3_659.lean](../lean-univ/LeanUniv/Sim3_659.lean); universality proof in [U3_659.lean](../lean-univ/LeanUniv/U3_659.lean) |
| Two symbols: `(24,4)` gives `(138,2)`; `(13,7)` gives 169, 149, 135, and 92 states | `morita2_24_4` in FinalFormulas.lean; `morita2_13_7`, `codeopt2_13_7`, `fewsym135_13_7`, `fewsym92_13_7` in FinalValues.lean |
| The two-symbol tables with 92, 92, 108, 115, and 115 states from `(10,8)`, `(24,4)`, `(15,6)`, `(17,5)`, and `(32,3)` are universal | `URTM.Univ.FinalFewSym.exists_urtm_92_2_of_10_8`, `exists_urtm_92_2_of_24_4`, `exists_urtm_108_2_of_15_6`, `exists_urtm_115_2_of_17_5`, `exists_urtm_115_2_of_32_3` in [FinalFewSym.lean](../lean-univ/LeanUniv/FinalFewSym.lean); CTSH simulation in `CTSH<m>_2_<m'>_<n'>Main.lean`, for example [CTSH92_2_10_8Main.lean](../lean/URTM/CTSH92_2_10_8Main.lean) |

## The 13 points (Section 4)

| Paper statement | Lean identifier / module |
|---|---|
| Theorem (existence) for all 13 points | `URTM.Univ.FinalAgree.records_spec` in [FinalAgree.lean](../lean-univ/LeanUniv/FinalAgree.lean) |
| `(3,600)` | `URTM.Univ.Final3_600.exists_urtm_3_600` |
| `(4,41)`, `(5,37)`, `(6,30)`, `(7,28)`, `(8,21)` | `URTM.Univ.FinalSymMerge.exists_urtm_<m>_<n>` (the same file keeps `exists_urtm_4_42`, `exists_urtm_5_38`, and `exists_urtm_5_39`, earlier points now dominated by `(4,41)` and `(5,37)`) |
| `(85,2)` | `URTM.Univ.Final85_2.exists_urtm_85_2` |
| `(10,8)` | `URTM.Univ.Final10_8.exists_urtm_10_8` |
| `(13,7)`, `(15,6)`, `(17,5)`, `(24,4)`, `(32,3)` | `URTM.Univ.FinalMorita.exists_urtm_<m>_<n>` |
| A machine that simulates an arbitrary CTSH, with primitive recursive encoding and readout, satisfies `IsUTMStrict` | `URTM.Univ.ChainGen.isUTMStrict_of_ctsh` in [ChainGen.lean](../lean-univ/LeanUniv/ChainGen.lean) |
| Agreement of the witnesses (a sentence in Section 4; it follows directly from Definition 4) | `URTM.Univ.Agree.isUTMStrict_agree` in [Agree.lean](../lean-univ/LeanUniv/Agree.lean); for the 13 witnesses, `URTM.Univ.FinalAgree.records_agree` |
| The theorem also holds without the two halting quintuples | [FinalBook.lean](../lean-univ/LeanUniv/FinalBook.lean), [FinalSymMergeBook.lean](../lean-univ/LeanUniv/FinalSymMergeBook.lean) |
| Every target is a source state, the blank occurs, every symbol is read and written, and the counts under Morita's convention | [FinalBlank.lean](../lean-univ/LeanUniv/FinalBlank.lean), [FinalBlank3_600.lean](../lean-univ/LeanUniv/FinalBlank3_600.lean), [FinalSymMergeBlank.lean](../lean-univ/LeanUniv/FinalSymMergeBlank.lean), [FinalMoritaCount.lean](../lean-univ/LeanUniv/FinalMoritaCount.lean), [FinalSymMergeMoritaCount.lean](../lean-univ/LeanUniv/FinalSymMergeMoritaCount.lean) |

## Nonexistence (Sections 5 and 6)

| Paper statement | Lean identifier / module |
|---|---|
| Theorem (halting of two-state RTMs), uniform in the table | `URTM.Spec.halting_decidable_uniform` in [Uniform.lean](../legacy/small-urtm/lean-meta/URTMMeta/Uniform.lean), with `TwoStateRTM` in Spec.lean |
| Corollary, first part | `URTM.Spec.no_le_two_state_URTM`, `no_le_two_state_URTMStrict` in [Corners.lean](../legacy/small-urtm/lean-meta/URTMMeta/Corners.lean) |
| Corollary, second part: one `tm(i)` that no deterministic and reversible table with at most two states simulates | `URTM.Spec.le_two_state_class_not_universal` in Corners.lean. `URTM.Spec.two_state_class_not_universal` in [SpecThm.lean](../legacy/small-urtm/lean-meta/URTMMeta/SpecThm.lean) is the special case with a single halting target |
| (Not stated in the paper, as it is immediate: the tape never changes) A table with at most one symbol is not universal | `URTM.Spec.no_one_symbol_UTM` in Corners.lean |
| Theorem (at most one left-moving quintuple), and the mirror image | `URTM.Spec.no_URTM_oneL`, `no_URTM_oneR` in [Pav73.lean](../legacy/small-urtm/lean-meta/URTMMeta/Pav73.lean) |
| Theorem (three states and two symbols) | `URTM.Meta.no_three_two_URTMStrict_spec` in [ThreeStrictSpec.lean](../legacy/small-urtm/lean-meta/URTMMeta/ThreeStrictSpec.lean), with `Spec.Deterministic` and `Spec.Reversible` of Spec.lean. Its proof removes repeated quintuples (`URTM.Meta.isUTMStrict_congr_mem`: tables with the same members agree on `IsUTMStrict`) and applies `URTM.Meta.no_three_two_URTMStrict_all` in [ThreeStrictAll.lean](../legacy/small-urtm/lean-meta/URTMMeta/ThreeStrictAll.lean), whose hypothesis `RTM32` in [ThreeNorm.lean](../legacy/small-urtm/lean/URTM/ThreeNorm.lean) uses the Boolean `deterministic` and `reversible` checks |
| The string-ID form is not vacuous: the `(85,2)` witness satisfies it | `URTM.Meta.Sat.exists_moritaOver_single_of_strict` in [MoritaOverSingle.lean](../legacy/small-urtm/lean-meta/URTMMeta/MoritaOverSingle.lean), together with `exists_urtm_85_2` in the other environment |

The two environments do not link into one Lean process. The proof of each
theorem is checked in its own environment, and equality of the copied `Spec`
and `Strict` source is checked separately.

## Step counts and published runs (Section 7)

| Paper statement | Lean identifier / module |
|---|---|
| Exact step counts of Morita's Lemma 5.9 | `URTM.Conv59.step_sim_exact`, `run_sim_exact`, `halts_sim_exact` in [Conv59Exact.lean](../lean/URTM/Conv59Exact.lean) |
| Exact step counts of Morita's Lemma 5.10 | `URTM.Conv510.step_sim_exact`, `stepW_sim`, `haltsW_sim` in [Conv510Exact.lean](../lean/URTM/Conv510Exact.lean) |
| Halting step counts of the published test runs of eight of Morita's machines, with 1,173 for the `(13,7)` example whose file states 1,073 | Generated `URTM.Gen.C<m>_<n>`, imported by [PaperTraces.lean](../lean/PaperTraces.lean) |
| The three runs of `(3,36654)` take 471,798, 2,348,492, and 57,220 steps (running the table) | Generated `URTM.Gen.S3_36654` (`case1` to `case3`, `steps1` to `steps3`) |
| The same counts from the run of `(32,3)` and the step counts of Lemmas 5.9 and 5.10, and the two routes prove the same statement | Generated `URTM.Gen.W3_36654` and `URTM.Gen.W3_36654Same` (`same1` to `same3`), using [CTSH3_36654Cost.lean](../lean/URTM/CTSH3_36654Cost.lean) |

Run `tools/prepare.sh` to produce the generated files before building.
The original downloaded file is left unchanged; the generator records the
corrected `(13,7)` count. Finite trace checks supplement the general proofs and
are not a proof of universality by themselves.

## Results after the paper

The following existence theorems were proved after the paper, in the development
repository, with the same `IsUTMStrict` and the same proof route (a CTSH
simulation with primitive recursive encoding and readout). Since the update of
2026-11-16, their Lean modules are part of this source snapshot: the roots
`LeanUniv.Final10_7` and `LeanUniv.Final9_8`, and `LeanUniv.FinalSymMerge`
(imported through the existing roots) for the four symbol-merging points. Each
point also has the variants `_book` (without the two halting quintuples),
`_blank`, and `_moritaCount`. The tables are in [tables/](../tables/README.md).

| Point | Lean identifier | Construction |
|---|---|---|
| `(4,38)`, `(5,36)`, `(6,28)`, `(7,26)` | `URTM.Univ.FinalSymMerge.exists_urtm_4_38`, `exists_urtm_5_36`, `exists_urtm_6_28`, `exists_urtm_7_26` | Block decomposition and symbol merging that allows coinciding rules, from `(10,7)` (`(4,38)`, `(5,36)`) and from `(9,8)` (`(6,28)`, `(7,26)`) |
| `(10,7)` | `URTM.Univ.Final10_7.exists_urtm_10_7` | From `(13,7)` through `(12,7)` and `(11,7)`: each time, a state is merged into another with tags on cells, and then symbols are merged |
| `(9,8)` | `URTM.Univ.Final9_8.exists_urtm_9_8` | One more such step applied to `(10,7)` |

With these, the non-dominated points are `(3,600)`, `(4,38)`, `(5,36)`,
`(6,28)`, `(7,26)`, `(8,21)`, `(9,8)`, `(10,7)`, `(15,6)`, `(17,5)`, `(24,4)`,
`(32,3)`, and `(85,2)`. These are upper bounds by construction, not claims of
minimality.

## Further results of the development repository (added 2026-12-17)

The following theorems were proved in the development repository and were not
part of earlier snapshots. Their modules are built and audited by the same
verification script. Each item states its scope; none of them is a claim of
minimality over all URTMs, and none of them alone settles the four-state,
two-symbol case (see "Four states and two symbols" below).

### Existence: intermediate points

These points are dominated by the current record points. They are steps of the
constructions of `(10,7)` and `(9,8)`.

| Point | Lean identifier | Construction |
|---|---|---|
| `(9,10)` | `URTM.Univ.Final9_10.exists_urtm_9_10` in [Final9_10.lean](../lean-univ/LeanUniv/Final9_10.lean) | The table of `(9,14)` with four pairs of symbols merged |
| `(9,9)` | `URTM.Univ.Final9_9.exists_urtm_9_9` in [Final9_9.lean](../lean-univ/LeanUniv/Final9_9.lean) | The table of `(9,14)` with five pairs of symbols merged; the decoder reads the merged symbols back according to the halting state |
| `(11,7)` | `URTM.Univ.Final11_7.exists_urtm_11_7` in [Final11_7.lean](../lean-univ/LeanUniv/Final11_7.lean) | Morita's `(13,7)` with two pairs of states merged, the differences carried by rewriting symbols during sweeps |

Each has the variants `_book`, `_blank`, and `_moritaCount`. The two forms of
symbol merging used here are `URTM.Univ.SymMergeMod.isUTMStrict_mapQ_mod`
([SymMergeMod.lean](../lean-univ/LeanUniv/SymMergeMod.lean); the merged symbols
only have to agree under a map through which the decoder reads) and
`URTM.Univ.SymMergeState.isUTMStrict_mapQ_st`
([SymMergeState.lean](../lean-univ/LeanUniv/SymMergeState.lean); one readback
map per halting state).

### Conversion: lockstep recolouring

| Statement | Lean identifier / module |
|---|---|
| If a parent table simulates CTSHs and a child table is related to it by a recolouring of the tape by zones and a map of states that passes a finite check, then the child satisfies the same three clauses of CTSH simulation | `URTM.Lockstep.recolor_simulates` (abstract form `lockstep_simulates`) in [Lockstep.lean](../lean/URTM/Lockstep.lean) |
| The CTSH simulation of `(11,7)`, proved again from that of `(13,7)` and the theorem above; the statement is the original one | `URTM.CTSH.U11_7L.urtm11_7_simulates_ctsh_lockstep`, `same_statement` in [CTSH11_7Lockstep.lean](../lean/URTM/CTSH11_7Lockstep.lean) |

### Lower bounds inside two families of constructions

Both results fix a table and bound the number of symbols of every table
obtained from it in one specific way. They say nothing about other
constructions.

| Statement | Lean identifier / module |
|---|---|
| A certificate-checked lower bound on the number of symbols of any deterministic and reversible table that contains the image of a table `B` under a map of symbols | `URTM.Univ.SymMergeMin.lowerBound`, `lowerBound_mapQ`, `lowerBound_range` in [SymMergeMin.lean](../lean-univ/LeanUniv/SymMergeMin.lean) |
| For each of the 17 symbol-merging points `(4,38)`, `(4,40)`, `(4,41)`, `(4,42)`, `(4,43)`, `(5,36)`, `(5,37)`, `(5,38)`, `(5,39)`, `(6,28)`, `(6,29)`, `(6,30)`, `(7,26)`, `(7,28)`, `(8,21)`, `(8,22)`, `(9,21)`: the number of symbols is the least among the symbol merges of its fixed block table that keep determinism and reversibility. The block conversion and the states are fixed | `URTM.Univ.FinalSymMergeMin.min_<k>_<m>` in [FinalSymMergeMin.lean](../lean-univ/LeanUniv/FinalSymMergeMin.lean); certificates in `SymMergeMin<k>_<m>.lean` |
| The same kind of bound with a map of states added, and its form for merged states | `URTM.Univ.LockstepMin.lowerBound`, `merge_bound` in [LockstepMin.lean](../lean-univ/LeanUniv/LockstepMin.lean) |
| Lockstep children: a table `T` is a lockstep child of `P` on an input for `N` steps if, with a map of states and a map of symbols, `T` follows the run of `P` step by step in state and head position. The rows of the history table of the run lie in every deterministic lockstep child | `URTM.Univ.LockstepBridge.Lockstep`, `image_of_lockstep`, `Lockstep.comp` in [LockstepBridge.lean](../lean-univ/LeanUniv/LockstepBridge.lean) |
| Every deterministic and reversible lockstep child of `(10,7)` (without its two halting quintuples; two fixed inputs, 459 steps) has at least 7 symbols, and at least 8 symbols if it has at most 9 states or merges two source states. Both bounds are attained, by `(10,7)` itself and by `(9,8)` | `URTM.Univ.FinalLockstepMin.lockstep_10_7_syms`, `lockstep_10_7_states_syms`, `lockstep_10_7_no_9_7`, `lockstep_10_7_merge`, `lockstep_10_7_self`, `lockstep_10_7_child_9_8`, `lockstep_10_7_grandchild` in [FinalLockstepMin.lean](../lean-univ/LeanUniv/FinalLockstepMin.lean) |
| Every deterministic and reversible lockstep child of `(9,8)` (same inputs and steps) has at least 8 symbols | `lockstep_9_8_syms`, `lockstep_9_8_self` in the same file |

The lockstep bounds quantify over the child table and the two maps. The parent
table, the two inputs, and the number of steps are fixed. They do not show
that `(10,7)` is minimal or that no URTM with 9 states and 7 symbols exists:
simulations in which the state of the child is not a function of the state of
the parent, block conversions, and other parents are outside the family.

### A small library on realizable points

| Statement | Lean identifier / module |
|---|---|
| `Realized m n`: a deterministic and reversible table with `m` states and `n` symbols satisfies `IsUTMStrict`. It is closed upwards in both coordinates | `URTM.Lib.Realized`, `Realized.succ_states`, `Realized.succ_syms`, `Realized.mono`, `not_realized_anti` in [Lib/Size.lean](../lean-univ/LeanUniv/Lib/Size.lean) |
| Conservative extensions of a table keep halting and `IsUTMStrict` | `URTM.Lib.ConservativeExt.haltsAt_iff`, `simulatesStrict_of_conservativeExt`, `IsUTMStrict.of_conservativeExt` in [Lib/Extension.lean](../lean-univ/LeanUniv/Lib/Extension.lean) |
| Strict simulation is reflexive and transitive, and carries `IsUTMStrict` | [Lib/Simulation.lean](../lean-univ/LeanUniv/Lib/Simulation.lean); basic facts on steps and IDs in [Lib/Semantics.lean](../lean-univ/LeanUniv/Lib/Semantics.lean) |
| The tape of this formalization and Mathlib's `Turing.Tape` with `StateTransition.eval` | `URTM.Lib.MathlibTape.respects`, `halts_toID_iff`, `haltsAt_corr` in [Lib/MathlibTape.lean](../lean-univ/LeanUniv/Lib/MathlibTape.lean) |
| The 13 current record points are realized, no one of them dominates another, and every point above one of them is realized | `URTM.Lib.Records.realized_frontier`, `frontier_antichain`, `realized_of_above` in [LibRecords.lean](../lean-univ/LeanUniv/LibRecords.lean) |
| No point with `m ≤ 2`, or `n ≤ 1`, or `m ≤ 3 ∧ n ≤ 2` is realized | `URTM.Lib.not_realized_region` in [LibBounds.lean](../legacy/small-urtm/lean-meta/URTMMeta/LibBounds.lean) (the other proof environment, with a copy of the definition of `Realized`) |

### Definitions

| Statement | Lean identifier / module |
|---|---|
| For deterministic tables, the formulation on string IDs implies `IsUTMStrict`; with the converse listed under "Definitions" above, the two are equivalent | `URTM.Univ.StringID.isUTMStrict_iff_moritaStrict` in [StringIDConv.lean](../lean-univ/LeanUniv/StringIDConv.lean) |
| A decoder for which the output clause of a weaker form of the definition holds for every halting ID and every target, while the clause of `IsUTMStrict` fails. This is the reason the definition quantifies over all codes of the halting ID | `URTM.Spec.StrictToy.weak_out_vacuous`, `strict_out_fails` in [StrictToy.lean](../lean-univ/LeanUniv/StrictToy.lean) |
| Two tables that satisfy `IsUTMStrict`, compared directly in the nonexistence environment | `URTM.Meta.Sat.isUTMStrict_agree` in [StrictAgree.lean](../legacy/small-urtm/lean-meta/URTMMeta/StrictAgree.lean) |

### Nonexistence: further conditions

| Statement | Lean identifier / module |
|---|---|
| For a deterministic table, removing the quintuples whose target is not a source state does not change halting | `URTM.Spec.halts_iff_staySrc` in [Lower42.lean](../legacy/small-urtm/lean-meta/URTMMeta/Lower42.lean) |
| A table whose halting is computably decidable on its own IDs does not satisfy `IsUTMStrict` | `URTM.Spec.not_isUTMStrict_of_halting_decidable_on` in Lower42.lean |
| Three conditions on a table `U` with its exits removed (`staySrc U`), each of which excludes `IsUTMStrict U`: at most one symbol; at most one left-moving (or right-moving) quintuple, with the condition on zero-shift quintuples of the theorem of the paper; at most three source states, for tables over the blank and one other symbol | `URTM.Spec.no_UTMStrict_staySrc_one_symbol`, `no_URTMStrict_staySrc_oneL`, `no_URTMStrict_staySrc_oneR` in Lower42.lean; `URTM.Meta.no_URTMStrict_staySrc_three` in [Lower42Three.lean](../legacy/small-urtm/lean-meta/URTMMeta/Lower42Three.lean) |
| A table that has a quintuple for every source state and every symbol, and whose targets are all source states, never halts from an ID in a source state, and does not satisfy `IsUTMStrict` | `URTM.Spec.not_halts_of_total`, `no_URTMStrict_total` in Lower42.lean |
| A deterministic and reversible table over the blank and one other symbol, whose table without exits has at most four source states and a source state not reachable from another, does not satisfy `IsUTMStrict`. A deterministic table whose table without exits has a strongly connected graph of states in which every simple cycle has displacement zero does not satisfy `IsUTMStrict` (any numbers of states and symbols) | `URTM.Meta.MapCF.no_URTMStrict_notSC`, `no_URTMStrict_zeroCycles` in [MapCF.lean](../legacy/small-urtm/lean-meta/URTMMeta/MapCF.lean); parts in [FourA.lean](../legacy/small-urtm/lean-meta/URTMMeta/FourA.lean), [FourC.lean](../legacy/small-urtm/lean-meta/URTMMeta/FourC.lean), [FourCStrict.lean](../legacy/small-urtm/lean-meta/URTMMeta/FourCStrict.lean), [PotentialBridge.lean](../legacy/small-urtm/lean-meta/URTMMeta/PotentialBridge.lean) |
| There is a deterministic and reversible Turing machine that no two-state RTM simulates; its halting problem is undecidable | `URTM.Spec.no_two_state_simulates_some_RTM`, `revU_halting_undecidable` in [B1Spec.lean](../legacy/small-urtm/lean-meta/URTMMeta/B1Spec.lean); the reversible machine is built in [RevHist.lean](../legacy/small-urtm/lean-meta/URTMMeta/RevHist.lean) and [B1.lean](../legacy/small-urtm/lean-meta/URTMMeta/B1.lean) |
| With halting as the end of a computation, no two-state RTM is weakly universal on periodic backgrounds; the periodic words may depend on the input | `URTM.Meta.no_two_state_weakly_universal_halting`, `no_two_state_weakly_universal_halting_single`, `no_two_state_semiweakly_universal_halting` in [Periodic.lean](../legacy/small-urtm/lean-meta/URTMMeta/Periodic.lean); the hypotheses can be met for decidable machines (`weakly_universal_halting_satisfiable`) |

The conditions of the third row allow any number of exits to halting
pseudo-states. These theorems were proved as parts of a case analysis of
four-state, two-symbol tables. That analysis was not completed; the case is
settled by a different proof (see "Four states and two symbols" below).
[four-state-two-symbol-map.md](four-state-two-symbol-map.md) counts the
classes of tables to which each theorem applies and records what is known by
computation about the others; the counts are computations, not Lean theorems.

### CTSH simulation by six earlier tables

These tables are dominated by the current record points. Each theorem states
that the table is deterministic and reversible, has the stated numbers of
states and symbols, and simulates an arbitrary CTSH in the three-clause form of
the `(4,48)` theorem above (halting forward, halting backward, and equivalence
of nonhalting). They are CTSH simulation theorems; this snapshot has no
`IsUTMStrict` theorem for these six tables.

| Point | Lean identifier | Construction |
|---|---|---|
| `(6,48)` | `URTM.CTSH.U6_48.urtm6_48_simulates_ctsh` in [CTSH6_48Main.lean](../lean/URTM/CTSH6_48Main.lean) | The dense form of the conversion with three states per block, applied to `(10,8)` |
| `(6,39)` | `URTM.CTSH.U6_39.urtm6_39_simulates_ctsh` in [CTSH6_39Main.lean](../lean/URTM/CTSH6_39Main.lean) | The reverse-counting block conversion of `(10,8)` |
| `(8,30)` | `URTM.CTSH.U8_30.urtm8_30_simulates_ctsh` in [CTSH8_30Main.lean](../lean/URTM/CTSH8_30Main.lean) | The reverse-counting block conversion of `(17,5)` |
| `(11,22)` | `URTM.CTSH.U11_22.urtm11_22_simulates_ctsh` in [CTSH11_22Main.lean](../lean/URTM/CTSH11_22Main.lean) | The reverse-counting block conversion of `(15,6)` |
| `(12,21)` | `URTM.CTSH.U12_21.urtm12_21_simulates_ctsh` in [CTSH12_21Main.lean](../lean/URTM/CTSH12_21Main.lean) | The reverse-counting block conversion of `(32,3)` |
| `(94,2)` | `URTM.CTSH.U94_2.urtm94_2_simulates_ctsh` in [CTSH94_2Main.lean](../lean/URTM/CTSH94_2Main.lean) | The two-symbol conversion of `(24,4)` followed by a merge of states |

### Reading the result back from the halting configuration

The CTSH simulation theorems relate a halting computation of the CTSH to a
halting configuration of the machine. The following theorems add that the
final string of the CTSH is a function of the halting configuration alone: a
readout function, which looks only at the tape of the halting configuration
(not at the CTSH, the input, or the number of steps), returns that string.

| Statement | Lean identifier / module |
|---|---|
| General lemmas: reading a tape to the right while a decoder returns letters, Morita's halting conventions, and the derivation of readout theorems from the first two clauses of a simulation theorem | `URTM.CTSH.Readout.readout_of_sim`, `simulates_readout` in [CTSHReadout.lean](../lean/URTM/CTSHReadout.lean) |
| Readout for Morita's `(10,8)`, `(13,7)`, `(15,6)`, `(17,5)`, `(24,4)`, `(32,3)` and for `(4,88)`, `(7,65)`, `(8,50)` | `URTM.CTSH.Readout.urtm10_8_readout`, `urtm13_7_readout`, `urtm15_6_readout`, `urtm17_5_readout`, `urtm24_4_readout`, `urtm32_3_readout`, `urtm4_88_readout`, `urtm7_65_readout`, `urtm8_50_readout` in [CTSHReadoutMain.lean](../lean/URTM/CTSHReadoutMain.lean) |
| Readout for `(4,48)`, `(4,79)`, `(6,45)`, `(9,37)`, `(3,600)`, `(3,36654)`, and `(138,2)` | `urtm4_48_readout` in [CTSHReadout4_48.lean](../lean/URTM/CTSHReadout4_48.lean), `urtm4_79_readout` in [CTSHReadout4_79.lean](../lean/URTM/CTSHReadout4_79.lean), `urtm6_45_readout`, `urtm9_37_readout` in [CTSHReadoutPure.lean](../lean/URTM/CTSHReadoutPure.lean), `urtm3_600_readout` in [CTSHReadout3_600.lean](../lean/URTM/CTSHReadout3_600.lean), `urtm3_36654_readout` in [CTSHReadout3_36654.lean](../lean/URTM/CTSHReadout3_36654.lean), `urtm138_2_readout` in [CTSHReadoutConv.lean](../lean/URTM/CTSHReadoutConv.lean) |
| The test example of Morita's description of `(10,8)` that is marked "It does not halt." does not halt, as a CTSH, as a run of `(10,8)`, and as a run of `(4,88)` | `URTM.CTSH.NonHalt10_8.not_halts`, `urtm10_8_not_halts`, `urtm4_88_not_halts` in [NonHalt10_8.lean](../lean/URTM/NonHalt10_8.lean) |

The nonhalting theorem is about one CTSH `C` and one word `w`, written as
literals in the Lean file. That they are the example of Morita's description
file is stated in a comment and was checked by comparing the literals; it is
not a Lean theorem. These readout theorems complement, and are not needed for,
the `IsUTMStrict` theorems of the record points.

### Lower bounds inside the families of the state-reducing conversions

Each bound quantifies over the stated family only. The number of symbols is
the length of a list that contains every symbol read or written by a rule of
the converted table, or the length of the symbol universe of the conversion,
as stated.

| Statement | Lean identifier |
|---|---|
| For the reverse-counting four-state conversion of `(10,8)`, with any numbering `off` and any maximum `M` satisfying `EGood` and any enumeration of the states, every list covering the symbols of the rules has at least 48 elements; the table of `(4,48)` is a member of the family and attains 48. The sentinels and the directions of counting are fixed | `URTM.Opt4_48.optimal_all`, `attained`, `optimal` in [Opt4_48.lean](../lean/URTM/Opt4_48.lean); general lemma `URTM.EpsOpt.alphabet_ge` in [EpsOpt.lean](../lean/URTM/EpsOpt.lean) |
| For the sparse four-state conversion of `(13,7)`, every duplicate-free enumeration of all states gives a symbol universe of at least 79 elements, and the chosen enumeration gives 79. The numbering is of the form that assigns `1..m₊` to the states of one direction and `m₊+1..m` to the others | `URTM.Opt4_79.optimal`, `optimal_all` in [Opt4_79.lean](../lean/URTM/Opt4_79.lean); `URTM.SparseOpt.cost_ge`, `sparseUniverse_length` in [SparseOpt.lean](../lean/URTM/SparseOpt.lean) |
| For the sparse conversion with three states per block, with any layout satisfying `Good` that has two blocks for `(10,8)` or three blocks for `(15,6)`, every list covering the symbols has at least 45 or 37 elements, respectively | `URTM.OptPure.U6_45.optimal_all`, `URTM.OptPure.U9_37.optimal_all` in [OptPure.lean](../lean/URTM/OptPure.lean); general lemmas in [PureOpt.lean](../lean/URTM/PureOpt.lean) |
| In the five-state form of the conversion, no table that merges the roles `H` and `D` and contains the forced rules is deterministic. The general statement and its instances for the six machines `(10,8)`, `(13,7)`, `(15,6)`, `(17,5)`, `(24,4)`, and `(32,3)` | `URTM.KState5.hd_merge_not_det` in [KState5.lean](../lean/URTM/KState5.lean); `URTM.Five.hd_impossible10_8`, `hd_impossible13_7`, `hd_impossible15_6`, `hd_impossible17_5`, `hd_impossible24_4`, `hd_impossible32_3` in [Five.lean](../lean/URTM/Five.lean) |

These theorems do not bound other designs of the conversions, and they do not
compare tables obtained from different source machines.

### Small universal Turing machines of the literature (not reversible)

The package also contains Lean proofs that seven small universal Turing
machines of the literature simulate the systems that their papers state. These
machines are not reversible; they are included because the proofs use the same
machine model and tape lemmas. Each theorem has the same three clauses: if the
simulated system halts, the machine halts and the halting word is read from
its tape by an explicit `readout`; if the machine halts, the system halts with
that word; the system does not halt if and only if the machine does not halt.
The rule tables are part of the Lean files.

| Machine | Simulated systems and hypotheses | Lean identifier |
|---|---|---|
| Neary and Woods `U_{9,3}` (9 states, 3 symbols) | Every bi-tag system with `Valid` (`q ≥ 1`, `h ≥ 2`), on words with one `E` symbol and at least two `A` symbols (`WF`) | `UTM.NW93.u93_universal` in [NW93Paper.lean](../lean/UTM/NW93Paper.lean) |
| Neary and Woods `U_{5,5}` | Every bi-tag system with `Valid`, on words with one `E` symbol and at least one `A` symbol (`WF1`) | `UTM.NW55.u55_universal` in [NW55Paper.lean](../lean/UTM/NW55Paper.lean) |
| Neary and Woods `U_{6,4}` | As for `U_{5,5}` | `UTM.NW64.u64_universal` in [NW64Paper.lean](../lean/UTM/NW64Paper.lean) |
| Neary and Woods `U_{15,2}` | As for `U_{5,5}` | `UTM.NW152.u152_universal` in [NW152Paper.lean](../lean/UTM/NW152Paper.lean) |
| Kudlek and Rogozhin `UTM(3,9)` | Every 2-tag system with `Valid`, on words for which every reachable word has length at least 2 (`hlen`); the terminal mark of the initial tape is either of the two symbols used in the paper's example | `UTM.KR39.Tag.kr39_universal` in [KR39.lean](../lean/UTM/KR39.lean) |
| Rogozhin `UTM(4,6)` | 2-tag systems with `Valid` whose right-hand sides all begin with `a_n a_n` (`Form`; the paper's class `T₂` is the corollary), on words of length at least 2; the readout gives the halting word without its first two letters, followed by the halting symbol | `UTM.R46.Tag.r46_universal`, `r46_universal_T2` in [R46.lean](../lean/UTM/R46.lean) |
| Rogozhin `UTM(2,18)` | Every 2-tag system with `Valid`, under `hlen` | `UTM.R218.Tag.r218_universal` in [R218.lean](../lean/UTM/R218.lean) |

The sources are T. Neary and D. Woods, Four small universal Turing machines,
*Fundamenta Informaticae* 91 (2009) 123–144; M. Kudlek and Yu. Rogozhin, A
universal Turing machine with 3 states and 9 symbols, DLT 2001, LNCS 2295
(2002) 311–318; and Yu. Rogozhin, Small universal Turing machines,
*Theoretical Computer Science* 168 (1996) 215–240.

Outside Lean: the universality of bi-tag systems and of 2-tag systems, the
reduction of general 2-tag systems to the class `T₂` (Lemma 8.1 of Rogozhin's
paper), and all statements about running time. The hypotheses above are
stated because the machines do not simulate the excluded cases as encoded;
`h ≥ 2`, `hlen`, and the two-`A`-symbol condition of `U_{9,3}` are of this
kind. The comparison of the Lean tables with the tables of the papers was made
in the development repository and is not reproduced by this package.

### Two-state reversible machines: sweep depth and running time

These theorems concern quintuple tables whose states are `0` and `1`, without
zero-shift quintuples, with symbols below `m` (`QClosed tbl m`), started on
the blank tape in state `0`. The rows giving upper bounds on the sweep depth are more general:
the two states may have any names, the run may start in either state, and only
the tape from cell `k` on has to be blank. A run that halts after `T` moves is counted as
`T + 1` steps, so the step at which no quintuple applies is counted. The
upper bounds assume reversibility and do not assume determinism. They are not
statements about universality.

| Statement | Lean identifier |
|---|---|
| For every `m ≥ 1`, every halting run takes at most `max (m(m+1)) (2(m−1)(m−2)+1)` steps, and a deterministic reversible table with these properties attains this number | `URTM.TwoState.bbrev2_exact_upper`, `bbrev2_exact` in [BBRev2Exact.lean](../legacy/small-urtm/lean/URTM/BBRev2Exact.lean); the bound is `bbrev2SharpBound` in [BBRev2Budgets.lean](../legacy/small-urtm/lean/URTM/BBRev2Budgets.lean) |
| Earlier, weaker upper bounds: at most `2(m+1)²` steps for `m ≥ 1`, and at most `2m²+1` steps for `m ≥ 4` | `URTM.TwoState.bbrev2_upper`, `bbrev2_upper_improved` in [BBRev2Upper.lean](../legacy/small-urtm/lean/URTM/BBRev2Upper.lean) |
| Two families of deterministic reversible tables: one halts after `m(m+1)` steps for `m ≥ 2`, the other after `2m²−6m+5` steps for `m ≥ 4` | `URTM.TwoState.bbrev2_lower_fam1`, `bbrev2_lower_max` in [BBRevFam1.lean](../legacy/small-urtm/lean/URTM/BBRevFam1.lean); `bbrev2_lower` in [BBRevFam.lean](../legacy/small-urtm/lean/URTM/BBRevFam.lean) |
| Sweep depth: if the tape is blank from cell `k` on, the head starts left of `k`, has returned left of `k` at time `T`, and has reached cell `k + d` before, then `2 ^ (d / (4·nsym)) ≤` the number of entries into cell `k` up to time `T`. The depth of a sweep is therefore logarithmic in the number of entries | `URTM.TwoState.AliveRun.sweep_depth` in [TSDSweep.lean](../legacy/small-urtm/lean/URTM/TSDSweep.lean); for reversible two-state quintuple tables, `qsweep_depth_rev2` in [TSDSweepTable.lean](../legacy/small-urtm/lean/URTM/TSDSweepTable.lean) |
| Sweep depth, sharp form (added 2026-12-30): if the tape is blank from cell `k` on and the head is left of `k` at the start and at time `T`, then `e(k+1) + ⌈e(k)/m⌉ ≤ e(k)`, where `e(x)` is the number of entries into cell `x` up to time `T`. If, in addition, cell `k + d` has been reached, then `m^d ≤ (m−1)^d · e(k)`; hence `d = 0` for `m = 1`, `2^d ≤ e(k)` for `m = 2`, and `d ≤ m · ln e(k)` for every `m` | `URTM.TwoState.qsweep_step_sharp_rev2`, `qsweep_depth_sharp_rev2`, `depth_one`, `depth_two` in [TSDSweepSharp.lean](../legacy/small-urtm/lean/URTM/TSDSweepSharp.lean); the form with the natural logarithm, `qsweep_depth_log_rev2` in [SweepSharp.lean](../legacy/small-urtm/lean-meta/URTMMeta/SweepSharp.lean) |
| The sharp bound is attained for `m = 2` (added 2026-12-30): the binary counter with the quintuples `[A,0,0,+,B]`, `[A,1,0,-,A]`, `[B,0,1,-,A]`, `[B,1,1,+,B]`, started in state `A` on cell `-1` of the blank tape, returns from its `r`-th entry into cell `0` for every `r ≥ 1`, and the rightmost cell visited by then is `⌊log₂ r⌋`. Hence for every `d` there is a time at which the head is left of cell `0`, cell `d` has been visited, and the number of entries into cell `0` is `2^d` | `URTM.TwoState.ctr_counter`, `ctr_attains`, and `ctr_table` (reversibility, determinism, and the symbols of the table) in [TSDSweepCounter.lean](../legacy/small-urtm/lean/URTM/TSDSweepCounter.lean); the table `ctrTbl` and the initial configuration `ctrC` are defined in [TSDSweepSharp.lean](../legacy/small-urtm/lean/URTM/TSDSweepSharp.lean) |
| Exact sweep depth for every `m ≥ 2` (added 2026-12-30). Let `D₀ = 1` and `D_{d+1} = ⌈m D_d/(m−1)⌉`. If cells from `k` on are initially blank and the head is left of `k` both initially and at time `T`, a visit to `k + d` by time `T` requires `e(k) ≥ D_d`. The deterministic reversible table `ctrM m` starts in state `0` on cell `−1` of the blank tape. For every `r ≥ 1` it returns from its `r`-th entry into cell `0`. At that return, `e(x+1) + ⌈e(x)/m⌉ = e(x)` for all `x ≥ 0`, and the rightmost cell visited so far is the largest `d` with `D_d ≤ r`. | [TSDSweepCounterM.lean](../legacy/small-urtm/lean/URTM/TSDSweepCounterM.lean) defines `URTM.TwoState.Dseq` and proves `qsweep_depth_exact_rev2` (upper bound), `ctrM_counter` (return, equality and depth), `ctrM_attains` (attainment at each depth), `ctrM_table` (table properties) and `Dseq_growth` (growth bound). |

The exact value of the first row is for this class only: two states, moves
left and right only, the blank initial tape, and halting by an undefined
transition counted as one step. Zero-shift quintuples, other halting
conventions, other initial tapes, and tables with a choice among applicable
quintuples other than the first one in the list are outside the statement.

## Four states and two symbols (added 2026-12-27)

| Claim | Lean identifier |
|---|---|
| A deterministic and reversible table with at most four source states and two symbols does not satisfy `IsUTMStrict` | `URTM.Cover.Top.no_URTM42_all` in `URTMMeta/Cx/Top.lean` (in the release archive) |
| The same, from a cover of all normal forms and the decidability of halting for a list of exceptions | `URTM.Cover.no_URTM42_of_cov0` in [Enum42.lean](../legacy/small-urtm/lean-meta/URTMMeta/Enum42.lean) |
| A table with a valid certificate does not satisfy `IsUTMStrict` | `URTM.Ghost.no_URTMStrict_gcert` in [Ghost.lean](../legacy/small-urtm/lean-meta/URTMMeta/Ghost.lean), `URTM.Annot.no_URTMStrict_ncert` in [Annot.lean](../legacy/small-urtm/lean-meta/URTMMeta/Annot.lean) |

These modules are not built by `tools/verify.py`. See
[four-state-two-symbol-proof.md](four-state-two-symbol-proof.md).

## Statements without a Lean theorem in this repository

- The improved three-state conversion applied to the other five original
  machines gives between 802 and 1,209 symbols. These counts were computed
  outside Lean.
- The entries of the table of the conversions applied to each URTM (Table 5
  of the paper) other than those listed above with Lean identifiers are not
  mapped to Lean theorems here.
- The search table with 137 states before state merging. Lean checks the
  merged `(85,2)` table, not the table before merging.
- Merging the fixed `(9,27)` table (to 26 symbols). The other five tables of
  the block-decomposition table are covered by FinalMerge.lean.
- The remark that three states cannot be reached by block decomposition and
  merging of roles is an argument in the paper.
- The table of independently counted states and symbols is, as the paper
  states, a count outside the proof assistant.
