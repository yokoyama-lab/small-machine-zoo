# Source provenance

This repository is a fresh source snapshot for the accompanying paper. It does
not carry the development repository's Git history or private research logs.

- Formalization and generator source revision:
  `e6bc07d0a8768c28ee0868473c11f68df549749b`. The earlier snapshots used
  `f82eb315c9060980af5b9e99471db85f9792c575` (2026-10-30, first update),
  `f28072d0427b2bf6e0d571a6fc2d1733e0b00d4a` (2026-10-29),
  `64900a1bfb13af4ba1d94cc1db1bb5f98b233cc2` (2026-10-27), and
  `bfff87da70d64f9c8dbedab8663d988f4aae5c8a` (2026-10-10).
- Manuscript source revision: `e04dfa0` of the manuscript repository.
  `paper/note.tex` is `arxiv_v4_en.tex` at that revision with its source
  comments removed (the file was named `arxiv_ai_lean_v4_en.tex` before). It uses
  the preprint style `paper/arxiv.sty` (kourgeorge/arxiv-style, MIT license,
  unchanged below its license notice).
- The full version combines that paper with `paper/details.tex`, an appendix
  assembled from the existing construction and proof notes. It is not an
  independently inspected proof of the formalization.
- Lean: `leanprover/lean4:v4.31.0`; Mathlib:
  `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.

[`source-manifest.json`](source-manifest.json) records SHA-256 hashes of the
unchanged files retained from the source revision, the chosen proof roots, and
the existing files adapted for the smaller package. The retained Lean modules
are the import dependencies of those roots. Construction recipes and Python
helpers are retained to regenerate the required machine tables and traces.
New entry-point modules, axiom-audit drivers, build scripts, and documentation
complete the package. The mathematical proof bodies were not rewritten during
extraction.

The source data are obtained from
[Morita's slides and their attachments](https://hiroshima.repo.nii.ac.jp/record/2000034/files/Morita_URTM.pdf).
The expected PDF SHA-256 is
`e36b9edd31d80d52d6f4cdc7433510e4c1ff3d9cf0359386ae3d3bd63f4b9524`.
The fetching script checks this hash before extracting the machine descriptions.
Those third-party data and their generated Lean tables are not committed.

The 2026-10-27 update re-extracted the import closure of the roots from the
new source revision by the same rules. It added the roots
`LeanUniv.FinalFewSym`, `LeanUniv.FinalMerge`, `URTM.CTSH4_48Main`, and
`URTM.Gen.W3_36654Same`, with their dependencies and the construction records of the five
two-symbol tables in `results/fewsym/records/`, which the generator script reads. One
retained file changed between the two source revisions
(`URTMMeta/Corners.lean`). The source revision changed the build configuration
of `legacy/small-urtm/lean-meta`; this package keeps its earlier path
dependency on `../lean`, so `lake-manifest.json` there is listed among the
adapted files.

The 2026-10-29 update re-extracted from revision `f28072d0` by the same
rules. It added the roots `LeanUniv.Final4_48` (universality of the
reverse-counting machine with four states and 48 symbols, through the same
table written as a block conversion; the construction record
`results/kstate_blocks/records/urtm4-48.json` and one line of the generator
script were added) and `URTMMeta.ThreeStrictSpec` (the three-state two-symbol
theorem for tables that may list a quintuple more than once). One retained
file changed between the two source revisions only in a documentation comment
(`LeanUniv/FinalValues.lean`, which now names a module of the development
repository that is not part of this package). All other retained files are
unchanged.

The 2026-10-30 update re-extracted from revision `f82eb315` by the same
rules. It added the roots `LeanUniv.Final4_88` (universality of the
disjoint-ranges machine with four states and 88 symbols) and
`LeanUniv.Final3_659` (universality of the three-state machine with 659
symbols, the improved conversion of `(32,3)` without reflection). The new
record points `(4,41)` and `(5,38)` replace `(4,42)` and `(5,39)` as points of
the paper and among the 13 witnesses of `LeanUniv/FinalAgree.lean`; the
existing symbol-merging roots import them. Their merges allow two quintuples
to become the same quintuple, and the new module
`LeanUniv/SymMergeDedup.lean` carries universality across the removal of
repeated quintuples. The construction records and merge files of the two new
points were added to `results/symmerge-2026-10-05/`. Between the two source
revisions, `tools/gen_symmerge_lean.py` changed (the relaxed conflict
condition), the four `FinalSymMerge*` modules gained the new points,
`FinalAgree.lean` changed its witnesses, and the eight existing
`SymMerge<k>_<m>.lean` modules and `Final4_48.lean` changed only in a
documentation comment. Some comments of the new and changed files name a
directory of the development repository that is not part of this package
(`results/symmerge-relaxed-2026-10-29`). All other retained files are
unchanged. The plain-text tables of `(4,41)` and `(5,38)` in `tables/`
replace those of `(4,42)` and `(5,39)`.

The second 2026-10-30 update re-extracted from revision `e6bc07d0` by the
same rules. It added the root `LeanUniv.Final3_18476` (universality of the
three-state machine with 18,476 symbols, the intermediate machine of Morita's
three-state conversion of `(32,3)` with the up and down marks shared and all
counters kept). Its table is not written out; the new module
`LeanUniv/NumCount.lean` carries the counts through an injective numbering.
The new record point `(5,37)` replaces `(5,38)` as a point of the paper and
among the 13 witnesses of `LeanUniv/FinalAgree.lean`; the four
`FinalSymMerge*` modules gained it, and the theorems for `(5,38)` remain. Its
construction record and merge file were added to
`results/symmerge-2026-10-05/`, and its simulation module
`URTM/CTSH5_37Main.lean` is new. The new root also brings four modules of
`lean/` that were already in the previous source revision but outside the
previous closure (`URTM/CTSH3_18476Main.lean`, `URTM/CTSH3_36654Rev.lean`,
`URTM/Conv3PSim.lean`, `URTM/ConvRev.lean`), and the existence target now
also imports the generated module `URTM.Gen.V3_36654`. Between the two
source revisions, `tools/gen_symmerge_lean.py` changed only in its
documentation, which names a
directory and a branch of the development repository that are not part of
this package; the merge file of `(5,37)` names the same directory. All other
retained files are unchanged. The plain-text table of `(5,37)` in `tables/`
replaces that of `(5,38)`.

The 2026-11-16 update re-extracted from revision `5b079267` by the same
rules. It added the roots `LeanUniv.Final10_7` and `LeanUniv.Final9_8`
(universality of `(10,7)` and `(9,8)`), and the four `FinalSymMerge*`
modules gained the symbol-merging points `(4,38)`, `(5,36)`, `(6,28)`, and
`(7,26)` (and `(4,40)` and `(6,29)`, which they dominate). These are the six
record points obtained after the paper. The new modules are the simulation
proofs `URTM/CTSH11_7.lean`, `URTM/CTSH10_7.lean`, and `URTM/CTSH9_8.lean`
(each table is defined as the image of its parent under a map in the same
file), their block versions, the `CTSH<k>_<m>Main.lean` modules of the new
block tables, and in `lean-univ/` the modules `Base*`, `U*`, `SymMerge*`,
`SymMergeBook*`, `MoritaGen2`, and `Final*` for these machines. The
existing roots now also import `(9,14)` (`LeanUniv/Final9_14.lean` and its
dependencies), and `LeanUniv/FinalAgree.lean` has 14 witnesses, the paper's 13
points and `(9,14)`. The description files of `(11,7)`, `(10,7)`, and `(9,8)`
are not distributed: `tools/fetch_data.sh` (adapted) rebuilds them from
Morita's `(13,7)` and the maps in the Lean modules with the new
`tools/gen_child_desc.py`, and stops if their MD5 differs from the recorded
one. The construction records and merge files of the six symbol-merging
tables were added to `results/symmerge-2026-10-05/`, and the three
description specifications to `results/chain-2026-11-01/`,
`results/joint-2026-11-02/`, and `results/joint-2026-11-04/`. Between the two
source revisions, the generators `tools/gen_blocks_lean.py` and
`tools/gen_symmerge_lean.py` gained these bases (with the new helper
`tools/gen_tagchain_lean.py`), `tools/fewsym.py` and `tools/simulate.py`
changed, `LeanUniv/BlockHalt.lean` and `LeanUniv/SymMergeBook.lean` gained the
block lemmas for the bases `(11,7)`, `(10,7)`, and `(9,8)`,
`LeanUniv/Book.lean`, `LeanUniv/FinalBook.lean`, `LeanUniv/FinalBlank.lean`,
and `LeanUniv/FinalMoritaCount.lean` gained `(9,14)`, and the generated modules that were already present were
unchanged. Some comments of the new and changed files are in Japanese or name
directories and tools of the development repository that are not part of this
package. All other retained files are unchanged.

The 2026-12-17 update re-extracted from revision `18a8f26b` by the same
rules. All 468 files retained by the previous snapshot are unchanged in that
revision. It added the existence roots `LeanUniv.Final9_10`,
`LeanUniv.Final9_9`, `LeanUniv.Final11_7`, `URTM.CTSH11_7Lockstep`,
`LeanUniv.FinalSymMergeMin`, `LeanUniv.FinalLockstepMin`, `LeanUniv.Lib`,
`LeanUniv.LibRecords`, `LeanUniv.StringIDConv`, and `LeanUniv.StrictToy`, and
the nonexistence roots `URTMMeta.Lower42`, `URTMMeta.Lower42Three`,
`URTMMeta.LibBounds`, `URTMMeta.StrictAgree`, `URTMMeta.B1Spec`, and
`URTMMeta.Periodic`, with the 57 modules of their import closure that were not
yet present. No existing generator, construction record, or generated module
was changed. The certificate modules `SymMergeMin<k>_<m>.lean` were written by
`tools/gen_symmerge_min_lean.py`, added with its summary
`results/symmerge-min-2026-11-09/summary.json`. The certificate modules
`LockstepMin10_7.lean` and `LockstepMin9_8.lean` were written by a generator
of the development repository that is not part of this package; Lean checks
the certificates, so the generators are not needed to verify them. Some
comments of the new files are in Japanese or name documents, directories, and
tools of the development repository that are not part of this package.

A second part of the 2026-12-17 update, from the same revision, added the
existence roots `URTM.Opt4_48`, `URTM.Opt4_79`, `URTM.OptPure`, `URTM.PureOpt`,
`URTM.SparseOpt`, `URTM.EpsOpt`, `URTM.CTSH6_48Main`, `URTM.CTSH6_39Main`,
`URTM.CTSH8_30Main`, `URTM.CTSH94_2Main`, `URTM.CTSH11_22Main`,
`URTM.CTSH12_21Main`, `URTM.KState5`, and `URTM.Five` (14 modules, all new),
and the 25 modules of `lean/UTM`, which prove the simulation theorems of seven
small universal Turing machines of the literature. The `UTM` modules form a
fourth verification target: the library `UTM` of `lean/`, with the new entry
module `lean/UTM.lean`, the roots `classic_utm_roots` of the manifest, and the
audit driver `lean/tests/AxSweepUTM.lean`. Their rule tables are part of the
Lean files. In the development repository the tables were compared with the
tables of the source papers by extraction scripts or by two independent
transcriptions; those scripts and the papers are not part of this package.

A third part of the 2026-12-17 update added the programs of the census of
four-state, two-symbol tables (`tools/lb42/`, their tests in `tests/`, and the
closure checker `legacy/small-urtm/tools/small_nf_survey.py`) and the summary
of the run of 2026-11-12 on the one-sided classes
(`results/lb42-one-sided-2026-11-12/summary.json`), unchanged from the same
revision. The note
`docs/four-state-two-symbol-map.md` was written for this package from the
records of the development repository. The per-class certificates of that
run, and the certificates of the computations on the remaining classes by a
collaborator, are not part of this package.

A fourth part of the 2026-12-17 update added theorems on two-state
reversible tables as a fifth verification target: the library `TwoStateBB` of
`legacy/small-urtm/lean`, with the new entry module `TwoStateBB.lean`, the
roots `two_state_roots` of the manifest, and the audit driver
`tests/AxSweepBB.lean` there. The modules `BBRev2Upper`, `BBRevFam`,
`BBRevFam1`, `TSDSweep`, and `TSDSweepTable` are unchanged from revision
`18a8f26b`. The twelve modules `BBRev2Budgets`, `BBRev2Exact`,
`BBRev2ExactLower`, `BBRev2HaltRight`, `BBRev2HaltRoot`,
`BBRev2HaltRootSmall`, `BBRev2One`, `BBRev2Orbit`, `BBRev2PeriodPrefix`,
`BBRev2Transfer`, `BBRev2Triangle`, and `BBRev2UpperFocus` are unchanged from
a second revision of the development repository, `187ee770`, which is
recorded in the manifest as `second_source_commit` with their hashes. The 21
other modules that these import were already part of the package and are
identical in both revisions.

A fifth part of the 2026-12-17 update added, from revision `18a8f26b`, the
readout modules `URTM.CTSHReadout*` and `URTM.NonHalt10_8` (nine modules,
eight new existence roots).

A sixth part of the 2026-12-17 update added, from revision `18a8f26b`, the
nonexistence root `URTMMeta.MapCF` with the modules `FourA`, `FourC`,
`FourCStrict`, `PotentialBridge`, and `MapCF` of `lean-meta` and the modules
`SmallDecide`, `SmallEnum`, and `SmallNorm` of `legacy/small-urtm/lean`.
`PotentialBridge.lean` was written by a collaborator and is unchanged from
the file received (SHA-256
`3a0e6815d4027cf46e015a74276316f4bb781d3b237f47311294db893d18650f`).

The extraction preserves the two separate proof environments and their relative
paths. The verification script checks the copied specification and universality
definitions for agreement, builds the selected proof roots, and audits their
axiom dependencies. See [verification.md](verification.md) for the commands and
scope of these checks.

## Update of 2026-12-27: four states and two symbols

This update adds 14 modules to `legacy/small-urtm/lean-meta/URTMMeta`
(`Annot`, `Canon42`, `Code42`, `Cover42`, `Drift`, `Enum42`, `GPack`, `Ghost`,
`Refine`, `Strata`, `Sym42`, `TPack`, `Transfer`, `Weighted`), unchanged from
development revision `b909ac3e`, the generator and the search programs
`tools/lb42/cover` and `tools/lb42/nfa`, and the two programs `ghost_cert.py`
and `annot_cert.py` of `tools/lb42`, from the same revision. The README of the
generator and `docs/four-state-two-symbol-proof.md` were written for this
package. The generated modules are attached to the release
`urtm42-2026-12-27`. The verification targets and `source-manifest.json` are
unchanged.

The update of 2026-12-30 added the modules `URTM.TSDSweepSharp` and
`URTMMeta.SweepSharp` (one new root each for the targets `twostate` and
`nonexistence`). Two more roots for `twostate` followed on the same day.
`URTM.TSDSweepCounter` treats the binary counter and `URTM.TSDSweepCounterM`
proves the exact sweep depth and its attainment for every `m ≥ 2`.
These modules were written in this repository and have no counterpart in
the development repository.
