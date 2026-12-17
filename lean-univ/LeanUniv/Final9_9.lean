/-
  **URTM(9,9) in the sense of Def. 7.1** (computable encoding and decoding included)

  URTM(9,14) (`Final9_14`) with five pairs of symbols merged: each of `Y`, `N`, `$` with its tagged
  copy, the untagged `n'` with the tagged blank, and the tagged `y` with the tagged `∗`
  (`LeanUniv/SymMerge9_9.lean`). The witness is `SymMerge9_9.U`, 60 quintuples
  (`SymMerge9_9.U_def`). The encoder is the one of (10,8) with the merge applied; the decoder sends
  the merged symbols back according to the halting state (the tagged `y` occurs only in halting IDs
  in `halt`, the tagged `∗` only in those in `null`) and then uses the decoder of URTM(9,14), which
  erases the tags. The general step is `SymMergeState.isUTMStrict_mapQ_st`.
  No hypotheses. Minimality is not claimed.

  The versions as in `FinalBook`, `FinalBlank` and `FinalMoritaCount`: the witness without its two
  halting quintuples `SymMergeBook9_9.B` (58 quintuples, `book_urtm_9_9`), the blank and the
  symbols read and written, and Morita's counts (targets counted, only the symbols in the table).
-/
import LeanUniv.SymMergeBook9_9

namespace URTM.Univ.Final9_9
open URTM URTM.Spec

theorem exists_urtm_9_9 :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 9 ∧ NSyms U = 9 ∧
      IsUTMStrict U :=
  SymMerge9_9.exists_urtm_9_9

open URTM.Univ.SymMergeBook9_9 (B H B_book B_counts B_det B_rev isUTMStrict_B B_blank U_blank B_count
  U_countDesc)
open URTM.Univ.MoritaCount URTM.Univ.DropGen

theorem exists_urtm_9_9_book :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 9 ∧ NSyms U = 9 ∧
      IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_counts.1, B_counts.2, isUTMStrict_B⟩

theorem book_urtm_9_9 :
    B = dropT SymMerge9_9.U H ∧
    H = SymMerge9_9.U.filter (fun r => decide (r.q ∉ SymMerge9_9.U.map Quint.p)) ∧
    B.length + 2 = SymMerge9_9.U.length ∧ (∀ r ∈ B, r.q ∈ B.map Quint.p) ∧
    Deterministic B ∧ Reversible B ∧ NStates B = 9 ∧ NSyms B = 9 ∧ IsUTMStrict B :=
  ⟨rfl, B_book.1, B_book.2.1, B_book.2.2, B_det, B_rev, B_counts.1, B_counts.2, isUTMStrict_B⟩

theorem exists_urtm_9_9_blank :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧
    NStates U = 9 ∧ NSyms U = 9 ∧ (∃ r ∈ U, r.s = 0) ∧
    (symbols U).dedup.length = 9 ∧
    (∀ x ∈ symbols U, (∃ r ∈ U, r.s = x) ∧ (∃ r ∈ U, r.t = x)) ∧
    (states U).dedup.length = 9 ∧ IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_counts.1, B_counts.2, B_blank.1, B_blank.2.1.trans B_counts.2, B_blank.2.2.1,
    B_blank.2.2.2.trans B_counts.1, isUTMStrict_B⟩

theorem blank_desc_9_9 :
    (∃ r ∈ SymMerge9_9.U, r.s = 0) ∧ (symbols SymMerge9_9.U).dedup.length = NSyms SymMerge9_9.U ∧
    (∀ x ∈ symbols SymMerge9_9.U, (∃ r ∈ SymMerge9_9.U, r.s = x) ∧ (∃ r ∈ SymMerge9_9.U, r.t = x)) :=
  U_blank

theorem exists_urtm_9_9_moritaCount :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧
    NStatesMorita U = 9 ∧ NSymsMorita U = 9 ∧ 0 ∈ symbols U ∧ IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_count.1, B_count.2.1, B_count.2.2, isUTMStrict_B⟩

theorem count_desc_9_9 :
    NStatesMorita SymMerge9_9.U = 9 + 2 ∧ NSymsMorita SymMerge9_9.U = 9 :=
  U_countDesc

end URTM.Univ.Final9_9
