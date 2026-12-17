/-
  **URTM(11,7) in the sense of Def. 7.1** (computable encoding and decoding included), and the
  versions as in `FinalBook`, `FinalBlank` and `FinalMoritaCount`.

  Morita's URTM(13,7) with two pairs of states merged (copy_y_2 into case_y_2, copy_n_2 into
  copy_end); the differences are carried by rewriting y or n to N during sweeps
  (`URTM.CTSH.U11_7.T11 = T.map chg`, lean/URTM/CTSH11_7.lean, table not written out). Found by the
  chain "merge two states by tags, then merge symbols" applied twice to (13,7)
  (results/chain-2026-11-01). The witness is `U11_7.U = numT U13_7.num T11` (`U11_7.U_def`);
  encoder and readout are those of (13,7). No hypotheses. Minimality is not claimed.

  The witness without its two halting quintuples is `B` (57 quintuples, `book_urtm_11_7`).
-/
import LeanUniv.U11_7
import LeanUniv.Book
import LeanUniv.MoritaCount

namespace URTM.Univ.Final11_7
open URTM URTM.Spec URTM.Univ.DropGen URTM.Univ.MoritaGen URTM.Univ.MoritaCount

theorem exists_urtm_11_7 :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 11 ∧ NSyms U = 7 ∧
      IsUTMStrict U :=
  U11_7.exists_urtm_11_7

/-- The two halting quintuples (as for (13,7)). -/
def H : List Quint := [⟨0, 0, 0, .Z, 13⟩, ⟨1, 0, 0, .Z, 14⟩]
/-- **URTM(11,7) without its halting quintuples** (57 quintuples). -/
def B : List Quint := dropT U11_7.U H

theorem B_book :
    H = U11_7.U.filter (fun r => decide (r.q ∉ U11_7.U.map Quint.p)) ∧
    B.length + 2 = U11_7.U.length ∧ ∀ r ∈ B, r.q ∈ B.map Quint.p := by decide +kernel
theorem B_counts : NStates B = 11 ∧ NSyms B = 7 := by decide +kernel
theorem B_det : Deterministic B := deterministic_dropT _ U11_7.U_det
theorem B_rev : Reversible B := reversible_dropT _ U11_7.U_rev
theorem isUTMStrict_B : IsUTMStrict B :=
  ChainGen.isUTMStrict_drop_ctsh (encM_primrec _ _ _) (readM_primrec _ _ _) U11_7.body_U
    U11_7.U_det (by decide +kernel) _ (fun _ _ => rfl) (by decide +kernel) (by decide +kernel)

theorem exists_urtm_11_7_book :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 11 ∧ NSyms U = 7 ∧
      IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_counts.1, B_counts.2, isUTMStrict_B⟩

theorem book_urtm_11_7 :
    B = dropT U11_7.U H ∧
    H = U11_7.U.filter (fun r => decide (r.q ∉ U11_7.U.map Quint.p)) ∧
    B.length + 2 = U11_7.U.length ∧ (∀ r ∈ B, r.q ∈ B.map Quint.p) ∧
    Deterministic B ∧ Reversible B ∧ NStates B = 11 ∧ NSyms B = 7 ∧ IsUTMStrict B :=
  ⟨rfl, B_book.1, B_book.2.1, B_book.2.2, B_det, B_rev, B_counts.1, B_counts.2, isUTMStrict_B⟩

theorem B_blank :
    (∃ r ∈ B, r.s = 0) ∧ (symbols B).dedup.length = NSyms B ∧
    (∀ x ∈ symbols B, (∃ r ∈ B, r.s = x) ∧ (∃ r ∈ B, r.t = x)) ∧
    (states B).dedup.length = NStates B := by decide +kernel

theorem exists_urtm_11_7_blank :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧
    NStates U = 11 ∧ NSyms U = 7 ∧ (∃ r ∈ U, r.s = 0) ∧
    (symbols U).dedup.length = 7 ∧
    (∀ x ∈ symbols U, (∃ r ∈ U, r.s = x) ∧ (∃ r ∈ U, r.t = x)) ∧
    (states U).dedup.length = 11 ∧ IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_counts.1, B_counts.2, B_blank.1, B_blank.2.1.trans B_counts.2, B_blank.2.2.1,
    B_blank.2.2.2.trans B_counts.1, isUTMStrict_B⟩

theorem blank_desc_11_7 :
    (∃ r ∈ U11_7.U, r.s = 0) ∧ (symbols U11_7.U).dedup.length = NSyms U11_7.U ∧
    (∀ x ∈ symbols U11_7.U, (∃ r ∈ U11_7.U, r.s = x) ∧ (∃ r ∈ U11_7.U, r.t = x)) := by
  decide +kernel

theorem B_count : NStatesMorita B = 11 ∧ NSymsMorita B = 7 ∧ 0 ∈ symbols B := by decide +kernel

theorem exists_urtm_11_7_moritaCount :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧
    NStatesMorita U = 11 ∧ NSymsMorita U = 7 ∧ 0 ∈ symbols U ∧ IsUTMStrict U :=
  ⟨B, B_det, B_rev, B_count.1, B_count.2.1, B_count.2.2, isUTMStrict_B⟩

theorem count_desc_11_7 :
    NStatesMorita U11_7.U = 11 + 2 ∧ NSymsMorita U11_7.U = 7 := by decide +kernel

end URTM.Univ.Final11_7
