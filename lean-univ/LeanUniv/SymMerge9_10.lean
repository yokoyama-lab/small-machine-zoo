/-
  **URTM(9,10)**: URTM(9,14) (`U9_14.U`, Morita's URTM(10,8) with copy_y_2 merged into case_y_1
  and tags on the cells) with four pairs of symbols merged, 14 → 10 symbols.

  Lean numbers of the symbols of `U9_14.U`: `syN9 (s_i, t) = i + 8·t` (`t` the tag), with
  `s0 = b`, `s1 = y`, `s2 = n`, `s3 = n'`, `s4 = Y`, `s5 = N`, `s6 = ∗`, `s7 = $`. Classes:
  * `Y = Y'` (12 ↦ 4), `N = N'` (13 ↦ 5), `$ = $'` (15 ↦ 7): a symbol and its tagged copy;
  * `n' = ∗'` (14 ↦ 3): the untagged `n'` and the tagged `∗`.
  The merge makes 3 pairs of quintuples coincide (two quintuples may share their merged read
  symbol in a state, or their merged written symbol into a state, when they become the same
  quintuple). `U0 = mapQ h U9_14.U` has 63 entries with these repeated; `U = U0.dedup` has 60.

  Universality: `SymMergeMod.isUTMStrict_mapQ_mod` with `e = (· % 8)`. The decoder of URTM(9,14)
  erases the tags first (`U9_14.d9_14`), so it reads the cells modulo 8 (`hd`). Every cell of a
  halting ID is not `n'` (`hP`, from the halting clause of `urtm9_14_simulates_ctsh`: a halting
  configuration is `finCfg9 C vf mf rm`, whose cells are `b`, `y`, `n`, `Y`, `N`, `∗`, `$`, possibly
  tagged). With `s = (3 ↦ 14)` the section undoes the merge modulo 8 on those symbols (`hseh`):
  the tagged `$` comes back as the untagged `$`, which the decoder does not distinguish.
  `h` is not injective on the halting symbols (both `$` and `$'` are on halting tapes), so
  `SymMerge.isUTMStrict_mapQ` does not apply directly. The counts, determinism and reversibility
  are checked by `decide +kernel`. Minimality is not claimed.
-/
import LeanUniv.U9_14
import LeanUniv.SymMergeMod
import LeanUniv.SymMergeDedup

namespace URTM.Univ.SymMerge9_10
open URTM URTM.Spec URTM.Univ.SymMerge URTM.Univ.SymMergeMod URTM.Univ.KToSpec
open URTM.CTSH URTM.Gen.K10_8
open URTM.CTSH.U9_14 (TS T9 encC9 finCfg9 tapeList9 RA9 un bk)

/-! ### The cells of the halting configurations of URTM(9,14) are not `n'` -/

theorem tp_prop {α : Type} (P : α → Prop) (b : α) (L : List α) (hb : P b) (hL : ∀ x ∈ L, P x)
    (i : ℤ) : P (CTSH.Sim.tp b L i) := by
  cases i with
  | ofNat n =>
    show P (L.getD n b)
    rw [List.getD_eq_getElem?_getD]
    cases hn : L[n]? with
    | none => simpa using hb
    | some x => simpa using hL x (List.mem_of_getElem? hn)
  | negSucc _ => exact hb

theorem lo_ne (c : Ch) : URTM.CTSH.U10_8.lo c ≠ .s3 := by cases c <;> decide
theorem up_ne (c : Ch) : URTM.CTSH.U10_8.up c ≠ .s3 := by cases c <;> decide

theorem Hi_ne (C : CTSH) (m : ℕ) : ∀ x ∈ URTM.CTSH.U10_8.Hi C m, x ≠ .s3 := by
  intro x hx
  simp only [URTM.CTSH.U10_8.Hi, CTSH.Sim.Hi, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨w, -, rfl⟩, hx⟩ := hx
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
  rcases hx with ⟨c, -, rfl⟩ | rfl
  · exact lo_ne c
  · decide

theorem Lo_ne (C : CTSH) (m : ℕ) : ∀ x ∈ URTM.CTSH.U10_8.Lo C m, x ≠ .s3 := by
  intro x hx
  simp only [URTM.CTSH.U10_8.Lo, CTSH.Sim.Lo, CTSH.Sim.LoCore] at hx
  split_ifs at hx
  · simp at hx
  · simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨_, ⟨w, -, rfl⟩, hx⟩ | rfl
    · simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · exact up_ne c
      · decide
    · decide

theorem un_ne (X : List URTM.Gen.K10_8.Sy) (hX : ∀ x ∈ X, x ≠ .s3) :
    ∀ t ∈ un X, (t : TS).1 ≠ .s3 := by
  intro t ht
  simp only [un, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact hX x hx

theorem map_ne {α : Type} (f : α → URTM.Gen.K10_8.Sy) (hf : ∀ a, f a ≠ .s3) (L : List α) :
    ∀ x ∈ L.map f, x ≠ .s3 := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact hf a

theorem RA9_ne (C : CTSH) (m : ℕ) : ∀ t ∈ RA9 C m, (t : TS).1 ≠ .s3 := by
  intro t ht
  unfold RA9 at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact un_ne _ (fun x hx => (List.mem_append.mp hx).elim (Hi_ne C m x) (map_ne _ lo_ne _ x)) t ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · decide
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact Lo_ne C m x hx

theorem tapeList9_ne (C : CTSH) (m : ℕ) (rm v : List Ch) :
    ∀ t ∈ tapeList9 C m rm v, (t : TS).1 ≠ .s3 := by
  intro t ht
  unfold tapeList9 at ht
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  rcases List.mem_append.mp ht with ht | ht
  · exact RA9_ne C m t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  exact un_ne _ (fun x hx => (List.mem_append.mp hx).elim (map_ne _ up_ne _ x) (map_ne _ lo_ne _ x)) t ht

/-- **No cell of a halting configuration of `T9` holds `n'`** (tagged or not). -/
theorem fin9_ne (C : CTSH) (vf : List Ch) (mf : ℕ) (rm : List Ch) (i : ℤ) :
    ((finCfg9 C vf mf rm).tape i).1 ≠ .s3 := by
  cases vf with
  | nil =>
    refine tp_prop (fun t : TS => t.1 ≠ .s3) bk _ (by decide) ?_ i
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact tapeList9_ne C mf rm [] t ht
    · rw [List.mem_singleton.mp ht]; decide
  | cons _ v =>
    refine tp_prop (fun t : TS => t.1 ≠ .s3) bk _ (by decide) ?_ i
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    rcases List.mem_append.mp ht with ht | ht
    · exact un_ne _ (Hi_ne C 0) t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    rcases List.mem_append.mp ht with ht | ht
    · exact un_ne _ (map_ne _ up_ne _) t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    exact un_ne _ (map_ne _ lo_ne _) t ht

/-! ### The merge -/

/-- The Lean numbers that can be on a halting tape of `U9_14.U`: all but `n'` (3). -/
def F : List ℕ := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem syN9_F (t : TS) (ht : t.1 ≠ .s3) : U9_14.syN9 t ∈ F := by
  obtain ⟨a, b⟩ := t
  cases a <;> cases b <;> first | exact absurd rfl ht | decide

/-- **The clause on the halting IDs**: from an encoded initial ID, `U9_14.U` halts only in a
    pseudo-state, with every cell in `F`. -/
theorem hP (n : ℕ) (a : Code) (γ : Spec.ID)
    (hγ : HaltsAt U9_14.U (toID 0 (Chain10_8.c10_8 (n, a))) γ) :
    γ.st ∉ U9_14.U.map Quint.p ∧ ∀ x, γ.tape x ∈ F := by
  rw [show toID 0 (Chain10_8.c10_8 (n, a)) = _ from U9_14.encList_eq9 _ _] at hγ
  obtain ⟨N, c', hN, rfl⟩ := (haltsAt_numCfg_iff (N := U9_14.num9_14) T9 _ _ γ).mp hγ
  obtain ⟨n', vf, mf, rm, -, rfl⟩ := (URTM.CTSH.U9_14.urtm9_14_simulates_ctsh _ _).2.1 N c' hN
  refine ⟨?_, fun x => syN9_F _ (fin9_ne _ _ _ _ _)⟩
  cases vf with
  | nil => show U9_14.num9_14.st (.halt .h0) ∉ U9_14.U.map Quint.p; decide +kernel
  | cons _ _ => show U9_14.num9_14.st (.halt .h1) ∉ U9_14.U.map Quint.p; decide +kernel

/-- The decoder of URTM(9,14) reads the cells modulo 8. -/
theorem hd (p : ℤ) (g g' : Code) (h : mapID (· % 8) (toID p g) = mapID (· % 8) (toID p g')) :
    U9_14.d9_14 g = U9_14.d9_14 g' :=
  Chain10_8.d10_8_toID p _ _ (by rw [U9_14.toID_erase, U9_14.toID_erase]; exact h)

/-- The merge: `Y' ↦ Y`, `N' ↦ N`, `∗' ↦ n'`, `$' ↦ $`. -/
def h : ℕ → ℕ := symMap [(12, 4), (13, 5), (14, 3), (15, 7)]

/-- The section used by the decoder: `n' ↦ ∗'` (the other classes are read back as their
    untagged member, the same modulo 8). -/
def s : ℕ → ℕ := symMap [(3, 14)]

theorem hseh : ∀ a ∈ F, s (h a) % 8 = a % 8 := by decide

/-- The merged list, with the coinciding quintuples repeated (63 entries). -/
def U0 : List Quint := mapQ h U9_14.U

/-- **URTM(9,10)**: the merged table, repeats removed (60 quintuples). -/
def U : List Quint := U0.dedup

/-- The witness is the merge of `U9_14.U` (pinned by `tests/check.sh`; `U9_14.U_def` fixes `U9_14.U`). -/
theorem U_def : U = (mapQ (symMap [(12, 4), (13, 5), (14, 3), (15, 7)]) U9_14.U).dedup := rfl

theorem U_mem : ∀ r, r ∈ U ↔ r ∈ U0 := fun _ => List.mem_dedup
theorem U_length : U0.length = 63 ∧ U.length = 60 := by decide +kernel
theorem U_counts : NStates U = 9 ∧ NSyms U = 10 := by decide +kernel
theorem U_det : Deterministic U := by decide +kernel
theorem U_rev : Reversible U := by decide +kernel

/-- **URTM(9,10) is a UTM in the strict sense of Morita Def. 7.1.** -/
theorem isUTMStrict_U : IsUTMStrict U :=
  (SymMergeDedup.isUTMStrict_congr U_mem).mpr
    (isUTMStrict_mapQ_mod (e := (· % 8)) ComputableEnc.c10_8_computable U9_14.d9_14_computable
      U9_14.strictBody_U9_14 (fun n a _ γ hγ => hP n a γ hγ)
      ((SymMergeDedup.deterministic_congr U_mem).mp U_det)
      (symMap_primrec _) (symMap_primrec _) (by decide) (by decide) hd hseh)

/-- **Existence of URTM(9,10)** in the exact sense of Morita's Def. 7.1. No hypotheses. -/
theorem exists_urtm_9_10 :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 9 ∧ NSyms U = 10 ∧
      IsUTMStrict U :=
  ⟨U, U_det, U_rev, U_counts.1, U_counts.2, isUTMStrict_U⟩

end URTM.Univ.SymMerge9_10
