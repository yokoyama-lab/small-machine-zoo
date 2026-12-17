/-
  **URTM(9,9)**: URTM(9,14) (`U9_14.U`) with five pairs of symbols merged, 14 → 9 symbols, read back
  according to the halting state.

  Lean numbers of the symbols of `U9_14.U` as in `SymMerge9_10`: `syN9 (s_i, t) = i + 8·t`, with
  `s0 = b`, `s1 = y`, `s2 = n`, `s3 = n'`, `s4 = Y`, `s5 = N`, `s6 = ∗`, `s7 = $`. Classes:
  * `Y = Y'` (12 ↦ 4), `N = N'` (13 ↦ 5), `$ = $'` (15 ↦ 7): a symbol and its tagged copy;
  * `n' = b'` (8 ↦ 3): the untagged `n'` and the tagged blank;
  * `y' = ∗'` (14 ↦ 9): the tagged `y` and the tagged `∗`.
  The merge makes 3 pairs of quintuples coincide; `U = (mapQ h U9_14.U).dedup` has 60 quintuples.

  The halting IDs of `U9_14.U` are `finCfg9 C vf mf rm`: in the state `null` (Lean number 10) when
  `vf = []`, in the state `halt` (11) otherwise. The tagged `y` occurs only on the tapes of the halting
  IDs in `halt`, the tagged `∗` only on those in `null`, and `n'` on none (`F`, `hP`). So the decoder
  sends the merged `y'`/`∗'` back to `y'` in `halt` and to `∗'` in `null`, sends `n'` back to `b'`, and
  then uses the decoder of URTM(9,14), which erases the tags (the read-back is correct modulo 8).
  Universality: `SymMergeState.isUTMStrict_mapQ_st` with `e = (· % 8)`. The counts, determinism and
  reversibility are checked by `decide +kernel`. Minimality is not claimed.
-/
import LeanUniv.SymMerge9_10
import LeanUniv.SymMergeState

namespace URTM.Univ.SymMerge9_9
open URTM URTM.Spec URTM.Univ.SymMerge URTM.Univ.SymMergeMod URTM.Univ.SymMergeState
open URTM.Univ.KToSpec URTM.CTSH URTM.Gen.K10_8
open URTM.CTSH.U9_14 (TS T9 encC9 finCfg9 tapeList9 RA9 un bk)
open URTM.Univ.SymMerge9_10 (tp_prop)

/-! ### The cells of the halting configurations, by halting state -/

/-- The Lean numbers on a halting tape in the state `null` (10) and `halt` (11). -/
def F (q : ℕ) : List ℕ :=
  if q = 10 then [0, 1, 2, 4, 5, 6, 7, 8, 14] else if q = 11 then [0, 1, 2, 4, 5, 6, 8, 9, 15] else []

/-- The symbols of the rule area left of the phase marker and of the strings: `y`, `n`, `∗`. -/
theorem Hi_mem (C : CTSH) (m : ℕ) : ∀ x ∈ URTM.CTSH.U10_8.Hi C m, x = .s1 ∨ x = .s2 ∨ x = .s6 := by
  intro x hx
  simp only [URTM.CTSH.U10_8.Hi, CTSH.Sim.Hi, List.mem_flatten, List.mem_map] at hx
  obtain ⟨_, ⟨w, -, rfl⟩, hx⟩ := hx
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
  rcases hx with ⟨c, -, rfl⟩ | rfl
  · cases c <;> simp [URTM.CTSH.U10_8.lo]
  · simp

theorem Lo_mem (C : CTSH) (m : ℕ) : ∀ x ∈ URTM.CTSH.U10_8.Lo C m, x = .s4 ∨ x = .s5 ∨ x = .s6 := by
  intro x hx
  simp only [URTM.CTSH.U10_8.Lo, CTSH.Sim.Lo, CTSH.Sim.LoCore] at hx
  split_ifs at hx
  · simp at hx
  · simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨_, ⟨w, -, rfl⟩, hx⟩ | rfl
    · simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl
      · cases c <;> simp [URTM.CTSH.U10_8.up]
      · simp
    · simp

theorem lo_mem (c : Ch) : URTM.CTSH.U10_8.lo c = .s1 ∨ URTM.CTSH.U10_8.lo c = .s2 := by
  cases c <;> simp [URTM.CTSH.U10_8.lo]
theorem up_mem (c : Ch) : URTM.CTSH.U10_8.up c = .s4 ∨ URTM.CTSH.U10_8.up c = .s5 := by
  cases c <;> simp [URTM.CTSH.U10_8.up]

/-- The untagged cells of the strings and of the rule area (`y`, `n`, `Y`, `N`, `∗`) are in both lists. -/
theorem un_F (q : ℕ) (hq : q = 10 ∨ q = 11) (X : List URTM.Gen.K10_8.Sy)
    (hX : ∀ x ∈ X, x = .s1 ∨ x = .s2 ∨ x = .s4 ∨ x = .s5 ∨ x = .s6) :
    ∀ t ∈ un X, U9_14.syN9 t ∈ F q := by
  intro t ht
  simp only [un, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  rcases hq with rfl | rfl <;> rcases hX x hx with rfl | rfl | rfl | rfl | rfl <;> decide

theorem F_null (C : CTSH) (mf : ℕ) (rm : List Ch) (i : ℤ) :
    U9_14.syN9 ((finCfg9 C [] mf rm).tape i) ∈ F 10 := by
  refine tp_prop (fun t : TS => U9_14.syN9 t ∈ F 10) bk _ (by decide) ?_ i
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · unfold tapeList9 at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    rcases List.mem_append.mp ht with ht | ht
    · unfold RA9 at ht
      rcases List.mem_append.mp ht with ht | ht
      · refine un_F 10 (.inl rfl) _ (fun x hx => ?_) t ht
        rcases List.mem_append.mp hx with hx | hx
        · rcases Hi_mem C mf x hx with h | h | h <;> simp [h]
        · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
          rcases lo_mem c with h | h <;> simp [h]
      · rcases List.mem_cons.mp ht with rfl | ht
        · decide
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
          rcases Lo_mem C mf x hx with rfl | rfl | rfl <;> decide
    rcases List.mem_cons.mp ht with rfl | ht
    · decide
    refine un_F 10 (.inl rfl) _ (fun x hx => ?_) t ht
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      rcases up_mem c with h | h <;> simp [h]
    · simp at hx
  · rw [List.mem_singleton.mp ht]; decide

theorem F_halt (C : CTSH) (c : Ch) (v : List Ch) (mf : ℕ) (rm : List Ch) (i : ℤ) :
    U9_14.syN9 ((finCfg9 C (c :: v) mf rm).tape i) ∈ F 11 := by
  refine tp_prop (fun t : TS => U9_14.syN9 t ∈ F 11) bk _ (by decide) ?_ i
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  rcases List.mem_append.mp ht with ht | ht
  · exact un_F 11 (.inr rfl) _ (fun x hx => by rcases Hi_mem C 0 x hx with h | h | h <;> simp [h]) t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  rcases List.mem_append.mp ht with ht | ht
  · exact un_F 11 (.inr rfl) _ (fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      rcases up_mem c with h | h <;> simp [h]) t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · decide
  · exact un_F 11 (.inr rfl) _ (fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      rcases lo_mem c with h | h <;> simp [h]) t ht

/-- **The clause on the halting IDs**: from an encoded initial ID, `U9_14.U` halts only in a
    pseudo-state `q`, with every cell in `F q`. -/
theorem hP (n : ℕ) (a : Code) (γ : Spec.ID)
    (hγ : HaltsAt U9_14.U (toID 0 (Chain10_8.c10_8 (n, a))) γ) :
    γ.st ∉ U9_14.U.map Quint.p ∧ ∀ x, γ.tape x ∈ F γ.st := by
  rw [show toID 0 (Chain10_8.c10_8 (n, a)) = _ from U9_14.encList_eq9 _ _] at hγ
  obtain ⟨N, c', hN, rfl⟩ := (haltsAt_numCfg_iff (N := U9_14.num9_14) T9 _ _ γ).mp hγ
  obtain ⟨n', vf, mf, rm, -, rfl⟩ := (URTM.CTSH.U9_14.urtm9_14_simulates_ctsh _ _).2.1 N c' hN
  cases vf with
  | nil =>
    exact ⟨show U9_14.num9_14.st (.halt .h0) ∉ U9_14.U.map Quint.p by decide +kernel,
      fun x => F_null _ _ _ _⟩
  | cons c v =>
    exact ⟨show U9_14.num9_14.st (.halt .h1) ∉ U9_14.U.map Quint.p by decide +kernel,
      fun x => F_halt _ _ _ _ _ _⟩

/-! ### The merge -/

/-- The merge: `Y' ↦ Y`, `N' ↦ N`, `$' ↦ $`, `b' ↦ n'`, `∗' ↦ y'`. -/
def h : ℕ → ℕ := symMap [(8, 3), (12, 4), (13, 5), (14, 9), (15, 7)]

/-- The read-back: `n' ↦ b'` in both halting states, and in `null` (10) also `y' ↦ ∗'`. -/
def s (q a : ℕ) : ℕ := symMap [(3, 8)] (if q = 10 ∧ a = 9 then 14 else a)

theorem s_primrec : Primrec₂ s := by
  have hc : PrimrecPred (fun p : ℕ × ℕ => p.1 = 10 ∧ p.2 = 9) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 10)).and (Primrec.eq.comp Primrec.snd (Primrec.const 9))
  exact ((symMap_primrec _).comp (Primrec.ite hc (Primrec.const 14) Primrec.snd)).to₂

theorem s0 (q : ℕ) : s q 0 = 0 := by unfold s; split_ifs <;> simp_all [symMap]

theorem hseh : ∀ q, ∀ a ∈ F q, s q (h a) % 8 = a % 8 := by
  intro q a ha
  unfold F at ha
  split_ifs at ha with h1 h2
  · subst h1; revert a; decide
  · subst h2; revert a; decide
  · simp at ha

/-- The merged list, with the coinciding quintuples repeated (63 entries). -/
def U0 : List Quint := mapQ h U9_14.U

/-- **URTM(9,9)**: the merged table, repeats removed (60 quintuples). -/
def U : List Quint := U0.dedup

/-- The witness is the merge of `U9_14.U` (pinned by `tests/check.sh`). -/
theorem U_def : U = (mapQ (symMap [(8, 3), (12, 4), (13, 5), (14, 9), (15, 7)]) U9_14.U).dedup := rfl

theorem U_mem : ∀ r, r ∈ U ↔ r ∈ U0 := fun _ => List.mem_dedup
theorem U_length : U0.length = 63 ∧ U.length = 60 := by decide +kernel
theorem U_counts : NStates U = 9 ∧ NSyms U = 9 := by decide +kernel
theorem U_det : Deterministic U := by decide +kernel
theorem U_rev : Reversible U := by decide +kernel

/-- **URTM(9,9) is a UTM in the strict sense of Morita Def. 7.1.** -/
theorem isUTMStrict_U : IsUTMStrict U :=
  (SymMergeDedup.isUTMStrict_congr U_mem).mpr
    (isUTMStrict_mapQ_st (e := (· % 8)) ComputableEnc.c10_8_computable U9_14.d9_14_computable
      U9_14.strictBody_U9_14 (fun n a _ γ hγ => hP n a γ hγ)
      ((SymMergeDedup.deterministic_congr U_mem).mp U_det)
      (symMap_primrec _) s_primrec (by decide) s0 SymMerge9_10.hd hseh)

/-- **Existence of URTM(9,9)** in the exact sense of Morita's Def. 7.1. No hypotheses. -/
theorem exists_urtm_9_9 :
    ∃ U : List Quint, Deterministic U ∧ Reversible U ∧ NStates U = 9 ∧ NSyms U = 9 ∧
      IsUTMStrict U :=
  ⟨U, U_det, U_rev, U_counts.1, U_counts.2, isUTMStrict_U⟩

end URTM.Univ.SymMerge9_9
