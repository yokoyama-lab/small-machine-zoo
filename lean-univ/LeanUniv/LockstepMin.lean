/-
  **A lower bound on the number of symbols of a lockstep child, from a clique of conflicts** (T36, 2026-11-11).

  Setting. A *history table* `H` is a list of quintuples `⟨q, x, y, d, g⟩` read as: "a cell whose history is the
  node `x` is read in the parent state `q`; the cell then has the history `y`; the head moves `d` and the parent
  goes to the state `g`". States are the parent's states; `x`, `y` are node numbers (positions `Quint.s`,
  `Quint.t`). A child table `T` *contains the image of `H`* under a state map `μ` and a colouring `col` of the
  nodes when `img μ col r = ⟨μ r.p, col r.s, col r.t, r.d, μ r.q⟩ ∈ T` for every row `r` of `H`.
  (`LockstepBridge` shows that a deterministic child that runs in lockstep with the parent on the sample inputs
  contains such an image.)

  Facts are of two kinds: `col x = col y` (nodes) and `μ a = μ b` (states). From two rows `i`, `j` of `H`:
  * `det`: the source states are `μ`-equal and the read nodes `col`-equal. Then the directions agree (else a
    clash), the target states are `μ`-equal and the written nodes `col`-equal (`Spec.Deterministic`).
  * `rev`: the target states are `μ`-equal and the written nodes `col`-equal. Then the directions agree (else a
    clash), the source states are `μ`-equal and the read nodes `col`-equal (`Spec.Reversible`).
  * `dir`: the target states are `μ`-equal and the directions differ: a clash (`dir_lemma`, the direction
    lemma: in a reversible table all quintuples entering one state move the same way).
  A new state fact that is listed in `neq` (state pairs assumed `μ`-different) is a clash.

  This is the checker of results/closure-2026-11-10/lockstep_replay.py (`replay`), step for step.
  The difference from `SymMergeMin` (T30) is that state equalities are facts too: nothing is assumed about `μ`
  beyond the hypotheses `hyp` (equalities) and `neq` (inequalities).

  * `run_sound`: a certificate that `run` accepts is a contradiction.
  * `lowerBound`: if `check H hyp neq K cs`, every deterministic and reversible `T` containing the image of `H`
    under `μ`, `col` with `hyp`, `neq` true for `μ` has `K.length ≤ Spec.NSyms T`.
  * `merge_bound`: if `mergeOK H S M c₁ c₂` (every pair of states of `S` has a certificate that merging it
    costs `M` symbols or is impossible), then `NStates T < S.length → M ≤ NSyms T`.
  * The `_used` forms bound `(symbols T).dedup.length`, the symbols that occur in `T` (`NSymsMorita`), which
    is at most `NSyms T` (`NSyms` counts the blank even when no quintuple reads or writes it).
  Certificates are checked by `decide +kernel` on `Bool` functions.

  Scope: statements about tables containing the image of one given `H`. Nothing about URTMs in general.
-/
import LeanUniv.Strict

namespace URTM.Univ.LockstepMin
open URTM URTM.Spec

/-- The image of a row of the history table: states through `μ`, nodes through `col`. -/
def img (μ col : ℕ → ℕ) (r : Quint) : Quint := ⟨μ r.p, col r.s, col r.t, r.d, μ r.q⟩

/-! ### Certificates -/

/-- One step of a certificate. Positions `i`, `j` index the history table `H`. -/
inductive CStep where
  /-- node facts `a ~ b`, `b ~ c` give `a ~ c` -/
  | tn (a b c : ℕ)
  /-- state facts `a ~ b`, `b ~ c` give `a ~ c` -/
  | ts (a b c : ℕ)
  /-- rows `i`, `j`: equal source states and read nodes -/
  | det (i j : ℕ)
  /-- rows `i`, `j`: equal target states and written nodes -/
  | rev (i j : ℕ)
  /-- rows `i`, `j`: equal target states, different directions -/
  | dir (i j : ℕ)

/-- `x ~ y` is known: equal, or a fact in either order. -/
def holds (F : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  x == y || F.contains (x, y) || F.contains (y, x)

/-- The state pair `a`, `b` is one that is assumed `μ`-different. -/
def neqHit (neq : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  a != b && (neq.contains (a, b) || neq.contains (b, a))

/-- Outcome of one step: new fact lists, a clash (contradiction), or a step that does not apply. -/
inductive Res where
  | cont (FN FS : List (ℕ × ℕ))
  | clash
  | bad

/-- One step from the node facts `FN` and the state facts `FS`. -/
def stepRes (H : List Quint) (neq FN FS : List (ℕ × ℕ)) : CStep → Res
  | .tn a b c => if holds FN a b && holds FN b c then .cont ((a, c) :: FN) FS else .bad
  | .ts a b c =>
    if holds FS a b && holds FS b c then
      (if neqHit neq a c then .clash else .cont FN ((a, c) :: FS))
    else .bad
  | .dir i j =>
    match H[i]?, H[j]? with
    | some r₁, some r₂ => if holds FS r₁.q r₂.q && r₁.d != r₂.d then .clash else .bad
    | _, _ => .bad
  | .det i j =>
    match H[i]?, H[j]? with
    | some r₁, some r₂ =>
      if holds FS r₁.p r₂.p && holds FN r₁.s r₂.s then
        (if r₁.d != r₂.d || neqHit neq r₁.q r₂.q then .clash
         else .cont ((r₁.t, r₂.t) :: FN) ((r₁.q, r₂.q) :: FS))
      else .bad
    | _, _ => .bad
  | .rev i j =>
    match H[i]?, H[j]? with
    | some r₁, some r₂ =>
      if holds FS r₁.q r₂.q && holds FN r₁.t r₂.t then
        (if r₁.d != r₂.d || neqHit neq r₁.p r₂.p then .clash
         else .cont ((r₁.s, r₂.s) :: FN) ((r₁.p, r₂.p) :: FS))
      else .bad
    | _, _ => .bad

/-- Run the steps from the facts `FN`, `FS`; `true` iff a clash is reached. -/
def run (H : List Quint) (neq : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) → List CStep → Bool
  | _, _, [] => false
  | FN, FS, s :: ss =>
    match stepRes H neq FN FS s with
    | .cont FN' FS' => run H neq FN' FS' ss
    | .clash => true
    | .bad => false

/-- **Refutation**: the hypotheses `hyp` alone lead to a clash (no child at all). -/
def refute (H : List Quint) (hyp neq : List (ℕ × ℕ)) (ss : List CStep) : Bool :=
  run H neq [] hyp ss

/-- `a` conflicts with each element of `K`, the certificates taken in order; returns the rest. -/
def rowOK (H : List Quint) (hyp neq : List (ℕ × ℕ)) (a : ℕ) :
    List ℕ → List (List CStep) → Option (List (List CStep))
  | [], cs => some cs
  | _ :: _, [] => none
  | b :: K, ss :: cs => if run H neq [(a, b)] hyp ss then rowOK H hyp neq a K cs else none

/-- Every pair of `K` (earlier, later) conflicts; certificates row by row, none left over. -/
def cliqueOK (H : List Quint) (hyp neq : List (ℕ × ℕ)) : List ℕ → List (List CStep) → Bool
  | [], cs => cs.isEmpty
  | a :: K, cs =>
    match rowOK H hyp neq a K cs with
    | some cs' => cliqueOK H hyp neq K cs'
    | none => false

/-- The node `x` occurs in some row of `H` (read or written). -/
def onTable (H : List Quint) (x : ℕ) : Bool := H.any fun r => r.s == x || r.t == x

/-- **The certificate check**: the nodes of `K` occur in `H` and pairwise conflict under `hyp`, `neq`. -/
def check (H : List Quint) (hyp neq : List (ℕ × ℕ)) (K : List ℕ) (cs : List (List CStep)) : Bool :=
  K.all (onTable H) && cliqueOK H hyp neq K cs

/-! ### Soundness -/

/-- All facts hold for `f`. -/
def Good (f : ℕ → ℕ) (F : List (ℕ × ℕ)) : Prop := ∀ x y, (x, y) ∈ F → f x = f y

/-- All listed pairs are different under `μ`. -/
def Apart (μ : ℕ → ℕ) (neq : List (ℕ × ℕ)) : Prop := ∀ a b, (a, b) ∈ neq → μ a ≠ μ b

theorem Good.nil (f : ℕ → ℕ) : Good f [] := fun _ _ h => by simp at h

theorem Good.cons {f : ℕ → ℕ} {F : List (ℕ × ℕ)} {a b : ℕ} (h : f a = f b) (hF : Good f F) :
    Good f ((a, b) :: F) := by
  intro x y hxy
  rcases List.mem_cons.mp hxy with he | he
  · cases he; exact h
  · exact hF _ _ he

theorem Apart.nil (μ : ℕ → ℕ) : Apart μ [] := fun _ _ h => by simp at h

theorem holds_sound {f : ℕ → ℕ} {F : List (ℕ × ℕ)} {x y : ℕ} (hF : Good f F)
    (h : holds F x y = true) : f x = f y := by
  simp only [holds, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (rfl | h) | h
  · rfl
  · exact hF _ _ h
  · exact (hF _ _ h).symm

theorem neqHit_sound {μ : ℕ → ℕ} {neq : List (ℕ × ℕ)} (hN : Apart μ neq) {a b : ℕ}
    (h : neqHit neq a b = true) : μ a ≠ μ b := by
  simp only [neqHit, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h.2 with h | h
  · exact hN _ _ h
  · exact fun e => hN _ _ h e.symm

/-- The symbols that occur in `T` are at most `Spec.NSyms T`, which also counts the blank. -/
theorem used_le_NSyms (T : List Quint) : (symbols T).dedup.length ≤ NSyms T := by
  have hsub : (symbols T).dedup ⊆ (0 :: symbols T).dedup := fun z hz =>
    List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_dedup.mp hz))
  exact ((List.nodup_dedup _).subperm hsub).length_le

/-- **The direction lemma** (Morita's form of reversibility): in a reversible table, two quintuples that
    enter the same state move the head the same way. -/
theorem dir_lemma {T : List Quint} (hR : Reversible T) {r₁ r₂ : Quint} (h₁ : r₁ ∈ T) (h₂ : r₂ ∈ T)
    (hq : r₁.q = r₂.q) : r₁.d = r₂.d := by
  by_cases he : r₁ = r₂
  · rw [he]
  · exact (hR _ h₁ _ h₂ he hq).1

section
variable {H : List Quint} {μ col : ℕ → ℕ} {T : List Quint} {neq : List (ℕ × ℕ)}

/-- The direction lemma on the history table: two parent states that are entered from different directions
    cannot be sent to the same child state. -/
theorem dir_states (himg : ∀ r ∈ H, img μ col r ∈ T) (hR : Reversible T) {r₁ r₂ : Quint}
    (h₁ : r₁ ∈ H) (h₂ : r₂ ∈ H) (hq : μ r₁.q = μ r₂.q) : r₁.d = r₂.d :=
  dir_lemma (r₁ := img μ col r₁) (r₂ := img μ col r₂) hR (himg _ h₁) (himg _ h₂) hq

theorem det_rows (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) {r₁ r₂ : Quint}
    (h₁ : r₁ ∈ H) (h₂ : r₂ ∈ H) (hp : μ r₁.p = μ r₂.p) (hs : col r₁.s = col r₂.s) :
    r₁.d = r₂.d ∧ μ r₁.q = μ r₂.q ∧ col r₁.t = col r₂.t := by
  have he := hD _ (himg _ h₁) _ (himg _ h₂) hp hs
  simp only [img, Quint.mk.injEq] at he
  exact ⟨he.2.2.2.1, he.2.2.2.2, he.2.2.1⟩

theorem rev_rows (himg : ∀ r ∈ H, img μ col r ∈ T) (hR : Reversible T) {r₁ r₂ : Quint}
    (h₁ : r₁ ∈ H) (h₂ : r₂ ∈ H) (hq : μ r₁.q = μ r₂.q) (ht : col r₁.t = col r₂.t) :
    r₁.d = r₂.d ∧ μ r₁.p = μ r₂.p ∧ col r₁.s = col r₂.s := by
  have he : img μ col r₁ = img μ col r₂ := by
    by_contra hne
    exact (hR _ (himg _ h₁) _ (himg _ h₂) hne hq).2 ht
  simp only [img, Quint.mk.injEq] at he
  exact ⟨he.2.2.2.1, he.1, he.2.1⟩

/-- One step never reaches a clash and keeps the facts true. -/
theorem stepRes_sound (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (hN : Apart μ neq) {FN FS : List (ℕ × ℕ)} (hFN : Good col FN) (hFS : Good μ FS) (s : CStep) :
    stepRes H neq FN FS s ≠ .clash ∧
      ∀ FN' FS', stepRes H neq FN FS s = .cont FN' FS' → Good col FN' ∧ Good μ FS' := by
  cases s with
  | tn a b c =>
    simp only [stepRes]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      refine ⟨by simp, fun FN' FS' he => ?_⟩
      cases he
      exact ⟨Good.cons ((holds_sound hFN h.1).trans (holds_sound hFN h.2)) hFN, hFS⟩
    · simp
  | ts a b c =>
    simp only [stepRes]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have hac : μ a = μ c := (holds_sound hFS h.1).trans (holds_sound hFS h.2)
      split
      · rename_i hn
        exact absurd hac (neqHit_sound hN hn)
      · refine ⟨by simp, fun FN' FS' he => ?_⟩
        cases he
        exact ⟨hFN, Good.cons hac hFS⟩
    · simp
  | dir i j =>
    simp only [stepRes]
    split
    · rename_i r₁ r₂ h₁ h₂
      split
      · rename_i hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        exact absurd (dir_states himg hR (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)
          (holds_sound hFS hc.1)) hc.2
      · simp
    · simp
  | det i j =>
    simp only [stepRes]
    split
    · rename_i r₁ r₂ h₁ h₂
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have he := det_rows himg hD (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)
          (holds_sound hFS hc.1) (holds_sound hFN hc.2)
        split
        · rename_i hn
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hn
          rcases hn with hn | hn
          · exact absurd he.1 hn
          · exact absurd he.2.1 (neqHit_sound hN hn)
        · refine ⟨by simp, fun FN' FS' hh => ?_⟩
          cases hh
          exact ⟨Good.cons he.2.2 hFN, Good.cons he.2.1 hFS⟩
      · simp
    · simp
  | rev i j =>
    simp only [stepRes]
    split
    · rename_i r₁ r₂ h₁ h₂
      split
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        have he := rev_rows himg hR (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂)
          (holds_sound hFS hc.1) (holds_sound hFN hc.2)
        split
        · rename_i hn
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hn
          rcases hn with hn | hn
          · exact absurd he.1 hn
          · exact absurd he.2.1 (neqHit_sound hN hn)
        · refine ⟨by simp, fun FN' FS' hh => ?_⟩
          cases hh
          exact ⟨Good.cons he.2.2 hFN, Good.cons he.2.1 hFS⟩
      · simp
    · simp

/-- **A certificate that `run` accepts is a contradiction**: for every `μ`, `col` and every deterministic,
    reversible `T` that contains the image of `H`, with the facts true and the pairs of `neq` apart. -/
theorem run_sound (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (hN : Apart μ neq) :
    ∀ (ss : List CStep) (FN FS : List (ℕ × ℕ)), Good col FN → Good μ FS →
      run H neq FN FS ss = true → False := by
  intro ss
  induction ss with
  | nil => intro FN FS _ _ h; simp [run] at h
  | cons s ss ih =>
    intro FN FS hFN hFS h
    have hs := stepRes_sound himg hD hR hN hFN hFS s
    simp only [run] at h
    split at h
    · rename_i FN' FS' he
      exact ih FN' FS' (hs.2 _ _ he).1 (hs.2 _ _ he).2 h
    · rename_i hc
      exact hs.1 hc
    · simp at h

/-- A refutation: no such `μ`, `col`, `T`. -/
theorem refute_sound {hyp : List (ℕ × ℕ)} {ss : List CStep} (hc : refute H hyp neq ss = true)
    (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (hH : Good μ hyp) (hN : Apart μ neq) : False :=
  run_sound himg hD hR hN ss [] hyp (Good.nil col) hH hc

theorem conflict {hyp : List (ℕ × ℕ)} (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hH : Good μ hyp) (hN : Apart μ neq) {a b : ℕ} {ss : List CStep}
    (h : run H neq [(a, b)] hyp ss = true) : col a ≠ col b := fun hab =>
  run_sound himg hD hR hN ss [(a, b)] hyp (Good.cons hab (Good.nil col)) hH h

theorem rowOK_sound {hyp : List (ℕ × ℕ)} (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hH : Good μ hyp) (hN : Apart μ neq) (a : ℕ) :
    ∀ (K : List ℕ) (cs cs' : List (List CStep)),
      rowOK H hyp neq a K cs = some cs' → ∀ b ∈ K, col a ≠ col b := by
  intro K
  induction K with
  | nil => intro _ _ _ b hb; simp at hb
  | cons b K ih =>
    intro cs cs' h c hc
    cases cs with
    | nil => simp [rowOK] at h
    | cons ss cs =>
      simp only [rowOK] at h
      split at h
      · rename_i hr
        rcases List.mem_cons.mp hc with rfl | hc
        · exact conflict himg hD hR hH hN hr
        · exact ih cs cs' h c hc
      · simp at h

theorem cliqueOK_sound {hyp : List (ℕ × ℕ)} (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hH : Good μ hyp) (hN : Apart μ neq) :
    ∀ (K : List ℕ) (cs : List (List CStep)), cliqueOK H hyp neq K cs = true →
      K.Pairwise (fun a b => col a ≠ col b) := by
  intro K
  induction K with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a K ih =>
    intro cs h
    simp only [cliqueOK] at h
    split at h
    · rename_i cs' hr
      exact List.Pairwise.cons (rowOK_sound himg hD hR hH hN a K cs cs' hr) (ih cs' h)
    · simp at h

theorem onTable_image (himg : ∀ r ∈ H, img μ col r ∈ T) {x : ℕ} (hx : onTable H x = true) :
    col x ∈ symbols T := by
  simp only [onTable, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hx
  obtain ⟨r, hr, h⟩ := hx
  simp only [symbols, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨img μ col r, himg r hr, ?_⟩
  rcases h with h | h
  · exact Or.inl (by simp [img, h])
  · exact Or.inr (by simp [img, h])

/-- **The lower bound, on the symbols that occur.** If the certificate check passes, every deterministic and
    reversible table `T` that contains the image of `H` under a state map `μ` and a node colouring `col`, where
    `μ` satisfies the equalities `hyp` and the inequalities `neq`, has at least `K.length` distinct symbols
    among those read or written by its quintuples (the blank is not counted unless it occurs). -/
theorem lowerBound_used {hyp : List (ℕ × ℕ)} {K : List ℕ} {cs : List (List CStep)}
    (hc : check H hyp neq K cs = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hH : Good μ hyp) (hN : Apart μ neq) :
    K.length ≤ (symbols T).dedup.length := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
  have hn : (K.map col).Nodup :=
    List.pairwise_map.mpr (cliqueOK_sound himg hD hR hH hN K cs hc.2)
  have hsub : K.map col ⊆ (symbols T).dedup := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact List.mem_dedup.mpr (onTable_image himg (hc.1 a ha))
  simpa using (hn.subperm hsub).length_le

/-- **The lower bound** in the count `Spec.NSyms` (the symbols that occur, and the blank). -/
theorem lowerBound {hyp : List (ℕ × ℕ)} {K : List ℕ} {cs : List (List CStep)}
    (hc : check H hyp neq K cs = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hH : Good μ hyp) (hN : Apart μ neq) : K.length ≤ NSyms T :=
  (lowerBound_used hc himg hD hR hH hN).trans (used_le_NSyms T)

end

/-! ### Merging two states: one certificate per pair of states -/

/-- A certificate for the state pair `a`, `b` (hypothesis `μ a = μ b`, the pairs of `neq` assumed apart):
    with `K = []` and one list of steps a refutation, else a clique. -/
structure PCert where
  a : ℕ
  b : ℕ
  neq : List (ℕ × ℕ)
  K : List ℕ
  cs : List (List CStep)

/-- The certificate shows: no child, or at least `M` symbols. -/
def PCert.ok (H : List Quint) (M : ℕ) (c : PCert) : Bool :=
  match c.K, c.cs with
  | [], [ss] => refute H [(c.a, c.b)] c.neq ss
  | K, cs => decide (M ≤ K.length) && check H [(c.a, c.b)] c.neq K cs

/-- Some certificate of `cs` is about the pair `p` (in either order). -/
def covers (cs : List PCert) (p : ℕ × ℕ) : Bool :=
  cs.any fun d => (d.a, d.b) == p || (d.b, d.a) == p

/-- `f` on all pairs (earlier, later) of a list. -/
def allPairs (f : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => true
  | a :: S => S.all (f a) && allPairs f S

/-- **The merge check**: the certificates `c₁` assume nothing apart; the certificates `c₂` assume apart
    only pairs that `c₁` covers; every pair of states of `S` is covered. -/
def mergeOK (H : List Quint) (S : List ℕ) (M : ℕ) (c₁ c₂ : List PCert) : Bool :=
  c₁.all (fun c => c.neq.isEmpty && c.ok H M) &&
  c₂.all (fun c => c.ok H M && c.neq.all (covers c₁)) &&
  allPairs (fun a b => covers (c₁ ++ c₂) (a, b)) S

/-- Every state of `S` is the source of some row of `H`. -/
def srcOK (H : List Quint) (S : List ℕ) : Bool := S.all fun q => H.any fun r => r.p == q

section
variable {H : List Quint} {μ col : ℕ → ℕ} {T : List Quint}

theorem PCert.ok_sound {M : ℕ} {c : PCert} (h : c.ok H M = true)
    (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (hab : μ c.a = μ c.b) (hN : Apart μ c.neq) : M ≤ (symbols T).dedup.length := by
  have hH : Good μ [(c.a, c.b)] := Good.cons hab (Good.nil μ)
  unfold PCert.ok at h
  split at h
  · exact (refute_sound h himg hD hR hH hN).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.trans (lowerBound_used h.2 himg hD hR hH hN)

theorem covers_sound {cs : List PCert} (hcs : ∀ d ∈ cs, μ d.a ≠ μ d.b) {p : ℕ × ℕ}
    (h : covers cs p = true) : μ p.1 ≠ μ p.2 := by
  simp only [covers, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨d, hd, h | h⟩ := h
  · rw [← h]; exact hcs d hd
  · rw [← h]; exact fun e => hcs d hd e.symm

theorem allPairs_sound {f : ℕ → ℕ → Bool} {R : ℕ → ℕ → Prop} (hf : ∀ a b, f a b = true → R a b) :
    ∀ S : List ℕ, allPairs f S = true → S.Pairwise R := by
  intro S
  induction S with
  | nil => intro _; exact List.Pairwise.nil
  | cons a S ih =>
    intro h
    simp only [allPairs, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun b hb => hf a b (h.1 b hb)) (ih h.2)

/-- With fewer than `M` symbols occurring, `μ` is injective on `S`. -/
theorem merge_apart {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert} (hm : mergeOK H S M c₁ c₂ = true)
    (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (hlt : (symbols T).dedup.length < M) : S.Pairwise (fun a b => μ a ≠ μ b) := by
  simp only [mergeOK, Bool.and_eq_true, List.all_eq_true] at hm
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hm
  have a₁ : ∀ d ∈ c₁, μ d.a ≠ μ d.b := by
    intro d hd hab
    have hd' := h₁ d hd
    have hN : Apart μ d.neq := by
      rw [List.isEmpty_iff.mp hd'.1]; exact Apart.nil μ
    exact absurd (PCert.ok_sound hd'.2 himg hD hR hab hN) (Nat.not_le.mpr hlt)
  have a₂ : ∀ d ∈ c₂, μ d.a ≠ μ d.b := by
    intro d hd hab
    have hd' := h₂ d hd
    have hN : Apart μ d.neq := fun a b hab' => covers_sound a₁ (hd'.2 (a, b) hab')
    exact absurd (PCert.ok_sound hd'.1 himg hD hR hab hN) (Nat.not_le.mpr hlt)
  have a₁₂ : ∀ d ∈ c₁ ++ c₂, μ d.a ≠ μ d.b := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact a₁ d hd
    · exact a₂ d hd
  exact allPairs_sound (fun a b h => covers_sound (p := (a, b)) a₁₂ h) S h₃

/-- **Merging costs symbols.** If two different states of `S` have the same image under `μ`, at least `M`
    symbols occur in the child. -/
theorem merge_bound_of_eq_used {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hm : mergeOK H S M c₁ c₂ = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hab : μ a = μ b) :
    M ≤ (symbols T).dedup.length := by
  by_contra hlt
  have hp := merge_apart hm himg hD hR (Nat.not_le.mp hlt)
  have hnd : (S.map μ).Nodup := List.pairwise_map.mpr hp
  exact hne (List.inj_on_of_nodup_map hnd ha hb hab)

theorem merge_bound_of_eq {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hm : mergeOK H S M c₁ c₂ = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hab : μ a = μ b) :
    M ≤ NSyms T :=
  (merge_bound_of_eq_used hm himg hD hR ha hb hne hab).trans (used_le_NSyms T)

/-- **Fewer states cost symbols.** If every state of `S` is a source in `H` and the child has fewer states
    (`Spec.NStates`: the states that have a quintuple) than `S` has elements, at least `M` symbols occur in the
    child. -/
theorem merge_bound_used {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert} (hm : mergeOK H S M c₁ c₂ = true)
    (hs : srcOK H S = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hn : NStates T < S.length) : M ≤ (symbols T).dedup.length := by
  by_contra hlt
  have hp := merge_apart hm himg hD hR (Nat.not_le.mp hlt)
  have hnd : (S.map μ).Nodup := List.pairwise_map.mpr hp
  have hsub : S.map μ ⊆ (T.map Quint.p).dedup := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    simp only [srcOK, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hs
    obtain ⟨r, hr, hrq⟩ := hs q hq
    exact List.mem_dedup.mpr (List.mem_map.mpr ⟨img μ col r, himg r hr, by simp [img, hrq]⟩)
  have hle := (hnd.subperm hsub).length_le
  simp only [List.length_map] at hle
  exact absurd hle (Nat.not_le.mpr hn)

theorem merge_bound {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert} (hm : mergeOK H S M c₁ c₂ = true)
    (hs : srcOK H S = true) (himg : ∀ r ∈ H, img μ col r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (hn : NStates T < S.length) : M ≤ NSyms T :=
  (merge_bound_used hm hs himg hD hR hn).trans (used_le_NSyms T)

end

/-! ### Sanity checks of the checker on a toy table (`decide` on the kernel) -/

section Examples

/-- Rows (state, read node, written node, direction, next state).
    Rows 0, 1: state 0 reads the nodes 1, 2, writes the nodes 3, 4 and goes right to the states 0, 1.
    Rows 2, 3: the states 1, 0 read the nodes 3, 4 and move left, right.
    Row 4 enters the state 0 moving left (rows 0, 1 enter the states 0, 1 moving right). -/
private def toy : List Quint :=
  [⟨0, 1, 3, .R, 0⟩, ⟨0, 2, 4, .R, 1⟩, ⟨1, 3, 5, .L, 2⟩, ⟨0, 4, 6, .R, 2⟩, ⟨3, 5, 7, .L, 0⟩]

/-- A certificate that passes: colouring 1 and 2 alike forces `μ 0 = μ 1` (det 0 1) and `col 3 = col 4`;
    then rows 2, 3 read alike in `μ`-equal states (det 2 3) and move differently: a clash. -/
example : run toy [] [(1, 2)] [] [.det 0 1, .det 2 3] = true := by decide +kernel
/-- The same certificate with its first step broken (wrong row): rejected. -/
example : run toy [] [(1, 2)] [] [.det 0 2, .det 2 3] = false := by decide +kernel
/-- The same certificate with its last step removed: no clash is reached. -/
example : run toy [] [(1, 2)] [] [.det 0 1] = false := by decide +kernel
/-- The empty certificate never reaches a clash. -/
example : run toy [] [(1, 2)] [] [] = false := by decide +kernel
/-- A new state fact that hits `neq` is a clash: `det 0 1` derives `μ 0 = μ 1`. -/
example : run toy [(0, 1)] [(1, 2)] [] [.det 0 1] = true := by decide +kernel
example : run toy [(1, 0)] [(1, 2)] [] [.det 0 1] = true := by decide +kernel
/-- A `neq` about another pair is not hit. -/
example : run toy [(0, 2)] [(1, 2)] [] [.det 0 1] = false := by decide +kernel
/-- A transitivity step on states that hits `neq`. -/
example : run toy [(0, 2)] [] [(0, 1), (1, 2)] [.ts 0 1 2] = true := by decide +kernel
/-- A transitivity step whose premises are not known is rejected. -/
example : run toy [(0, 2)] [] [(0, 1)] [.ts 0 1 2] = false := by decide +kernel
/-- `dir`: the states 0 (entered by row 4 moving left) and 1 (entered by row 1 moving right) cannot be
    merged. -/
example : refute toy [(0, 1)] [] [.dir 4 1] = true := by decide +kernel
/-- `dir` on two rows that move the same way is not a valid step (rows 0 and 1 both move right). -/
example : refute toy [(0, 1)] [] [.dir 0 1] = false := by decide +kernel
/-- `dir` without the state fact is not a valid step. -/
example : refute toy [] [] [.dir 4 1] = false := by decide +kernel
/-- A row index out of range is rejected. -/
example : refute toy [(0, 1)] [] [.dir 4 9] = false := by decide +kernel
/-- `rev`: rows 0 and 4 enter state 0 from different directions; with the written nodes 3, 7 coloured alike
    this is a clash. -/
example : run toy [] [(3, 7)] [] [.rev 0 4] = true := by decide +kernel
/-- The clique check: every pair needs its certificate. -/
example : check toy [] [] [1, 2] [[.det 0 1, .det 2 3]] = true := by decide +kernel
example : check toy [] [] [1, 2, 3] [[.det 0 1, .det 2 3]] = false := by decide +kernel
/-- A certificate too many is rejected. -/
example : check toy [] [] [1, 2] [[.det 0 1, .det 2 3], []] = false := by decide +kernel
/-- A node that occurs in no row is rejected. -/
example : check toy [] [] [1, 9] [[.det 0 1, .det 2 3]] = false := by decide +kernel
/-- The merge check on the states 0, 1: one refutation covers the only pair. -/
example : mergeOK toy [0, 1] 5 [⟨0, 1, [], [], [[.dir 4 1]]⟩] [] = true := by decide +kernel
/-- An uncovered pair is rejected. -/
example : mergeOK toy [0, 1, 2] 5 [⟨0, 1, [], [], [[.dir 4 1]]⟩] [] = false := by decide +kernel
/-- A first-stage certificate may not assume pairs apart. -/
example : mergeOK toy [0, 1] 5 [⟨0, 1, [(0, 2)], [], [[.dir 4 1]]⟩] [] = false := by decide +kernel
/-- A second-stage certificate may assume apart only pairs covered by the first stage. -/
example : mergeOK toy [0, 1] 5 [] [⟨0, 1, [(0, 2)], [], [[.dir 4 1]]⟩] = false := by decide +kernel
/-- A clique smaller than the claimed bound is rejected. -/
example : mergeOK toy [0, 1] 5 [⟨0, 1, [], [1, 2], [[.det 0 1, .det 2 3]]⟩] [] = false := by
  decide +kernel
example : srcOK toy [0, 1, 3] = true := by decide +kernel
example : srcOK toy [0, 4] = false := by decide +kernel

end Examples

end URTM.Univ.LockstepMin
