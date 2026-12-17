/-
  **A lower bound on the number of symbols of a symbol merge, from a clique of conflicts** (T30, 2026-11-09).

  Setting (`LeanUniv/SymMerge.lean`): a table `B` and a symbol map `g : ℕ → ℕ`; the merged table is
  `mapQ g B` (states, directions and target states unchanged). Two quintuples of `B` that become equal under
  `g` are allowed (the list then has repeated entries, `SymMergeDedup`), so the merges considered here are the
  *relaxed* ones of results/symmerge-relaxed-2026-10-29; the merges without repeated quintuples are a special
  case.

  A **conflict** of two symbols `a`, `b` of `B`: every `g` with `g a = g b` makes the merged table fail
  `Spec.Deterministic` or `Spec.Reversible`. A conflict is often not visible on one pair of quintuples: merging
  `a` and `b` forces two quintuples to coincide (same source state and merged read symbols, or same target
  and merged written symbols), which forces their written (read) symbols to merge, and so on, until two
  quintuples with different states or directions are forced to coincide. A **certificate** (`CStep`) lists
  that chain: each step names two quintuples of `B` by position, or chains two facts by transitivity.

  * `run_sound`: a certificate that `run` accepts is a conflict.
  * `lowerBound`: if `check B K cs` (every pair of `K` has an accepted certificate, and every element of `K`
    is a symbol of `B`), then **every** deterministic and reversible table `T` that contains the image
    `mapR g r` of every quintuple `r` of `B`, for **any** `g`, has `Spec.NSyms T ≥ K.length`.
    In particular `mapQ g B` and its `dedup` (`lowerBound_mapQ`).
  * `lowerBound_range`: the same with the image of `K` inside `{0, …, k-1}` (`K.length ≤ k`).
  The certificate is checked by `decide +kernel` on `check` (a `Bool`).

  Scope: the bound is about the merges of the one given table `B`. It says nothing about other block
  conversions of the same machine, about merging states, or about URTMs in general. The argument is that of
  `DotClique629.minimum29` (dot, 2026-11-04; the (6,29) table), made general and certificate-driven.
-/
import LeanUniv.SymMerge

namespace URTM.Univ.SymMergeMin
open URTM URTM.Spec URTM.Univ.SymMerge

/-! ### Certificates -/

/-- One step of a conflict certificate. Positions `i`, `j` index the table `B`. -/
inductive CStep where
  /-- from `a ~ b` and `b ~ c`, derive `a ~ c` -/
  | trans (a b c : ℕ)
  /-- quintuples `i`, `j` with the same source state and merged read symbols must coincide -/
  | det (i j : ℕ)
  /-- quintuples `i`, `j` with the same target and merged written symbols must coincide -/
  | rev (i j : ℕ)

/-- `x ~ y` is known: equal, or a fact in either order. -/
def holds (F : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  x == y || F.contains (x, y) || F.contains (y, x)

/-- Outcome of one step: a new fact, a clash (contradiction), or a step that does not apply. -/
inductive Res where
  | fact (x y : ℕ)
  | clash
  | bad

def stepRes (B : List Quint) (F : List (ℕ × ℕ)) : CStep → Res
  | .trans a b c => if holds F a b && holds F b c then .fact a c else .bad
  | .det i j =>
    match B[i]?, B[j]? with
    | some r₁, some r₂ =>
      if r₁.p == r₂.p && holds F r₁.s r₂.s then
        (if r₁.d == r₂.d && r₁.q == r₂.q then .fact r₁.t r₂.t else .clash)
      else .bad
    | _, _ => .bad
  | .rev i j =>
    match B[i]?, B[j]? with
    | some r₁, some r₂ =>
      if r₁.q == r₂.q && holds F r₁.t r₂.t then
        (if r₁.p == r₂.p && r₁.d == r₂.d then .fact r₁.s r₂.s else .clash)
      else .bad
    | _, _ => .bad

/-- Run the steps from the facts `F`; `true` iff a clash is reached. -/
def run (B : List Quint) : List (ℕ × ℕ) → List CStep → Bool
  | _, [] => false
  | F, s :: ss =>
    match stepRes B F s with
    | .fact x y => run B ((x, y) :: F) ss
    | .clash => true
    | .bad => false

/-- `a` conflicts with each element of `K`, the certificates taken in order; returns the rest. -/
def rowOK (B : List Quint) (a : ℕ) : List ℕ → List (List CStep) → Option (List (List CStep))
  | [], cs => some cs
  | _ :: _, [] => none
  | b :: K, ss :: cs => if run B [(a, b)] ss then rowOK B a K cs else none

/-- Every pair of `K` (earlier, later) conflicts; certificates row by row. -/
def cliqueOK (B : List Quint) : List ℕ → List (List CStep) → Bool
  | [], _ => true
  | a :: K, cs =>
    match rowOK B a K cs with
    | some cs' => cliqueOK B K cs'
    | none => false

/-- **The certificate check**: the elements of `K` are symbols of `B` and pairwise conflict. -/
def check (B : List Quint) (K : List ℕ) (cs : List (List CStep)) : Bool :=
  K.all (fun a => (symbols B).contains a) && cliqueOK B K cs

/-! ### Soundness -/

section
variable {B : List Quint} {g : ℕ → ℕ} {T : List Quint}

/-- All facts hold for `g`. -/
def Good (g : ℕ → ℕ) (F : List (ℕ × ℕ)) : Prop := ∀ x y, (x, y) ∈ F → g x = g y

theorem holds_sound {F : List (ℕ × ℕ)} {x y : ℕ} (hF : Good g F) (h : holds F x y = true) :
    g x = g y := by
  simp only [holds, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (rfl | h) | h
  · rfl
  · exact hF _ _ h
  · exact (hF _ _ h).symm

theorem mapR_mem (hmem : ∀ r ∈ B, mapR g r ∈ T) {i : ℕ} {r : Quint} (h : B[i]? = some r) :
    mapR g r ∈ T :=
  hmem r (List.mem_of_getElem? h)

/-- One step keeps the facts true and never reaches a clash. -/
theorem stepRes_sound (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    {F : List (ℕ × ℕ)} (hF : Good g F) (s : CStep) :
    (∀ x y, stepRes B F s = .fact x y → g x = g y) ∧ stepRes B F s ≠ .clash := by
  cases s with
  | trans a b c =>
    simp only [stepRes]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      refine ⟨fun x y he => ?_, by simp⟩
      cases he
      exact (holds_sound hF h.1).trans (holds_sound hF h.2)
    · simp
  | det i j =>
    simp only [stepRes]
    split
    · rename_i r₁ r₂ h₁ h₂
      have m₁ := mapR_mem hmem h₁
      have m₂ := mapR_mem hmem h₂
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have he : mapR g r₁ = mapR g r₂ :=
          hD _ m₁ _ m₂ hc.1 (holds_sound hF hc.2)
        simp only [mapR, Quint.mk.injEq] at he
        split
        · refine ⟨fun x y hxy => ?_, by simp⟩
          cases hxy
          exact he.2.2.1
        · rename_i hn
          exact absurd (by simp [he.2.2.2.1, he.2.2.2.2]) hn
      · simp
    · simp
  | rev i j =>
    simp only [stepRes]
    split
    · rename_i r₁ r₂ h₁ h₂
      have m₁ := mapR_mem hmem h₁
      have m₂ := mapR_mem hmem h₂
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have he : mapR g r₁ = mapR g r₂ := by
          by_contra hne
          exact (hR _ m₁ _ m₂ hne hc.1).2 (holds_sound hF hc.2)
        simp only [mapR, Quint.mk.injEq] at he
        split
        · refine ⟨fun x y hxy => ?_, by simp⟩
          cases hxy
          exact he.2.1
        · rename_i hn
          exact absurd (by simp [he.1, he.2.2.2.1]) hn
      · simp
    · simp

/-- **A certificate that `run` accepts is a contradiction** for every `g` and every deterministic,
    reversible `T` containing the image of `B`. -/
theorem run_sound (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T) :
    ∀ (ss : List CStep) (F : List (ℕ × ℕ)), Good g F → run B F ss = true → False := by
  intro ss
  induction ss with
  | nil => intro F _ h; simp [run] at h
  | cons s ss ih =>
    intro F hF h
    have hs := stepRes_sound hmem hD hR hF s
    simp only [run] at h
    split at h
    · rename_i x y hxy
      refine ih _ ?_ h
      intro u v huv
      rcases List.mem_cons.mp huv with he | he
      · cases he
        exact hs.1 _ _ hxy
      · exact hF _ _ he
    · rename_i hc
      exact hs.2 hc
    · simp at h

theorem conflict (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    {a b : ℕ} {ss : List CStep} (h : run B [(a, b)] ss = true) : g a ≠ g b := by
  intro hab
  refine run_sound hmem hD hR ss [(a, b)] ?_ h
  intro x y hxy
  simp only [List.mem_singleton, Prod.mk.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  exact hab

theorem rowOK_sound (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    (a : ℕ) : ∀ (K : List ℕ) (cs : List (List CStep)) (cs' : List (List CStep)),
      rowOK B a K cs = some cs' → ∀ b ∈ K, g a ≠ g b := by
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
        · exact conflict hmem hD hR hr
        · exact ih cs cs' h c hc
      · simp at h

theorem cliqueOK_sound (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T) :
    ∀ (K : List ℕ) (cs : List (List CStep)), cliqueOK B K cs = true →
      K.Pairwise (fun a b => g a ≠ g b) := by
  intro K
  induction K with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons a K ih =>
    intro cs h
    simp only [cliqueOK] at h
    split at h
    · rename_i cs' hr
      exact List.Pairwise.cons (rowOK_sound hmem hD hR a K cs cs' hr) (ih cs' h)
    · simp at h

/-- The images of the symbols of `K` under `g` are pairwise distinct. -/
theorem nodup_map (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T) (hR : Reversible T)
    {K : List ℕ} {cs : List (List CStep)} (hc : check B K cs = true) : (K.map g).Nodup := by
  simp only [check, Bool.and_eq_true] at hc
  exact List.pairwise_map.mpr (cliqueOK_sound hmem hD hR K cs hc.2)

theorem symbols_image (hmem : ∀ r ∈ B, mapR g r ∈ T) {a : ℕ} (ha : a ∈ symbols B) :
    g a ∈ symbols T := by
  simp only [symbols, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  obtain ⟨r, hr, h | h⟩ := ha
  · exact ⟨mapR g r, hmem r hr, Or.inl (by simp [mapR, h])⟩
  · exact ⟨mapR g r, hmem r hr, Or.inr (by simp [mapR, h])⟩

/-- **The lower bound.** If the certificate check passes, every deterministic and reversible table `T` that
    contains the image `mapR g r` of every quintuple `r` of `B` (for any symbol map `g`) has at least
    `K.length` symbols in the sense of `Spec.NSyms`. -/
theorem lowerBound {K : List ℕ} {cs : List (List CStep)} (hc : check B K cs = true)
    (g : ℕ → ℕ) (T : List Quint) (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) : K.length ≤ NSyms T := by
  have hn := nodup_map hmem hD hR hc
  have hK : ∀ a ∈ K, a ∈ symbols B := by
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hc
    exact hc.1
  have hsub : K.map g ⊆ (0 :: symbols T).dedup := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (symbols_image hmem (hK a ha)))
  have := (hn.subperm hsub).length_le
  simpa [NSyms] using this

/-- The merged table itself (`mapQ g B`) and any list with the same members (e.g. its `dedup`). -/
theorem lowerBound_mapQ {K : List ℕ} {cs : List (List CStep)} (hc : check B K cs = true)
    (g : ℕ → ℕ) (T : List Quint) (hT : ∀ r, r ∈ T ↔ r ∈ mapQ g B) (hD : Deterministic T)
    (hR : Reversible T) : K.length ≤ NSyms T :=
  lowerBound hc g T (fun r hr => (hT _).mpr (mem_mapQ.mpr ⟨r, hr, rfl⟩)) hD hR

/-- The colour-range form (as `DotClique629.lowerBound29`): if the symbols of `K` are sent into
    `{0, …, k-1}`, then `K.length ≤ k`. -/
theorem lowerBound_range {K : List ℕ} {cs : List (List CStep)} (hc : check B K cs = true)
    (g : ℕ → ℕ) (T : List Quint) (hmem : ∀ r ∈ B, mapR g r ∈ T) (hD : Deterministic T)
    (hR : Reversible T) (k : ℕ) (hk : ∀ a ∈ K, g a < k) : K.length ≤ k := by
  have hn := nodup_map hmem hD hR hc
  have hsub : K.map g ⊆ List.range k := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (hk a ha)
  simpa using (hn.subperm hsub).length_le

end

/-! ### Sanity checks of the checker on a toy table (`decide` on the kernel) -/

section Examples

/-- Two quintuples from state 0 that differ in the target: merging their read symbols 1, 2 is a
    conflict in one step. -/
private def toy : List Quint := [⟨0, 1, 1, .R, 0⟩, ⟨0, 2, 2, .R, 1⟩, ⟨1, 3, 3, .L, 0⟩]

example : run toy [(1, 2)] [.det 0 1] = true := by decide +kernel
/-- A step about the wrong pair does not count. -/
example : run toy [(1, 3)] [.det 0 1] = false := by decide +kernel
/-- No certificate: the empty list never reaches a clash. -/
example : run toy [(1, 2)] [] = false := by decide +kernel
example : check toy [1, 2] [[.det 0 1]] = true := by decide +kernel
/-- The certificate list must cover every pair. -/
example : check toy [1, 2, 3] [[.det 0 1]] = false := by decide +kernel
/-- A symbol that the table does not use is rejected. -/
example : check toy [1, 9] [[.det 0 1]] = false := by decide +kernel

end Examples

end URTM.Univ.SymMergeMin
