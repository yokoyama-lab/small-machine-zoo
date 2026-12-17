/-
  **Checking that a given table is a lockstep child** (T36, 2026-11-11).

  `lockRun P T μ xs ys n a b` runs the parent `P` (tape `xs`) and the child `T` (tape `ys`) side by side on
  explicit tapes for `n` steps and checks that after each step the child's state is `μ` of the parent's state
  and the heads are at the same position. It accepts when the parent halts (no quintuple applies). A step to
  the left of cell 0 is rejected; a step to the right of the last cell is taken, and the check rejects only if
  a further step would have to read outside the list (then nothing is known about the true run).
  `lockstep_of_lockRun`: if the check passes from the start, the parent is deterministic, the child's tape is
  the parent's tape recoloured by `c` and `c 0 = 0`, then `Lockstep P T μ c (idOf st pos xs) N`.

  This is used to show that the hypotheses of the lower bounds of `FinalLockstepMin` are satisfied by a known
  smaller machine (the bounds are attained), not for the lower bounds themselves.
-/
import LeanUniv.LockstepBridge

namespace URTM.Univ.LockstepRun
open URTM URTM.Spec URTM.Univ.LockstepBridge

/-- The parent has halted at `a`: the head is on a cell of the list and no quintuple applies. -/
def haltedAt (P : List Quint) (a : LConf) : Bool :=
  match a.cells[a.pos]? with
  | some (s, _) => (P.find? (fun r => r.p == a.st && r.s == s)).isNone
  | none => false

/-- Parent and child side by side for `n` steps. -/
def lockRun (P T : List Quint) (μ : ℕ → ℕ) (xs ys : List ℕ) : ℕ → LConf → LConf → Bool
  | 0, _, _ => true
  | n + 1, a, b =>
    match lstep P xs a with
    | none => haltedAt P a
    | some (a', _) =>
      match lstep T ys b with
      | none => false
      | some (b', _) => b'.st == μ a'.st && b'.pos == a'.pos && lockRun P T μ xs ys n a' b'

theorem stepN_at {T : List Quint} :
    ∀ (m : ℕ) {k : ℕ} {x y : ID}, StepN T m x y → k < m → ∃ w w', StepN T k x w ∧ Step T w w'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, k, _, _, ⟨u, hu, hs⟩, h => by
    by_cases hk : k = m
    · subst hk
      exact ⟨u, _, hu, hs⟩
    · exact stepN_at m hu (by omega)

theorem haltedAt_sound {P : List Quint} {a : LConf} (h : haltedAt P a = true) {w : ID} :
    ¬ Step P a.id w := by
  rintro ⟨r, hr, happ, -⟩
  unfold haltedAt at h
  split at h
  · rename_i s hh hc
    have hcell : cellAt a.cells (a.pos : ℤ) = (s, hh) := by
      rw [cellAt_natCast, List.getD_eq_getElem?_getD, hc]
      rfl
    have hn := List.find?_eq_none.mp (Option.isNone_iff_eq_none.mp h) r hr
    have h1 : r.p = a.st := happ.1
    have h2 : r.s = s := by
      have := happ.2
      simp only [LConf.id, hcell] at this
      exact this
    simp [h1, h2] at hn
  · simp at h

theorem lockRun_sound {P T : List Quint} {μ : ℕ → ℕ} {xs ys : List ℕ} (hD : Deterministic P)
    {x₀ z₀ : ID} :
    ∀ (n k : ℕ) (a b : LConf), lockRun P T μ xs ys n a b = true → StepN P k x₀ a.id →
      StepN T k z₀ b.id → b.st = μ a.st → b.pos = a.pos →
      ∀ m, k ≤ m → m ≤ k + n → ∀ y, StepN P m x₀ y →
        ∃ z, StepN T m z₀ z ∧ z.st = μ y.st ∧ z.pos = y.pos := by
  intro n
  induction n with
  | zero =>
    intro k a b _ hP hT hst hpos m hkm hmk y hy
    have hm : m = k := by omega
    subst hm
    have hya : y = a.id := stepN_unique hD _ hy hP
    subst hya
    exact ⟨b.id, hT, hst, by simp [LConf.id, hpos]⟩
  | succ n ih =>
    intro k a b h hP hT hst hpos m hkm hmk y hy
    by_cases hm : m = k
    · subst hm
      have hya : y = a.id := stepN_unique hD _ hy hP
      subst hya
      exact ⟨b.id, hT, hst, by simp [LConf.id, hpos]⟩
    · simp only [lockRun] at h
      split at h
      · -- the parent has halted: there is no run of more than `k` steps
        obtain ⟨w, w', hw, hs⟩ := stepN_at m hy (show k < m by omega)
        have hwa : w = a.id := stepN_unique hD _ hw hP
        subst hwa
        exact absurd hs (haltedAt_sound h)
      · rename_i a' ra ha
        split at h
        · simp at h
        · rename_i b' rb hb
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨r, hr, happ, hid, -, -⟩ := lstep_spec ha
          obtain ⟨r', hr', happ', hid', -, -⟩ := lstep_spec hb
          exact ih (k + 1) a' b' h.2 ⟨a.id, hP, r, hr, happ, hid⟩ ⟨b.id, hT, r', hr', happ', hid'⟩
            h.1.1 h.1.2 m (by omega) (by omega) y hy

theorem tapeOf_map (c : ℕ → ℕ) (hc : c 0 = 0) (xs : List ℕ) (i : ℤ) :
    tapeOf (xs.map c) i = c (tapeOf xs i) := by
  simp only [tapeOf]
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i.toNat]? <;> simp [hc]
  · exact hc.symm

/-- **A table that passes `lockRun` is a lockstep child** (for a deterministic parent, a recolouring `c` that
    keeps the blank, on the input `idOf st pos xs`). -/
theorem lockstep_of_lockRun {P T : List Quint} {μ c : ℕ → ℕ} {st pos N : ℕ} {xs : List ℕ}
    (hD : Deterministic P) (hc : c 0 = 0)
    (h : lockRun P T μ xs (xs.map c) N (start st pos xs) (start (μ st) pos (xs.map c)) = true) :
    Lockstep P T μ c (idOf st pos xs) N := by
  intro k hk y hy
  have hz : (start (μ st) pos (xs.map c)).id = recolor μ c (idOf st pos xs) := by
    rw [start_id]
    simp only [idOf, recolor, ID.mk.injEq]
    exact ⟨trivial, trivial, funext fun i => tapeOf_map c hc xs i⟩
  refine lockRun_sound hD N 0 (start st pos xs) (start (μ st) pos (xs.map c)) h ?_ ?_ rfl rfl k
    (Nat.zero_le _) (by omega) y hy
  · exact (start_id st pos xs).symm
  · exact hz.symm

/-! ### Sanity checks on a toy machine (`decide` on the kernel) -/

section Examples

/-- Parent: state 0 moves right over 1s, state 1 over 2s; a 2 switches 0 to 1 and a 1 switches back. -/
private def toyP : List Quint :=
  [⟨0, 1, 1, .R, 0⟩, ⟨0, 2, 2, .R, 1⟩, ⟨1, 2, 2, .R, 1⟩, ⟨1, 1, 1, .R, 0⟩]
/-- Child: the two states merged into state 0. -/
private def toyT : List Quint := [⟨0, 1, 1, .R, 0⟩, ⟨0, 2, 2, .R, 0⟩]

/-- The merged machine follows the parent until the parent halts on the blank. -/
example : lockRun toyP toyT (fun _ => 0) [1, 2, 2, 1, 0] [1, 2, 2, 1, 0] 10 (start 0 0 [1, 2, 2, 1, 0])
    (start 0 0 [1, 2, 2, 1, 0]) = true := by decide +kernel
/-- With the identity state map the child does not follow. -/
example : lockRun toyP toyT id [1, 2, 2, 1, 0] [1, 2, 2, 1, 0] 10 (start 0 0 [1, 2, 2, 1, 0])
    (start 0 0 [1, 2, 2, 1, 0]) = false := by decide +kernel
/-- A child that moves the other way does not follow. -/
example : lockRun toyP [⟨0, 1, 1, .L, 0⟩, ⟨0, 2, 2, .R, 0⟩] (fun _ => 0) [1, 2, 2, 1, 0] [1, 2, 2, 1, 0] 10
    (start 0 1 [1, 2, 2, 1, 0]) (start 0 1 [1, 2, 2, 1, 0]) = false := by decide +kernel
/-- If a step would have to read outside the list (no blank written out at the end), the check rejects:
    nothing is known. -/
example : lockRun toyP toyT (fun _ => 0) [1, 2, 2, 1] [1, 2, 2, 1] 10 (start 0 0 [1, 2, 2, 1])
    (start 0 0 [1, 2, 2, 1]) = false := by decide +kernel
/-- Four steps pass: the last one moves the head to cell 4, just right of the list, and nothing is read there. -/
example : lockRun toyP toyT (fun _ => 0) [1, 2, 2, 1] [1, 2, 2, 1] 4 (start 0 0 [1, 2, 2, 1])
    (start 0 0 [1, 2, 2, 1]) = true := by decide +kernel

end Examples

end URTM.Univ.LockstepRun
