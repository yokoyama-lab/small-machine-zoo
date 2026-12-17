/-
  **Lockstep children and the bridge to the history table** (T36, 2026-11-11).

  `Lockstep P T μ c x N`: the child table `T` runs in lockstep with the parent table `P` on the input `x`
  for `N` steps, by a state map `μ` and a recolouring `c` of the tape. Started from `recolor μ c x` (state
  `μ x.st`, the same head position, every cell `s` of the tape, blank cells included, replaced by `c s`), for
  every `k ≤ N` and every ID `y` that `P` reaches from `x` in exactly `k` steps, `T` reaches in exactly `k`
  steps an ID with state `μ y.st` and the same head position as `y`.

  What the definition does not ask (each omission makes the family larger and the theorems stronger):
  * nothing about the child's tape after time 0 (no readback, no relation between the symbols);
  * nothing after the parent stops, and nothing beyond `N` steps (`Lockstep.mono`);
  * `c` is any function `ℕ → ℕ`; it may send the blank `0` anywhere;
  * `T` need not be deterministic or reversible here (the theorems assume that separately);
  * the number of states and symbols of `T` is not bounded.
  The parent itself is a lockstep child of itself (`lockstep_self`), so the hypothesis is satisfiable.

  **The bridge** (`image_of_lockstep`). The *history* of a cell is its initial symbol and the list of the
  parent states that have read it (newest first). A deterministic child writes into a cell a symbol that
  depends on the history alone: `colH T μ c s₀ h` (defined by recursion on `h` from the table `T`; no choice).
  So for every step of the parent's run (state `q`, cell history `h`, direction `d`, next state `g`) the
  child's table contains `⟨μ q, colH s₀ h, colH s₀ (q :: h), d, μ g⟩`.

  **The run that is checked** (`ltrace`, `realAll`). The parent is run on an explicit tape (a list, head at a
  natural position) with the histories carried along; `lstep_spec` shows each computed step is a step of
  `Spec.Step` on the ID `idOf st pos xs`. `realAll` checks, in one pass over the computed run, that every row
  of a history table `H` (with node histories `nodes`) is the history quintuple of the step at the stated
  time. The computed run can be shorter than the true run, in two ways that differ by side: a step that
  would move the head left of cell 0 is refused (the run stops before it, nothing is recorded); a step that
  moves the head right past the end of the list is recorded, and the run stops at the next read (the cell is
  not in the list). In both cases fewer rows can be justified; the check is one-sided.
-/
import LeanUniv.LockstepMin

namespace URTM.Univ.LockstepBridge
open URTM URTM.Spec URTM.Univ.LockstepMin

/-! ### Lockstep -/

/-- Exactly `k` steps of `T`. -/
def StepN (T : List Quint) : ℕ → ID → ID → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ m, StepN T k a m ∧ Step T m b

/-- The child's start: the state through `μ`, every cell of the tape through `c`, the same head position. -/
def recolor (μ c : ℕ → ℕ) (x : ID) : ID := ⟨μ x.st, x.pos, fun i => c (x.tape i)⟩

/-- **Lockstep**: `T` follows `P` on the input `x` for `N` steps, by the state map `μ` and the tape
    recolouring `c`: at each time `k ≤ N` that the parent reaches, the child's state is `μ` of the parent's
    state and the heads are at the same position. -/
def Lockstep (P T : List Quint) (μ c : ℕ → ℕ) (x : ID) (N : ℕ) : Prop :=
  ∀ k ≤ N, ∀ y, StepN P k x y →
    ∃ z, StepN T k (recolor μ c x) z ∧ z.st = μ y.st ∧ z.pos = y.pos

theorem Lockstep.mono {P T : List Quint} {μ c : ℕ → ℕ} {x : ID} {N N' : ℕ}
    (h : Lockstep P T μ c x N) (hN : N' ≤ N) : Lockstep P T μ c x N' :=
  fun k hk y hy => h k (hk.trans hN) y hy

/-- The parent follows itself (identity maps): the family is not empty. -/
theorem lockstep_self (P : List Quint) (x : ID) (N : ℕ) : Lockstep P P id id x N :=
  fun _ _ y hy => ⟨y, hy, rfl, rfl⟩

/-- **Lockstep composes**: a lockstep child (on the recoloured input) of a lockstep child of `P` is a
    lockstep child of `P`, by the composed state map and the composed recolouring. Nothing is assumed about
    the table in the middle. -/
theorem Lockstep.comp {P P' T : List Quint} {μ₁ c₁ μ₂ c₂ : ℕ → ℕ} {x : ID} {N : ℕ}
    (h₁ : Lockstep P P' μ₁ c₁ x N) (h₂ : Lockstep P' T μ₂ c₂ (recolor μ₁ c₁ x) N) :
    Lockstep P T (μ₂ ∘ μ₁) (c₂ ∘ c₁) x N := by
  intro k hk y hy
  obtain ⟨z₁, hz₁, hs₁, hp₁⟩ := h₁ k hk y hy
  obtain ⟨z₂, hz₂, hs₂, hp₂⟩ := h₂ k hk z₁ hz₁
  exact ⟨z₂, hz₂, by rw [hs₂, hs₁]; rfl, hp₂.trans hp₁⟩

theorem shift_inj {d d' : Dir} (h : shift d = shift d') : d = d' := by
  cases d <;> cases d' <;> simp [shift] at h <;> rfl

theorem step_unique {T : List Quint} (hD : Deterministic T) {a b b' : ID} (h : Step T a b)
    (h' : Step T a b') : b = b' := by
  obtain ⟨r, hr, ha, rfl⟩ := h
  obtain ⟨r', hr', ha', rfl⟩ := h'
  have : r = r' := hD r hr r' hr' (ha.1.trans ha'.1.symm) (ha.2.trans ha'.2.symm)
  rw [this]

theorem stepN_unique {T : List Quint} (hD : Deterministic T) :
    ∀ (k : ℕ) {a b b' : ID}, StepN T k a b → StepN T k a b' → b = b'
  | 0, _, _, _, h, h' => h.symm.trans h'
  | k + 1, _, _, _, ⟨m, hm, hs⟩, ⟨m', hm', hs'⟩ => by
    have hmm := stepN_unique hD k hm hm'
    subst hmm
    exact step_unique hD hs hs'

/-! ### The colour of a history -/

/-- The symbol a deterministic child `T` has in a cell with initial symbol `s₀` after the parent states `h`
    (newest first) have read it: initially `c s₀`; after a read in the parent state `q`, what the rule of `T`
    for `(μ q, the colour before)` writes. -/
def colH (T : List Quint) (μ c : ℕ → ℕ) (s₀ : ℕ) : List ℕ → ℕ
  | [] => c s₀
  | q :: h =>
    match T.find? (fun r => r.p == μ q && r.s == colH T μ c s₀ h) with
    | some r => r.t
    | none => 0

theorem colH_cons {T : List Quint} {μ c : ℕ → ℕ} {s₀ : ℕ} (hD : Deterministic T) {r : Quint}
    (hr : r ∈ T) {q : ℕ} {h : List ℕ} (hp : r.p = μ q) (hs : r.s = colH T μ c s₀ h) :
    colH T μ c s₀ (q :: h) = r.t := by
  rw [colH]
  split
  · rename_i r' hf
    have hm := List.mem_of_find?_eq_some hf
    have hp' := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp'
    have : r' = r := hD r' hm r hr (hp'.1.trans hp.symm) (hp'.2.trans hs.symm)
    rw [this]
  · rename_i hf
    have := List.find?_eq_none.mp hf r hr
    simp [hp, hs] at this

/-! ### The invariant of a lockstep run -/

/-- Histories of the cells: the initial symbol and the parent states that have read the cell. -/
structure Ann where
  ini : ℤ → ℕ
  hist : ℤ → List ℕ

/-- After a step of the parent from `x`: the head cell has been read once more, in the state `x.st`. -/
def Ann.next (A : Ann) (x : ID) : Ann :=
  ⟨A.ini, Function.update A.hist x.pos (x.st :: A.hist x.pos)⟩

/-- The child ID `z` matches the parent ID `x` with histories `A`: state `μ x.st`, the same head position,
    and every cell holds the colour of its history. -/
def Inv (T : List Quint) (μ c : ℕ → ℕ) (x : ID) (A : Ann) (z : ID) : Prop :=
  z.st = μ x.st ∧ z.pos = x.pos ∧ ∀ i, z.tape i = colH T μ c (A.ini i) (A.hist i)

/-- **One step of the bridge.** If the child matches the parent before a parent step by the rule `r`, and
    the child's next ID has state `μ r.q` and the parent's new head position, then the child's table
    contains the image of the history quintuple of this step, and the child matches the parent after it. -/
theorem inv_step {T : List Quint} {μ c : ℕ → ℕ} (hD : Deterministic T) {x : ID} {A : Ann}
    {z z' : ID} {r : Quint} (hinv : Inv T μ c x A z) (hz : Step T z z') (hst : z'.st = μ r.q)
    (hpos : z'.pos = x.pos + shift r.d) :
    Inv T μ c (apply r x) (A.next x) z' ∧
      (⟨μ x.st, colH T μ c (A.ini x.pos) (A.hist x.pos),
        colH T μ c (A.ini x.pos) (x.st :: A.hist x.pos), r.d, μ r.q⟩ : Quint) ∈ T := by
  obtain ⟨hs, hp, ht⟩ := hinv
  obtain ⟨r', hr', ha', rfl⟩ := hz
  have h1 : r'.p = μ x.st := ha'.1.trans hs
  have h2 : r'.s = colH T μ c (A.ini x.pos) (A.hist x.pos) := by rw [ha'.2, ht, hp]
  have h3 : r'.q = μ r.q := hst
  have h4 : r'.d = r.d := by
    apply shift_inj
    simp only [apply, hp] at hpos
    omega
  have h5 := colH_cons hD hr' h1 h2
  refine ⟨⟨hst, hpos, fun i => ?_⟩, ?_⟩
  · simp only [apply, Ann.next, hp]
    by_cases hi : i = x.pos
    · subst hi
      simp [h5]
    · simp [Function.update_of_ne hi, ht]
  · have he : r' = ⟨μ x.st, colH T μ c (A.ini x.pos) (A.hist x.pos),
        colH T μ c (A.ini x.pos) (x.st :: A.hist x.pos), r.d, μ r.q⟩ := by
      cases r'
      simp_all
    rw [← he]
    exact hr'

/-! ### The parent's run on an explicit tape, with histories -/

/-- The tape of a list: cell `i ≥ 0` holds `xs[i]`, every other cell is blank. -/
def tapeOf (xs : List ℕ) (i : ℤ) : ℕ := if 0 ≤ i then xs.getD i.toNat 0 else 0

/-- The ID with state `st`, head at `pos`, tape `xs` from cell 0 on. -/
def idOf (st pos : ℕ) (xs : List ℕ) : ID := ⟨st, pos, tapeOf xs⟩

theorem tapeOf_append_zeros (xs : List ℕ) (k : ℕ) :
    tapeOf (xs ++ List.replicate k 0) = tapeOf xs := by
  funext i
  simp only [tapeOf]
  split
  · simp only [List.getD_eq_getElem?_getD]
    by_cases h : i.toNat < xs.length
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt h),
        List.getElem?_eq_none (Nat.le_of_not_lt h), List.getElem?_replicate]
      split <;> rfl
  · rfl

/-- Blank cells written out at the right end do not change the ID. -/
theorem idOf_append_zeros (st pos : ℕ) (xs : List ℕ) (k : ℕ) :
    idOf st pos (xs ++ List.replicate k 0) = idOf st pos xs := by
  simp only [idOf, tapeOf_append_zeros]

/-- A configuration of the run: state, head position, and for each cell its symbol and the parent states
    that have read it (newest first). -/
structure LConf where
  st : ℕ
  pos : ℕ
  cells : List (ℕ × List ℕ)

/-- The history quintuple of one step: state, initial symbol and history of the cell read, direction, next
    state. -/
structure HRec where
  q : ℕ
  ini : ℕ
  hist : List ℕ
  d : Dir
  g : ℕ

def cellAt (cells : List (ℕ × List ℕ)) (i : ℤ) : ℕ × List ℕ :=
  if 0 ≤ i then cells.getD i.toNat (0, []) else (0, [])

def LConf.id (a : LConf) : ID := ⟨a.st, a.pos, fun i => (cellAt a.cells i).1⟩

def LConf.ann (xs : List ℕ) (a : LConf) : Ann := ⟨tapeOf xs, fun i => (cellAt a.cells i).2⟩

def move : Dir → ℕ → Option ℕ
  | .L, 0 => none
  | .L, n + 1 => some n
  | .Z, n => some n
  | .R, n => some (n + 1)

/-- One step of `P` on the explicit tape (`xs` is the initial tape). `none` if the head is on no cell of the
    list (it has moved right past the end), or no rule applies, or the rule would move the head left of
    cell 0. A step that moves the head right past the end is returned; the next call gives `none`. -/
def lstep (P : List Quint) (xs : List ℕ) (a : LConf) : Option (LConf × HRec) :=
  match a.cells[a.pos]? with
  | none => none
  | some (s, h) =>
    match P.find? (fun r => r.p == a.st && r.s == s) with
    | none => none
    | some r =>
      match move r.d a.pos with
      | none => none
      | some pos' =>
        some (⟨r.q, pos', a.cells.set a.pos (r.t, a.st :: h)⟩, ⟨a.st, xs.getD a.pos 0, h, r.d, r.q⟩)

/-- The history quintuples of at most `n` steps from `a`. -/
def ltrace (P : List Quint) (xs : List ℕ) : ℕ → LConf → List HRec
  | 0, _ => []
  | n + 1, a =>
    match lstep P xs a with
    | none => []
    | some (a', rec) => rec :: ltrace P xs n a'

/-- The start of the run on the tape `xs`: no cell has been read. -/
def start (st pos : ℕ) (xs : List ℕ) : LConf := ⟨st, pos, xs.map fun s => (s, [])⟩

theorem cellAt_natCast (cells : List (ℕ × List ℕ)) (n : ℕ) :
    cellAt cells (n : ℤ) = cells.getD n (0, []) := by
  simp [cellAt]

theorem cellAt_set {cells : List (ℕ × List ℕ)} {n : ℕ} (v : ℕ × List ℕ) (i : ℤ) :
    cellAt (cells.set n v) i = if i = (n : ℤ) then (if n < cells.length then v else (0, [])) else
      cellAt cells i := by
  unfold cellAt
  by_cases h0 : 0 ≤ i
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast,
      List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hm : m = n
    · subst hm
      by_cases hl : m < cells.length <;> simp [hl]
    · have hmz : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hm
      simp [hmz, Ne.symm hm]
  · have : i ≠ (n : ℤ) := by omega
    simp [h0, this]

theorem move_pos {d : Dir} {n n' : ℕ} (h : move d n = some n') : (n' : ℤ) = (n : ℤ) + shift d := by
  cases d <;> cases n <;> simp [move] at h <;> subst h <;> simp [shift]

/-- **A computed step is a step of the table.** -/
theorem lstep_spec {P : List Quint} {xs : List ℕ} {a a' : LConf} {rec : HRec}
    (h : lstep P xs a = some (a', rec)) :
    ∃ r ∈ P, Applicable r a.id ∧ a'.id = apply r a.id ∧ a'.ann xs = (a.ann xs).next a.id ∧
      rec = ⟨a.st, (a.ann xs).ini a.pos, (a.ann xs).hist a.pos, r.d, r.q⟩ := by
  unfold lstep at h
  split at h
  · simp at h
  · rename_i s hh hc
    split at h
    · simp at h
    · rename_i r hf
      split at h
      · simp at h
      · rename_i pos' hmv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        have hlt : a.pos < a.cells.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hc
          simp at hc
        have hcell : cellAt a.cells (a.pos : ℤ) = (s, hh) := by
          rw [cellAt_natCast, List.getD_eq_getElem?_getD, hc]
          rfl
        refine ⟨r, hm, ⟨hp.1, ?_⟩, ?_, ?_, ?_⟩
        · simp [LConf.id, hcell, hp.2]
        · simp only [LConf.id, apply, ID.mk.injEq]
          refine ⟨trivial, move_pos hmv, ?_⟩
          funext i
          rw [cellAt_set]
          by_cases hi : i = (a.pos : ℤ)
          · simp [hi, hlt]
          · simp [hi]
        · simp only [LConf.ann, Ann.next, LConf.id, Ann.mk.injEq]
          refine ⟨trivial, ?_⟩
          funext i
          rw [cellAt_set]
          by_cases hi : i = (a.pos : ℤ)
          · simp [hi, hlt, hcell]
          · simp [hi]
        · simp [LConf.ann, hcell, tapeOf]

theorem start_id (st pos : ℕ) (xs : List ℕ) : (start st pos xs).id = idOf st pos xs := by
  simp only [LConf.id, start, idOf, ID.mk.injEq]
  refine ⟨trivial, trivial, ?_⟩
  funext i
  simp only [cellAt, tapeOf]
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i.toNat]? <;> rfl
  · rfl

theorem start_hist (st pos : ℕ) (xs : List ℕ) (i : ℤ) : ((start st pos xs).ann xs).hist i = [] := by
  simp only [LConf.ann, start, cellAt]
  split
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases xs[i.toNat]? <;> rfl
  · rfl

/-- The image of a history quintuple in the child's table. -/
def hrImg (T : List Quint) (μ c : ℕ → ℕ) (rec : HRec) : Quint :=
  ⟨μ rec.q, colH T μ c rec.ini rec.hist, colH T μ c rec.ini (rec.q :: rec.hist), rec.d, μ rec.g⟩

theorem trace_img_aux {P T : List Quint} {μ c : ℕ → ℕ} (hD : Deterministic T) {x₀ : ID} {N : ℕ}
    (hL : Lockstep P T μ c x₀ N) (xs : List ℕ) :
    ∀ (n k : ℕ) (a : LConf) (z : ID), k + n ≤ N → StepN P k x₀ a.id →
      StepN T k (recolor μ c x₀) z → Inv T μ c a.id (a.ann xs) z →
      ∀ rec ∈ ltrace P xs n a, hrImg T μ c rec ∈ T := by
  intro n
  induction n with
  | zero => intro k a z _ _ _ _ rec hrec; simp [ltrace] at hrec
  | succ n ih =>
    intro k a z hk hP hT hinv rec hrec
    simp only [ltrace] at hrec
    split at hrec
    · simp at hrec
    · rename_i a' rec' hl
      obtain ⟨r, hr, happ, hid, hann, hrec'⟩ := lstep_spec hl
      have hP' : StepN P (k + 1) x₀ a'.id := ⟨a.id, hP, r, hr, happ, hid⟩
      obtain ⟨z', ⟨m, hm, hmz⟩, hst, hpos⟩ := hL (k + 1) (by omega) a'.id hP'
      have hmz' : m = z := stepN_unique hD k hm hT
      subst hmz'
      rw [hid] at hst hpos
      have hstep := inv_step (r := r) hD hinv hmz hst hpos
      rcases List.mem_cons.mp hrec with he | he
      · rw [he, hrec']
        exact hstep.2
      · refine ih (k + 1) a' z' (by omega) hP' ⟨m, hm, hmz⟩ ?_ rec he
        rw [hid, hann]
        exact hstep.1

/-- **The bridge, on a computed run.** If the deterministic table `T` follows `P` on the input
    `idOf st pos xs` for `N` steps, then `T` contains the image of every history quintuple of the first `N`
    computed steps. -/
theorem trace_img {P T : List Quint} {μ c : ℕ → ℕ} (hD : Deterministic T) {st pos : ℕ}
    {xs : List ℕ} {N : ℕ} (hL : Lockstep P T μ c (idOf st pos xs) N) :
    ∀ rec ∈ ltrace P xs N (start st pos xs), hrImg T μ c rec ∈ T := by
  refine trace_img_aux hD hL xs N 0 (start st pos xs) (recolor μ c (idOf st pos xs)) (by omega)
    (start_id st pos xs).symm rfl ⟨?_, ?_, fun i => ?_⟩
  · rw [start_id]; rfl
  · rw [start_id]; rfl
  · rw [start_hist]
    rfl

/-! ### The rows of a history table are steps of the computed run -/

/-- The colouring of the nodes: node `n` has the history `nodes[n]` (initial symbol, states newest
    first). -/
def nodeCol (T : List Quint) (μ c : ℕ → ℕ) (nodes : List (ℕ × List ℕ)) (n : ℕ) : ℕ :=
  match nodes[n]? with
  | some (s₀, h) => colH T μ c s₀ h
  | none => 0

/-- The row `⟨q, x, y, d, g⟩` is the history quintuple `rec`: `x` has the history read, `y` that history
    extended by `q`. -/
def rowMatch (nodes : List (ℕ × List ℕ)) (rec : HRec) (row : Quint) : Bool :=
  match nodes[row.s]?, nodes[row.t]? with
  | some (s₀, h), some (s₁, h₁) =>
    rec.q == row.p && rec.ini == s₀ && rec.hist == h && rec.d == row.d && rec.g == row.q &&
      s₁ == s₀ && h₁ == row.p :: h
  | _, _ => false

theorem rowMatch_img {T : List Quint} {μ c : ℕ → ℕ} {nodes : List (ℕ × List ℕ)} {rec : HRec}
    {row : Quint} (h : rowMatch nodes rec row = true) :
    img μ (nodeCol T μ c nodes) row = hrImg T μ c rec := by
  unfold rowMatch at h
  split at h
  · rename_i s₀ hh s₁ h₁ e₀ e₁
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hq, hi⟩, hhist⟩, hd⟩, hg⟩, hs⟩, hh₁⟩ := h
    simp only [img, hrImg, nodeCol, e₀, e₁, Quint.mk.injEq]
    subst hs hh₁
    refine ⟨by rw [hq], by rw [hi, hhist], by rw [hi, hhist, hq], hd.symm, by rw [hg]⟩
  · simp at h

/-- One pass over a run: the rows of `H`, in order, are the steps at the times `ts` (increasing); returns
    the rows that are left. -/
def realRows (nodes : List (ℕ × List ℕ)) :
    List HRec → ℕ → List ℕ → List Quint → Option (List Quint)
  | _, _, [], H => some H
  | [], _, _ :: _, _ => none
  | rec :: tr, k, t :: ts, H =>
    if t == k then
      match H with
      | [] => none
      | row :: H' => if rowMatch nodes rec row then realRows nodes tr (k + 1) ts H' else none
    else realRows nodes tr (k + 1) (t :: ts) H

theorem realRows_sound {nodes : List (ℕ × List ℕ)} :
    ∀ (tr : List HRec) (k : ℕ) (ts : List ℕ) (H H' : List Quint),
      realRows nodes tr k ts H = some H' →
      ∃ H₁, H = H₁ ++ H' ∧ ∀ row ∈ H₁, ∃ rec ∈ tr, rowMatch nodes rec row = true := by
  intro tr
  induction tr with
  | nil =>
    intro k ts H H' h
    cases ts with
    | nil =>
      simp only [realRows, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp⟩
    | cons t ts => simp [realRows] at h
  | cons rec tr ih =>
    intro k ts H H' h
    cases ts with
    | nil =>
      simp only [realRows, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp⟩
    | cons t ts =>
      simp only [realRows] at h
      split at h
      · cases H with
        | nil => simp at h
        | cons row H₀ =>
          simp only at h
          split at h
          · rename_i hm
            obtain ⟨H₁, he, hall⟩ := ih (k + 1) ts H₀ H' h
            refine ⟨row :: H₁, by simp [he], fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact ⟨rec, List.mem_cons_self .., hm⟩
            · obtain ⟨rec', hrec', hm'⟩ := hall r hr
              exact ⟨rec', List.mem_cons_of_mem _ hrec', hm'⟩
          · simp at h
      · obtain ⟨H₁, he, hall⟩ := ih (k + 1) (t :: ts) H H' h
        refine ⟨H₁, he, fun r hr => ?_⟩
        obtain ⟨rec', hrec', hm'⟩ := hall r hr
        exact ⟨rec', List.mem_cons_of_mem _ hrec', hm'⟩

/-- A sample input: state, head position, tape, and the times of the steps that are rows of `H`. -/
structure Input where
  st : ℕ
  pos : ℕ
  xs : List ℕ
  times : List ℕ

/-- The ID of an input. -/
def Input.id (i : Input) : ID := idOf i.st i.pos i.xs

/-- **The reality check**: the rows of `H` are, input by input and in order, the history quintuples of the
    steps of `P` at the listed times (within the first `N` steps), and no row is left. -/
def realAll (P : List Quint) (nodes : List (ℕ × List ℕ)) (N : ℕ) : List Input → List Quint → Bool
  | [], H => H.isEmpty
  | i :: is, H =>
    match realRows nodes (ltrace P i.xs N (start i.st i.pos i.xs)) 0 i.times H with
    | some H' => realAll P nodes N is H'
    | none => false

theorem realAll_sound {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ} :
    ∀ (inps : List Input) (H : List Quint), realAll P nodes N inps H = true →
      ∀ row ∈ H, ∃ i ∈ inps, ∃ rec ∈ ltrace P i.xs N (start i.st i.pos i.xs),
        rowMatch nodes rec row = true := by
  intro inps
  induction inps with
  | nil =>
    intro H h row hrow
    simp only [realAll, List.isEmpty_iff] at h
    simp [h] at hrow
  | cons i is ih =>
    intro H h row hrow
    simp only [realAll] at h
    split at h
    · rename_i H' hr
      obtain ⟨H₁, he, hall⟩ := realRows_sound _ _ _ _ _ hr
      rw [he] at hrow
      rcases List.mem_append.mp hrow with hrow | hrow
      · obtain ⟨rec, hrec, hm⟩ := hall row hrow
        exact ⟨i, List.mem_cons_self .., rec, hrec, hm⟩
      · obtain ⟨j, hj, rec, hrec, hm⟩ := ih H' h row hrow
        exact ⟨j, List.mem_cons_of_mem _ hj, rec, hrec, hm⟩
    · simp at h

/-- **The bridge.** If the rows of `H` are steps of `P` on the inputs (`realAll`), then every deterministic
    table `T` that follows `P` on each input for `N` steps contains the image of `H` under `μ` and the node
    colouring `nodeCol T μ c nodes`. -/
theorem image_of_lockstep {P T : List Quint} {μ c : ℕ → ℕ} {nodes : List (ℕ × List ℕ)} {N : ℕ}
    {inps : List Input} {H : List Quint} (hreal : realAll P nodes N inps H = true)
    (hD : Deterministic T) (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) :
    ∀ row ∈ H, img μ (nodeCol T μ c nodes) row ∈ T := by
  intro row hrow
  obtain ⟨i, hi, rec, hrec, hm⟩ := realAll_sound inps H hreal row hrow
  rw [rowMatch_img hm]
  exact trace_img hD (hL i hi) rec hrec

/-! ### The two bounds for lockstep children -/

/-- **Lower bound for lockstep children**, on the symbols that occur in the child. -/
theorem lockstep_lowerBound_used {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ}
    {inps : List Input} {H : List Quint} {K : List ℕ} {cs : List (List CStep)}
    (hreal : realAll P nodes N inps H = true) (hc : check H [] [] K cs = true)
    (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T) (hR : Reversible T)
    (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) : K.length ≤ (symbols T).dedup.length :=
  lowerBound_used hc (image_of_lockstep hreal hD hL) hD hR (Good.nil μ) (Apart.nil μ)

/-- **Lower bound for lockstep children.** -/
theorem lockstep_lowerBound {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ} {inps : List Input}
    {H : List Quint} {K : List ℕ} {cs : List (List CStep)}
    (hreal : realAll P nodes N inps H = true) (hc : check H [] [] K cs = true)
    (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T) (hR : Reversible T)
    (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) : K.length ≤ NSyms T :=
  lowerBound hc (image_of_lockstep hreal hD hL) hD hR (Good.nil μ) (Apart.nil μ)

/-- **Fewer states cost symbols, for lockstep children**, on the symbols that occur in the child. -/
theorem lockstep_merge_used {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ} {inps : List Input}
    {H : List Quint} {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hreal : realAll P nodes N inps H = true) (hm : mergeOK H S M c₁ c₂ = true)
    (hs : srcOK H S = true) (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T)
    (hR : Reversible T) (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) (hn : NStates T < S.length) :
    M ≤ (symbols T).dedup.length :=
  merge_bound_used hm hs (image_of_lockstep hreal hD hL) hD hR hn

/-- **Fewer states cost symbols, for lockstep children.** -/
theorem lockstep_merge {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ} {inps : List Input}
    {H : List Quint} {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hreal : realAll P nodes N inps H = true) (hm : mergeOK H S M c₁ c₂ = true)
    (hs : srcOK H S = true) (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T)
    (hR : Reversible T) (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) (hn : NStates T < S.length) :
    M ≤ NSyms T :=
  merge_bound hm hs (image_of_lockstep hreal hD hL) hD hR hn

/-- **Merging two states costs symbols, for lockstep children**, on the symbols that occur in the child. -/
theorem lockstep_merge_of_eq_used {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ}
    {inps : List Input} {H : List Quint} {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hreal : realAll P nodes N inps H = true) (hm : mergeOK H S M c₁ c₂ = true)
    (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T) (hR : Reversible T)
    (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (hab : μ a = μ b) : M ≤ (symbols T).dedup.length :=
  merge_bound_of_eq_used hm (image_of_lockstep hreal hD hL) hD hR ha hb hne hab

/-- **Merging two states costs symbols, for lockstep children.** -/
theorem lockstep_merge_of_eq {P : List Quint} {nodes : List (ℕ × List ℕ)} {N : ℕ}
    {inps : List Input} {H : List Quint} {S : List ℕ} {M : ℕ} {c₁ c₂ : List PCert}
    (hreal : realAll P nodes N inps H = true) (hm : mergeOK H S M c₁ c₂ = true)
    (T : List Quint) (μ c : ℕ → ℕ) (hD : Deterministic T) (hR : Reversible T)
    (hL : ∀ i ∈ inps, Lockstep P T μ c i.id N) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (hab : μ a = μ b) : M ≤ NSyms T :=
  merge_bound_of_eq hm (image_of_lockstep hreal hD hL) hD hR ha hb hne hab

/-! ### Sanity checks on a toy machine (`decide` on the kernel) -/

section Examples

/-- A toy parent: state 0 moves right over 1s writing 2; on a blank it writes 1 and turns to state 1, which
    moves left over 2s. -/
private def toyP : List Quint := [⟨0, 1, 2, .R, 0⟩, ⟨0, 0, 1, .L, 1⟩, ⟨1, 2, 2, .L, 1⟩]

/-- Nodes: 0 = initial 1, unread; 1 = that, read by state 0; 2 = that, read again by state 1;
    3 = initial blank, unread; 4 = that, read by state 0. -/
private def toyNodes : List (ℕ × List ℕ) := [(1, []), (1, [0]), (1, [1, 0]), (0, []), (0, [0])]

/-- The run from state 0 at cell 0 on the tape `1 1 0`: steps 0, 1 read initial 1s, step 2 reads the blank
    at cell 2, step 3 reads cell 1 again in state 1. -/
private def toyIn : Input := ⟨0, 0, [1, 1, 0], [0, 2, 3]⟩

private def toyH : List Quint := [⟨0, 0, 1, .R, 0⟩, ⟨0, 3, 4, .L, 1⟩, ⟨1, 1, 2, .L, 1⟩]

/-- The rows are steps of the run. -/
example : realAll toyP toyNodes 4 [toyIn] toyH = true := by decide +kernel
/-- With too few steps allowed the last row is not reached. -/
example : realAll toyP toyNodes 3 [toyIn] toyH = false := by decide +kernel
/-- A row with a wrong direction is rejected. -/
example : realAll toyP toyNodes 4 [toyIn]
    [⟨0, 0, 1, .R, 0⟩, ⟨0, 3, 4, .R, 1⟩, ⟨1, 1, 2, .L, 1⟩] = false := by decide +kernel
/-- A row with a wrong next state is rejected. -/
example : realAll toyP toyNodes 4 [toyIn]
    [⟨0, 0, 1, .R, 0⟩, ⟨0, 3, 4, .L, 0⟩, ⟨1, 1, 2, .L, 1⟩] = false := by decide +kernel
/-- A row at a wrong time is rejected (step 1 reads an initial 1, not the blank). -/
example : realAll toyP toyNodes 4 [⟨0, 0, [1, 1, 0], [0, 1, 3]⟩] toyH = false := by decide +kernel
/-- A node with a wrong history is rejected (node 2 must be node 1 read by state 1). -/
example : realAll toyP [(1, []), (1, [0]), (1, [0, 0]), (0, []), (0, [0])] 4 [toyIn] toyH = false := by
  decide +kernel
/-- A row left over (not justified by any input) is rejected. -/
example : realAll toyP toyNodes 4 [toyIn] (toyH ++ [⟨0, 0, 1, .R, 0⟩]) = false := by decide +kernel
/-- The run stops when the head would leave the list on the left: no step 4. -/
example : (ltrace toyP [1, 1, 0] 10 (start 0 0 [1, 1, 0])).length = 4 := by decide +kernel

end Examples

end URTM.Univ.LockstepBridge
