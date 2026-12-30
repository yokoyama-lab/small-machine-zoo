/-
  The machines that attain the sharp sweep bound for every number `m ≥ 2` of symbols. Handwritten.

  The table is `ctrM m`, with states `A = 0` and `B = 1`, started in state `A` on cell `-1` of the
  blank tape (`ctrC`):

      A0 -> 0 R B,  Ai -> (i+1) L A (1 ≤ i ≤ m-2),  A(m-1) -> 0 L A,
      B0 -> 1 L A,  Bi -> i R B (1 ≤ i ≤ m-1).

  For `m = 2` it is the binary counter `ctrTbl` (`ctrM_two`).

  * `Dseq m`        : `D 0 = 1`, `D (δ+1) = ⌈m * D δ / (m-1)⌉`.
  * `ctrM_inc`      : one sweep after an entry into `k`, with the number of entries into every
                      cell to the right of `k`.
  * `ctrM_counter`  : for every `r ≥ 1` the head returns from its `r`-th entry into cell `0`; then
                      `e(x+1) + ⌈e(x)/m⌉ = e(x)` for every `x ≥ 0`, and the rightmost cell visited
                      is the largest `δ` with `D δ ≤ r`.
  * `qsweep_depth_exact_rev2` : for every reversible table with two states, under the hypotheses of
                      `qsweep_step_sharp_rev2` and `2 ≤ nsym`, a visit to `k + δ` implies `D δ ≤ e(k)`.
  * `ctrM_attains`  : for every `m ≥ 2` and `δ` that bound is an equality at some time.
  * `Dseq_growth`   : `(D δ + m - 2) * (m-1)^δ ≤ (m-1) * m^δ`.
-/
import URTM.TSDSweepCounter
import URTM.BBRevFam1

namespace URTM.TwoState

/-! ## 1. Arithmetic -/

/-- `n - ⌈n/m⌉`: the number of entries into the next cell when the head of `ctrM m` has returned from
    its `n`-th entry into a cell. -/
def Fm (m n : Nat) : Nat := n - (n + m - 1) / m

/-- `Fm m` applied `i` times. -/
def Fit (m : Nat) : Nat → Nat → Nat
  | 0, n => n
  | i + 1, n => Fit m i (Fm m n)

/-- `D 0 = 1`, `D (δ+1) = ⌈m * D δ / (m-1)⌉`. -/
def Dseq (m : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (m * Dseq m d + (m - 1) - 1) / (m - 1)

theorem div_eq_of_bounds {a m q : Nat} (h1 : m * q ≤ a) (h2 : a < m * q + m) : a / m = q := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; exact h1
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; exact h2

/-- The two inequalities that determine `⌈n/m⌉`. -/
theorem ceil_bounds {m : Nat} (hm : 1 ≤ m) (n : Nat) :
    n ≤ m * ((n + m - 1) / m) ∧ m * ((n + m - 1) / m) ≤ n + m - 1 := by
  have h1 := Nat.div_add_mod (n + m - 1) m
  have h2 := Nat.mod_lt (n + m - 1) (show 0 < m by omega)
  omega

theorem ceil_le {m : Nat} (hm : 1 ≤ m) (n : Nat) : (n + m - 1) / m ≤ n := by
  rcases Nat.eq_zero_or_pos n with e | e
  · rw [e, Nat.div_eq_of_lt (by omega)]; exact Nat.le_refl _
  · have h : (n + m - 1) / m < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h2 : 1 * m ≤ n * m := Nat.mul_le_mul_right m e
      have h3 : n * 1 ≤ n * m := Nat.mul_le_mul_left n hm
      rw [Nat.add_mul]
      rcases Nat.lt_or_ge n 2 with h4 | h4
      · have : n = 1 := by omega
        subst this; omega
      · omega
    omega

theorem Fm_add {m : Nat} (hm : 1 ≤ m) (n : Nat) : Fm m n + (n + m - 1) / m = n := by
  have := ceil_le hm n
  unfold Fm; omega

theorem Fm_succ_zero {m n : Nat} (hm : 1 ≤ m) (h : n % m = 0) : Fm m (n + 1) = Fm m n := by
  have h1 := Nat.div_add_mod n m
  have e1 : (n + m - 1) / m = n / m := div_eq_of_bounds (by omega) (by omega)
  have e2 : (n + 1 + m - 1) / m = n / m + 1 :=
    div_eq_of_bounds (by rw [Nat.mul_add, Nat.mul_one]; omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  unfold Fm
  rw [e1, e2]; omega

theorem Fm_succ_ne {m n : Nat} (hm : 1 ≤ m) (h : n % m ≠ 0) : Fm m (n + 1) = Fm m n + 1 := by
  have h1 := Nat.div_add_mod n m
  have h2 := Nat.mod_lt n (show 0 < m by omega)
  have e1 : (n + m - 1) / m = n / m + 1 :=
    div_eq_of_bounds (by rw [Nat.mul_add, Nat.mul_one]; omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have e2 : (n + 1 + m - 1) / m = n / m + 1 :=
    div_eq_of_bounds (by rw [Nat.mul_add, Nat.mul_one]; omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  have h3 := ceil_le hm n
  unfold Fm
  rw [e1] at h3 ⊢
  rw [e2]; omega

theorem Fm_lt {m n : Nat} (hm : 1 ≤ m) (h : n % m ≠ 0) : Fm m n < n := by
  have hn : n ≠ 0 := by intro e; rw [e] at h; simp at h
  have : 0 < (n + m - 1) / m := Nat.div_pos (by omega) (by omega)
  unfold Fm; omega

theorem Fit_zero {m : Nat} (hm : 1 ≤ m) : ∀ i, Fit m i 0 = 0
  | 0 => rfl
  | i + 1 => by
    have : Fm m 0 = 0 := Nat.zero_sub _
    show Fit m i (Fm m 0) = 0
    rw [this]; exact Fit_zero hm i

/-- `Fit m i n` and its successor differ by one application of `Fm m`. -/
theorem Fit_succ (m : Nat) : ∀ i n, Fit m (i + 1) n = Fm m (Fit m i n)
  | 0, _ => rfl
  | i + 1, n => Fit_succ m i (Fm m n)

/-- `D ≤ n - ⌈n/m⌉` if and only if `⌈m D/(m-1)⌉ ≤ n`. -/
theorem le_Fm_iff {m : Nat} (hm : 2 ≤ m) (D n : Nat) :
    D ≤ Fm m n ↔ (m * D + (m - 1) - 1) / (m - 1) ≤ n := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  have hF := Fm_add (m := p + 1) (by omega) n
  obtain ⟨b1, b2⟩ := ceil_bounds (m := p + 1) (by omega) n
  generalize (n + (p + 1) - 1) / (p + 1) = c at hF b1 b2
  generalize Fm (p + 1) n = f at hF ⊢
  have key : (((p + 1) * D + (p + 1 - 1) - 1) / (p + 1 - 1) ≤ n) ↔ p * D + D ≤ p * n := by
    rw [Nat.add_sub_cancel, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul n p,
      Nat.add_mul p 1 D, Nat.one_mul, Nat.mul_comm n p]
    omega
  rw [key]
  rw [Nat.add_mul, Nat.one_mul] at b1 b2
  constructor
  · intro h
    have h1 : p * (D + c) ≤ p * n := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add] at h1
    omega
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have h1 : p * (n + 1) ≤ p * (D + c) := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add, Nat.mul_add] at h1
    omega

/-- `D δ ≤ r` if and only if `Fit m δ r ≥ 1`. For `ctrM m` this says that cell `δ` has been entered when
    the head has returned from its `r`-th entry into cell `0`. -/
theorem Dseq_le_iff {m : Nat} (hm : 2 ≤ m) : ∀ d r, Dseq m d ≤ r ↔ 1 ≤ Fit m d r
  | 0, _ => Iff.rfl
  | d + 1, r => by
    show (m * Dseq m d + (m - 1) - 1) / (m - 1) ≤ r ↔ 1 ≤ Fit m d (Fm m r)
    rw [← le_Fm_iff hm, Dseq_le_iff hm d]

theorem Dseq_lt {m : Nat} (hm : 2 ≤ m) (d : Nat) : Dseq m d < Dseq m (d + 1) := by
  have h : Dseq m d ≤ Fm m (Dseq m (d + 1)) := (le_Fm_iff hm _ _).2 (Nat.le_refl _)
  have h1 := Fm_add (show 1 ≤ m by omega) (Dseq m (d + 1))
  have h2 : 1 ≤ Dseq m d := by
    clear h h1
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      show 1 ≤ (m * Dseq m d + (m - 1) - 1) / (m - 1)
      have : 1 * 1 ≤ m * Dseq m d := Nat.mul_le_mul (by omega) ih
      exact Nat.div_pos (by omega) (by omega)
  have h4 : 1 ≤ Dseq m (d + 1) := Nat.le_trans h2 (Nat.le_trans h (Nat.sub_le _ _))
  have h3 : 0 < (Dseq m (d + 1) + m - 1) / m := Nat.div_pos (by omega) (by omega)
  omega

theorem lt_Dseq {m : Nat} (hm : 2 ≤ m) : ∀ d, d < Dseq m d
  | 0 => Nat.one_pos
  | d + 1 => by have := Dseq_lt hm d; have := lt_Dseq hm d; omega

/-- There is a largest `δ` with `D δ ≤ r`. -/
theorem exists_max_Dseq {m : Nat} (hm : 2 ≤ m) {r : Nat} (hr : 1 ≤ r) :
    ∃ d, Dseq m d ≤ r ∧ ∀ d', Dseq m d' ≤ r → d' ≤ d := by
  have aux : ∀ N, (∀ d', Dseq m d' ≤ r → d' ≤ N) →
      ∃ d, Dseq m d ≤ r ∧ ∀ d', Dseq m d' ≤ r → d' ≤ d := by
    intro N
    induction N with
    | zero => intro h; exact ⟨0, hr, h⟩
    | succ N ih =>
      intro h
      by_cases hN : Dseq m (N + 1) ≤ r
      · exact ⟨N + 1, hN, h⟩
      · apply ih
        intro d' hd'
        have h1 := h d' hd'
        have h2 : d' ≠ N + 1 := by intro e; rw [e] at hd'; exact hN hd'
        omega
  exact aux r fun d' hd' => by have := lt_Dseq hm d'; omega

/-- **Growth of `D`**: `D δ + m - 2 ≤ (m-1) (m/(m-1))^δ`, without division. -/
theorem Dseq_growth {m : Nat} (hm : 2 ≤ m) :
    ∀ d, (Dseq m d + (m - 2)) * (m - 1) ^ d ≤ (m - 1) * m ^ d := by
  intro d
  induction d with
  | zero => show (1 + (m - 2)) * 1 ≤ (m - 1) * 1; omega
  | succ d ih =>
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have h1 : (Dseq (p + 1) (d + 1) + (p + 1 - 2)) * p ≤ (p + 1) * (Dseq (p + 1) d + (p + 1 - 2)) := by
      have h2 : Dseq (p + 1) (d + 1) * p ≤ (p + 1) * Dseq (p + 1) d + p - 1 :=
        Nat.div_mul_le_self _ _
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have e : q + 1 + 1 - 2 = q := by omega
      rw [e, Nat.add_mul, Nat.mul_add (q + 1 + 1)]
      have e2 : (q + 1 + 1) * q = q * (q + 1) + q := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q + 1) q]
      omega
    rw [Nat.add_sub_cancel] at ih ⊢
    calc (Dseq (p + 1) (d + 1) + (p + 1 - 2)) * p ^ (d + 1)
        = ((Dseq (p + 1) (d + 1) + (p + 1 - 2)) * p) * p ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm (p ^ d) p, Nat.mul_assoc]
      _ ≤ ((p + 1) * (Dseq (p + 1) d + (p + 1 - 2))) * p ^ d := Nat.mul_le_mul_right _ h1
      _ = (p + 1) * ((Dseq (p + 1) d + (p + 1 - 2)) * p ^ d) := Nat.mul_assoc _ _ _
      _ ≤ (p + 1) * (p * (p + 1) ^ d) := Nat.mul_le_mul_left _ ih
      _ = p * (p + 1) ^ (d + 1) := by
          rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (p + 1) ((p + 1) ^ d)]

theorem Dseq_two : ∀ d, Dseq 2 d = 2 ^ d
  | 0 => rfl
  | d + 1 => by
    show (2 * Dseq 2 d + (2 - 1) - 1) / (2 - 1) = 2 ^ (d + 1)
    rw [Dseq_two d, Nat.pow_succ, Nat.div_one]; omega

theorem Dseq_three : (List.range 8).map (Dseq 3) = [1, 2, 3, 5, 8, 12, 18, 27] := by decide

/-! ## 2. The table -/

def rowMA (m s : Nat) : Quint :=
  if s = 0 then ⟨0, 0, 0, Dir.R, 1⟩
  else if s = m - 1 then ⟨0, s, 0, Dir.L, 0⟩ else ⟨0, s, s + 1, Dir.L, 0⟩

def rowMB (s : Nat) : Quint :=
  if s = 0 then ⟨1, 0, 1, Dir.L, 0⟩ else ⟨1, s, s, Dir.R, 1⟩

/-- The table of the machine with symbols `0, …, m-1`. -/
def ctrM (m : Nat) : List Quint := (List.range m).map (rowMA m) ++ (List.range m).map rowMB

theorem ctrM_two : ctrM 2 = ctrTbl := by decide

theorem rowMA_cases (m s : Nat) :
    (s = 0 ∧ rowMA m s = ⟨0, 0, 0, Dir.R, 1⟩) ∨ (s ≠ 0 ∧ s = m - 1 ∧ rowMA m s = ⟨0, s, 0, Dir.L, 0⟩) ∨
      (s ≠ 0 ∧ s ≠ m - 1 ∧ rowMA m s = ⟨0, s, s + 1, Dir.L, 0⟩) := by
  unfold rowMA
  by_cases h0 : s = 0
  · exact Or.inl ⟨h0, by rw [if_pos h0]⟩
  · by_cases h1 : s = m - 1
    · exact Or.inr (Or.inl ⟨h0, h1, by rw [if_neg h0, if_pos h1]⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, by rw [if_neg h0, if_neg h1]⟩)

theorem rowMB_cases (s : Nat) :
    (s = 0 ∧ rowMB s = ⟨1, 0, 1, Dir.L, 0⟩) ∨ (s ≠ 0 ∧ rowMB s = ⟨1, s, s, Dir.R, 1⟩) := by
  unfold rowMB
  by_cases h0 : s = 0
  · exact Or.inl ⟨h0, by rw [if_pos h0]⟩
  · exact Or.inr ⟨h0, by rw [if_neg h0]⟩

theorem ctrM_mem {m : Nat} {r : Quint} (hr : r ∈ ctrM m) :
    ∃ s, s < m ∧ (r = rowMA m s ∨ r = rowMB s) := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_map.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inl h.symm⟩
  · obtain ⟨s, hs, h⟩ := List.mem_map.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inr h.symm⟩

theorem ctrM_deterministic (m : Nat) : deterministic (ctrM m) = true := by
  apply allPairs_of_pairwise
  rw [ctrM, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨List.pairwise_lt_range.imp ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b hab
    rcases rowMA_cases m a with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    rcases rowMA_cases m b with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;>
    rw [e, e'] <;> simp [detPair] <;> omega
  · intro a b hab
    rcases rowMB_cases a with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases rowMB_cases b with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
    rw [e, e'] <;> simp [detPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    rcases rowMA_cases m a with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    rcases rowMB_cases b with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
    rw [e, e'] <;> simp [detPair]

theorem ctrM_reversible (m : Nat) : reversible (ctrM m) = true := by
  apply allPairs_of_pairwise
  rw [ctrM, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨List.pairwise_lt_range.imp_of_mem ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b ha hb hab
    have ha := List.mem_range.mp ha
    have hb := List.mem_range.mp hb
    rcases rowMA_cases m a with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    rcases rowMA_cases m b with ⟨_, e'⟩ | ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;>
    rw [e, e'] <;> simp [revPair] <;> omega
  · intro a b hab
    rcases rowMB_cases a with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rcases rowMB_cases b with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
    rw [e, e'] <;> simp [revPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    rcases rowMA_cases m a with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    rcases rowMB_cases b with ⟨_, e'⟩ | ⟨_, e'⟩ <;>
    rw [e, e'] <;> simp [revPair] <;> omega

theorem ctrM_closed {m : Nat} (hm : 2 ≤ m) : QClosed (ctrM m) m := by
  intro r hr _
  obtain ⟨s, hs, rfl | rfl⟩ := ctrM_mem hr
  · rcases rowMA_cases m s with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> simp <;> omega
  · rcases rowMB_cases s with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp <;> omega

theorem ctrM_states (m : Nat) : ∀ r ∈ ctrM m, r.q = 0 ∨ r.q = 1 := by
  intro r hr
  obtain ⟨s, _, rfl | rfl⟩ := ctrM_mem hr
  · rcases rowMA_cases m s with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> simp
  · rcases rowMB_cases s with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp

theorem find_ctrM_A {m s : Nat} (hs : s < m) : URTM.find? (ctrM m) 0 s = some (rowMA m s) := by
  have hmem : rowMA m s ∈ ctrM m :=
    List.mem_append_left _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  have h := find?_of_mem_det (ctrM_deterministic m) hmem
  have e : (rowMA m s).p = 0 ∧ (rowMA m s).s = s := by
    rcases rowMA_cases m s with ⟨h0, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> simp <;> omega
  rwa [e.1, e.2] at h

theorem find_ctrM_B {m s : Nat} (hs : s < m) : URTM.find? (ctrM m) 1 s = some (rowMB s) := by
  have hmem : rowMB s ∈ ctrM m :=
    List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)
  have h := find?_of_mem_det (ctrM_deterministic m) hmem
  have e : (rowMB s).p = 1 ∧ (rowMB s).s = s := by
    rcases rowMB_cases s with ⟨h0, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp <;> omega
  rwa [e.1, e.2] at h

theorem write_self {t : Int → Nat} {p : Int} {v : Nat} (h : t p = v) : write t p v = t := by
  funext x
  by_cases hx : x = p
  · rw [hx, write_at, h]
  · exact write_off _ _ _ hx

theorem ctrM_A0 {m : Nat} (hm : 1 ≤ m) {p : Int} {t : Int → Nat} (h : t p = 0) :
    qstep (ctrM m) ⟨0, p, t⟩ = some ⟨1, p + 1, t⟩ := by
  unfold qstep
  simp only [h, find_ctrM_A (show 0 < m by omega)]
  show some (QConf.mk 1 (p + 1) (write t p 0)) = _
  rw [write_self h]

theorem ctrM_B0 {m : Nat} (hm : 1 ≤ m) {p : Int} {t : Int → Nat} (h : t p = 0) :
    qstep (ctrM m) ⟨1, p, t⟩ = some ⟨0, p - 1, write t p 1⟩ := by
  unfold qstep
  simp only [h, find_ctrM_B (show 0 < m by omega)]
  rfl

theorem ctrM_Bs {m : Nat} {p : Int} {t : Int → Nat} (h0 : t p ≠ 0) (h1 : t p < m) :
    qstep (ctrM m) ⟨1, p, t⟩ = some ⟨1, p + 1, t⟩ := by
  unfold qstep
  simp only [find_ctrM_B h1]
  rcases rowMB_cases (t p) with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e h0
  · rw [e]
    show some (QConf.mk 1 (p + 1) (write t p (t p))) = _
    rw [write_self rfl]

theorem ctrM_As {m : Nat} {p : Int} {t : Int → Nat} (h0 : t p ≠ 0) (h1 : t p < m) :
    qstep (ctrM m) ⟨0, p, t⟩ = some ⟨0, p - 1, write t p ((t p + 1) % m)⟩ := by
  unfold qstep
  simp only [find_ctrM_A h1]
  rcases rowMA_cases m (t p) with ⟨e, _⟩ | ⟨_, e1, e⟩ | ⟨_, e1, e⟩
  · exact absurd e h0
  · rw [e, show (t p + 1) % m = 0 by rw [show t p + 1 = m by omega]; exact Nat.mod_self m]; rfl
  · rw [e, show (t p + 1) % m = t p + 1 from Nat.mod_eq_of_lt (by omega)]; rfl

/-! ## 3. Counting entries in consecutive parts of a run -/

theorem qrun_from {tbl : List Quint} {c c' : QConf} {a : Nat} (h : qrun tbl a c = some c') (b : Nat) :
    qrun tbl (a + b) c = qrun tbl b c' := by rw [qrun_add, h]; rfl

theorem qrun_one {tbl : List Quint} {c c' : QConf} (h : qstep tbl c = some c') :
    qrun tbl 1 c = some c' := by rw [qrun_succ_some tbl 0 h]; rfl

theorem QAlive_le {tbl : List Quint} {c : QConf} {a b : Nat} (hA : QAlive tbl c b) (h : a ≤ b) :
    QAlive tbl c a := by
  intro e
  apply hA
  rw [show b = a + (b - a) by omega, qrun_add, e]; rfl

theorem QP_shift {tbl : List Quint} {c c' : QConf} {a b : Nat} (h : qrun tbl a c = some c')
    (hb : QAlive tbl c' b) : QP tbl c (a + b) = QP tbl c' b := by
  cases e : qrun tbl b c' with
  | none => exact absurd e hb
  | some y => rw [QP_of_qrun ((qrun_from h b).trans e), QP_of_qrun e]

theorem QEnt_shift {tbl : List Quint} {c c' : QConf} {a : Nat} (h : qrun tbl a c = some c') (x : Int) :
    ∀ b, QAlive tbl c' b → QEnt tbl c x (a + b) = QEnt tbl c x a + QEnt tbl c' x b := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro hb
    have hb' := QAlive_le hb (Nat.le_succ b)
    have e1 := QP_shift h hb'
    have e2 := QP_shift h hb
    have hiff : QEntStep tbl c x (a + b) ↔ QEntStep tbl c' x b := by
      unfold QEntStep
      rw [e1, show a + b + 1 = a + (b + 1) from rfl, e2]
    show QEnt tbl c x (a + b) + (if QEntStep tbl c x (a + b) then 1 else 0) =
      QEnt tbl c x a + (QEnt tbl c' x b + if QEntStep tbl c' x b then 1 else 0)
    rw [ih hb']
    by_cases he : QEntStep tbl c' x b
    · rw [if_pos he, if_pos (hiff.2 he)]; omega
    · rw [if_neg he, if_neg (fun h' => he (hiff.1 h'))]; omega

theorem QEnt_one {tbl : List Quint} {c c' : QConf} (h : qstep tbl c = some c') (x : Int) :
    QEnt tbl c x 1 = if c.pos = x - 1 ∧ c'.pos = x then 1 else 0 := by
  have e : QEntStep tbl c x 0 ↔ (c.pos = x - 1 ∧ c'.pos = x) := by
    unfold QEntStep
    rw [QP_of_qrun (qrun_one h)]; exact Iff.rfl
  show 0 + (if QEntStep tbl c x 0 then 1 else 0) = _
  by_cases he : QEntStep tbl c x 0
  · rw [if_pos he, if_pos (e.1 he)]
  · rw [if_neg he, if_neg (fun h' => he (e.2 h'))]

theorem QEnt_inside {tbl : List Quint} {c : QConf} {x : Int} :
    ∀ b, (∀ i, i < b → x ≤ QP tbl c i) → QEnt tbl c x b = 0 := by
  intro b
  induction b with
  | zero => intro _; rfl
  | succ b ih =>
    intro h
    rw [QEnt_succ_not]
    · exact ih fun i hi => h i (by omega)
    · intro he
      have := h b (by omega)
      have := he.1
      omega

theorem QEnt_mono {tbl : List Quint} {c : QConf} {x : Int} {a : Nat} :
    ∀ b, QEnt tbl c x a ≤ QEnt tbl c x (a + b) := by
  intro b
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- A head that starts to the left of `x` and has been on a cell `≥ x` has entered `x`. -/
theorem QEnt_of_ge {tbl : List Quint} {c : QConf} {x : Int} (h0 : c.pos < x) :
    ∀ t, QAlive tbl c t → x ≤ QP tbl c t → 1 ≤ QEnt tbl c x t := by
  intro t
  induction t with
  | zero =>
    intro _ h
    have : QP tbl c 0 = c.pos := rfl
    omega
  | succ t ih =>
    intro hA h
    have hA' := QAlive_le hA (Nat.le_succ t)
    by_cases hx : x ≤ QP tbl c t
    · exact Nat.le_trans (ih hA' hx) (QEnt_mono 1)
    · cases e : qrun tbl t c with
      | none => exact absurd e hA'
      | some y =>
        have hy := qrun_from e 1
        cases e' : qstep tbl y with
        | none =>
          rw [qrun_succ_none tbl 0 e'] at hy
          exact absurd hy hA
        | some z =>
          rw [qrun_one e'] at hy
          rw [QP_of_qrun e] at hx
          rw [QP_of_qrun hy] at h
          obtain ⟨r, _, _, hz⟩ := qstep_some e'
          have hz' : z.pos ≤ y.pos + 1 := by
            rw [hz]
            show move r.d y.pos ≤ y.pos + 1
            cases r.d with
            | L => rw [move_L]; omega
            | Z => rw [move_Z]; omega
            | R => rw [move_R]; omega
          have : QEntStep tbl c x t := ⟨by rw [QP_of_qrun e]; omega, by rw [QP_of_qrun hy]; omega⟩
          rw [QEnt_succ_of _ _ _ _ this]; omega

/-- An entry into `x` by time `T` puts the head on `x` at some time `≤ T`. -/
theorem at_of_QEnt {tbl : List Quint} {c : QConf} {x : Int} :
    ∀ T, 1 ≤ QEnt tbl c x T → ∃ t, t ≤ T ∧ QP tbl c t = x := by
  intro T
  induction T with
  | zero => intro h; exact absurd h (by simp [QEnt])
  | succ T ih =>
    intro h
    by_cases he : QEntStep tbl c x T
    · exact ⟨T + 1, Nat.le_refl _, he.2⟩
    · rw [QEnt_succ_not _ _ _ _ he] at h
      obtain ⟨t, h1, h2⟩ := ih h
      exact ⟨t, by omega, h2⟩

/-! ## 4. One sweep -/

/-- Cell `k + i` holds `Fit m i n mod m`, for every `i`. -/
def DigM (m : Nat) (t : Int → Nat) (k : Int) (n : Nat) : Prop := ∀ i : Nat, t (k + i) = Fit m i n % m

theorem DigM.head {m : Nat} {t : Int → Nat} {k : Int} {n : Nat} (h : DigM m t k n) : t k = n % m := by
  have h1 := h 0
  rwa [show k + ((0 : Nat) : Int) = k by omega] at h1

theorem DigM.tail {m : Nat} {t : Int → Nat} {k : Int} {n : Nat} (h : DigM m t k n) :
    DigM m t (k + 1) (Fm m n) := by
  intro i
  have h1 := h (i + 1)
  rwa [show k + ((i + 1 : Nat) : Int) = k + 1 + (i : Int) by omega] at h1

theorem DigM.cons {m : Nat} {t : Int → Nat} {k : Int} {n : Nat} (h0 : t k = n % m)
    (h : DigM m t (k + 1) (Fm m n)) : DigM m t k n := by
  intro i
  cases i with
  | zero =>
    rw [show k + ((0 : Nat) : Int) = k by omega]
    exact h0
  | succ i =>
    rw [show k + ((i + 1 : Nat) : Int) = k + 1 + (i : Int) by omega]
    exact h i

theorem DigM.congr {m : Nat} {t t' : Int → Nat} {k : Int} {n : Nat} (h : DigM m t k n)
    (he : ∀ x, k ≤ x → t' x = t x) : DigM m t' k n := by
  intro i
  rw [he _ (by omega)]
  exact h i

/-- **One sweep.** The head enters `k` from the left in state `B`; after `j` moves it is back on
    `k - 1` in state `A`. In between it stays on the cells `≥ k`, the cells left of `k` are unchanged,
    and the cells from `k` on change from `n` to `n + 1`. The entries into cell `k + 1 + i` during the
    sweep are `Fit m (i+1) (n+1) - Fit m (i+1) n`. -/
theorem ctrM_inc {m : Nat} (hm : 2 ≤ m) (n : Nat) : ∀ (k : Int) (t : Int → Nat), DigM m t k n →
    ∃ (j : Nat) (t' : Int → Nat), qrun (ctrM m) j ⟨1, k, t⟩ = some ⟨0, k - 1, t'⟩ ∧
      DigM m t' k (n + 1) ∧ (∀ x, x < k → t' x = t x) ∧
      (∀ i, i < j → k ≤ QP (ctrM m) ⟨1, k, t⟩ i) ∧
      (∀ i : Nat, QEnt (ctrM m) ⟨1, k, t⟩ (k + 1 + i) j + Fit m (i + 1) n = Fit m (i + 1) (n + 1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k t hD
    have h0 := hD.head
    have hlt : n % m < m := Nat.mod_lt n (by omega)
    by_cases hn : n % m = 0
    · -- the symbol is 0: write 1 and turn back
      have hF := Fm_succ_zero (show 1 ≤ m by omega) hn
      have hs := ctrM_B0 (show 1 ≤ m by omega) (h0.trans hn)
      refine ⟨1, write t k 1, qrun_one hs, ?_, ?_, ?_, ?_⟩
      · refine DigM.cons ?_ ?_
        · rw [write_at, Nat.add_mod, hn, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        · rw [hF]
          exact hD.tail.congr fun x hx => write_off _ _ _ (by omega)
      · intro x hx; exact write_off _ _ _ (by omega)
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact Int.le_refl _
      · intro i
        rw [QEnt_one hs, if_neg (by simp only; omega)]
        show 0 + Fit m i (Fm m n) = Fit m i (Fm m (n + 1))
        rw [hF, Nat.zero_add]
    · -- the symbol is not 0: go right, sweep from the next cell on, and add 1 on the way back
      have hF := Fm_succ_ne (show 1 ≤ m by omega) hn
      obtain ⟨j, t', h1, h2, h3, h4, h5⟩ :=
        ih (Fm m n) (Fm_lt (by omega) hn) (k + 1) t hD.tail
      have hB : qstep (ctrM m) ⟨1, k, t⟩ = some ⟨1, k + 1, t⟩ :=
        ctrM_Bs (by rw [h0]; exact hn) (by rw [h0]; exact hlt)
      have hk : t' k = n % m := by rw [h3 k (by omega), h0]
      rw [show k + 1 - 1 = k by omega] at h1
      have hA : qstep (ctrM m) ⟨0, k, t'⟩ = some ⟨0, k - 1, write t' k ((t' k + 1) % m)⟩ :=
        ctrM_As (by rw [hk]; exact hn) (by rw [hk]; exact hlt)
      have r1 := qrun_one hB
      have r2 : qrun (ctrM m) (1 + j) ⟨1, k, t⟩ = some ⟨0, k, t'⟩ := (qrun_from r1 j).trans h1
      have a1 : QAlive (ctrM m) ⟨1, k + 1, t⟩ j := by unfold QAlive; rw [h1]; simp
      have a2 : QAlive (ctrM m) ⟨0, k, t'⟩ 1 := by unfold QAlive; rw [qrun_one hA]; simp
      refine ⟨1 + j + 1, _, (qrun_from r2 1).trans (qrun_one hA), ?_, ?_, ?_, ?_⟩
      · refine DigM.cons ?_ ?_
        · rw [write_at, hk, Nat.mod_add_mod]
        · rw [hF]
          exact h2.congr fun x hx => write_off _ _ _ (by omega)
      · intro x hx
        rw [write_off _ _ _ (by omega)]; exact h3 x (by omega)
      · intro i hi
        by_cases hi0 : i = 0
        · subst hi0; exact Int.le_refl _
        · by_cases hij : i = 1 + j
          · rw [hij, QP_of_qrun r2]; exact Int.le_refl _
          · obtain ⟨i', rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
            rw [QP_shift r1 (QAlive_le a1 (by omega))]
            have := h4 i' (by omega)
            omega
      · intro i
        rw [QEnt_shift r2 _ 1 a2, QEnt_shift r1 _ j a1, QEnt_one hB, QEnt_one hA,
          if_neg (c := (k = _ ∧ k - 1 = _)) (by omega)]
        show _ + Fit m i (Fm m n) = Fit m i (Fm m (n + 1))
        rw [hF]
        cases i with
        | zero =>
          rw [QEnt_inside j (fun i hi => by have := h4 i hi; omega), if_pos (by simp only; omega)]
          show 1 + 0 + 0 + Fm m n = Fm m n + 1
          omega
        | succ i =>
          have h6 := h5 i
          rw [show k + 1 + 1 + (i : Int) = k + 1 + ((i + 1 : Nat) : Int) by omega] at h6
          rw [if_neg (by simp only; omega)]
          omega

/-! ## 5. The machine started on the blank tape -/

/-- The `r`-th entry into cell `0` takes place at move `s + 1`, the head stays on the cells `x ≥ 0`
    until move `T`, and at time `T` it is back on cell `-1`; then cell `x ≥ 0` has been entered
    `Fit m x r` times. -/
structure CtrMRound (m r s T : Nat) : Prop where
  lt : s < T
  entry : QEntStep (ctrM m) ctrC 0 s
  count : QEnt (ctrM m) ctrC 0 (s + 1) = r
  inside : ∀ t, s < t → t < T → 0 ≤ QP (ctrM m) ctrC t
  back : ∃ tp, qrun (ctrM m) T ctrC = some ⟨0, -1, tp⟩ ∧ DigM m tp 0 r ∧ tp (-1) = 0
  counts : ∀ x : Nat, QEnt (ctrM m) ctrC x T = Fit m x r

theorem ctrM_next {m : Nat} (hm : 2 ≤ m) {n T : Nat} {tp : Int → Nat}
    (hrun : qrun (ctrM m) T ctrC = some ⟨0, -1, tp⟩) (hD : DigM m tp 0 n) (hb : tp (-1) = 0)
    (hc : ∀ x : Nat, QEnt (ctrM m) ctrC x T = Fit m x n) : ∃ T', CtrMRound m (n + 1) T T' := by
  have hA : qstep (ctrM m) ⟨0, -1, tp⟩ = some ⟨1, 0, tp⟩ := ctrM_A0 (by omega) hb
  obtain ⟨j, t', h1, h2, h3, h4, h5⟩ := ctrM_inc hm n 0 tp hD
  have r1 : qrun (ctrM m) (T + 1) ctrC = some ⟨1, 0, tp⟩ := (qrun_from hrun 1).trans (qrun_one hA)
  have a1 : QAlive (ctrM m) ⟨1, 0, tp⟩ j := by unfold QAlive; rw [h1]; simp
  have a0 : QAlive (ctrM m) ⟨0, -1, tp⟩ 1 := by unfold QAlive; rw [qrun_one hA]; simp
  have hent : QEntStep (ctrM m) ctrC 0 T := ⟨by rw [QP_of_qrun hrun]; rfl, QP_of_qrun r1⟩
  have hc0 : QEnt (ctrM m) ctrC 0 T = n := hc 0
  refine ⟨T + 1 + j, by omega, hent, by rw [QEnt_succ_of _ _ _ _ hent, hc0], ?_,
    ⟨t', (qrun_from r1 j).trans h1, h2, by rw [h3 (-1) (by omega), hb]⟩, ?_⟩
  · intro t ht1 ht2
    obtain ⟨i, rfl⟩ : ∃ i, t = T + 1 + i := ⟨t - (T + 1), by omega⟩
    rw [QP_shift r1 (QAlive_le a1 (by omega))]
    exact h4 i (by omega)
  · intro x
    rw [QEnt_shift r1 _ j a1, QEnt_shift hrun _ 1 a0, QEnt_one hA, hc x]
    cases x with
    | zero =>
      rw [if_pos (by simp), QEnt_inside j (fun i hi => by have := h4 i hi; simpa using this)]
      rfl
    | succ i =>
      have h6 := h5 i
      rw [show (0 : Int) + 1 + (i : Int) = ((i + 1 : Nat) : Int) by omega] at h6
      rw [if_neg (by simp only; omega)]
      omega

theorem ctrM_round {m : Nat} (hm : 2 ≤ m) (r : Nat) : ∃ s T, CtrMRound m (r + 1) s T := by
  induction r with
  | zero =>
    obtain ⟨T, h⟩ := ctrM_next hm (n := 0) (T := 0) (tp := fun _ => 0) rfl
      (by intro i; rw [Fit_zero (by omega)]; simp) rfl
      (by intro x; rw [Fit_zero (by omega)]; rfl)
    exact ⟨0, T, h⟩
  | succ r ih =>
    obtain ⟨s, T, h⟩ := ih
    obtain ⟨tp, a, b, c⟩ := h.back
    obtain ⟨T', h'⟩ := ctrM_next hm a b c h.counts
    exact ⟨T, T', h'⟩

/-- **The machine `ctrM m`, `m ≥ 2`.** For every `r ≥ 1` the head returns from its `r`-th entry into
    cell `0`: the entry is move `s + 1`, and the head is on cells `x ≥ 0` until it is back on cell `-1`
    after `T` moves. At that time `e(x+1) + ⌈e(x)/m⌉ = e(x)` for every `x ≥ 0`, and the rightmost cell
    visited is the largest `δ` with `D δ ≤ r`. -/
theorem ctrM_counter {m : Nat} (hm : 2 ≤ m) (r : Nat) (hr : 1 ≤ r) : ∃ s T, s < T ∧
    QAlive (ctrM m) ctrC T ∧ QEntStep (ctrM m) ctrC 0 s ∧ QEnt (ctrM m) ctrC 0 (s + 1) = r ∧
    (∀ t, s < t → t < T → 0 ≤ QP (ctrM m) ctrC t) ∧ QP (ctrM m) ctrC T = -1 ∧
    QEnt (ctrM m) ctrC 0 T = r ∧
    (∀ x : Int, 0 ≤ x → QEnt (ctrM m) ctrC (x + 1) T + (QEnt (ctrM m) ctrC x T + m - 1) / m =
      QEnt (ctrM m) ctrC x T) ∧
    ∃ d : Nat, (Dseq m d ≤ r ∧ ∀ d', Dseq m d' ≤ r → d' ≤ d) ∧
      (∀ t, t ≤ T → QP (ctrM m) ctrC t ≤ d) ∧ ∃ t, t ≤ T ∧ QP (ctrM m) ctrC t = d := by
  obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨s, T, h⟩ := ctrM_round hm r
  obtain ⟨tp, a, _, _⟩ := h.back
  have hA : QAlive (ctrM m) ctrC T := by unfold QAlive; rw [a]; simp
  obtain ⟨d, hd, hmax⟩ := exists_max_Dseq hm hr
  refine ⟨s, T, h.lt, hA, h.entry, h.count, h.inside, QP_of_qrun a, h.counts 0, ?_,
    d, ⟨hd, hmax⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    have e := h.counts (i + 1)
    rw [Fit_succ] at e
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, e, h.counts i]
    exact Fm_add (by omega) _
  · intro t ht
    refine Classical.byContradiction fun hn => ?_
    have h1 := QEnt_of_ge (tbl := ctrM m) (c := ctrC) (x := ((d + 1 : Nat) : Int))
      (by show (-1 : Int) < _; omega) t (QAlive_le hA ht) (by omega)
    have h2 := QEnt_mono (tbl := ctrM m) (c := ctrC) (x := ((d + 1 : Nat) : Int)) (a := t) (T - t)
    rw [show t + (T - t) = T by omega, h.counts] at h2
    have := hmax (d + 1) ((Dseq_le_iff hm _ _).2 (by omega))
    omega
  · exact at_of_QEnt T (by rw [h.counts]; exact (Dseq_le_iff hm _ _).1 hd)

/-! ## 6. The bound -/

/-- **The exact depth bound, for every reversible table with two states.** If the cells from `k` on
    are blank, the head starts to the left of `k`, is to the left of `k` after `T` moves, and has been
    on `k + d` or farther right by then, then `D d ≤ e(k)`. -/
theorem qsweep_depth_exact_rev2 (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (hm : 2 ≤ nsym) {c : QConf} (hst : c.st = q₀ ∨ c.st = q₁) {T : Nat} (hA : QAlive tbl c T) :
    ∀ (d : Nat) (k : Int), (∀ x, k ≤ x → c.tape x = 0) → c.pos < k → QP tbl c T < k →
      QReach tbl c T (k + d) → Dseq nsym d ≤ QEnt tbl c k T := by
  intro d
  induction d with
  | zero =>
    intro k _ h0 _ ⟨t, ht, htk⟩
    have h1 := QEnt_of_ge h0 t (QAlive_le hA ht) (by simpa using htk)
    have h2 := QEnt_mono (tbl := tbl) (c := c) (x := k) (a := t) (T - t)
    rw [show t + (T - t) = T by omega] at h2
    exact Nat.le_trans h1 h2
  | succ d ih =>
    intro k hblank h0 hT ⟨t, ht, htk⟩
    have h1 := ih (k + 1) (fun x hx => hblank x (by omega)) (by omega) (by omega)
      ⟨t, ht, by omega⟩
    have h2 := qsweep_step_sharp_rev2 tbl hrev q₀ q₁ hstates hcl (by omega) hst hA k hblank h0 hT
    exact (le_Fm_iff hm _ _).1 (by unfold Fm; omega)

/-- **The bound is attained** for every `m ≥ 2` and every depth `d`: at some time `T` all hypotheses
    of `qsweep_depth_exact_rev2` hold for `ctrM m` and `k = 0`, and `e(0) = D d`. -/
theorem ctrM_attains {m : Nat} (hm : 2 ≤ m) (d : Nat) : ∃ T, QAlive (ctrM m) ctrC T ∧
    (∀ x, (0 : Int) ≤ x → ctrC.tape x = 0) ∧ ctrC.pos < 0 ∧ QP (ctrM m) ctrC T < 0 ∧
    QReach (ctrM m) ctrC T (0 + d) ∧ QEnt (ctrM m) ctrC 0 T = Dseq m d := by
  obtain ⟨s, T, _, hA, _, _, _, hP, hE, _, d', ⟨_, hmax⟩, _, t, ht, htd⟩ :=
    ctrM_counter hm (Dseq m d) (by have := lt_Dseq hm d; omega)
  have := hmax d (Nat.le_refl _)
  exact ⟨T, hA, fun _ _ => rfl, by decide, by rw [hP]; decide, ⟨t, ht, by omega⟩, hE⟩

/-- The table is reversible and deterministic, its next states are `0` and `1`, and a rule
    that reads a symbol below `m` writes a symbol below `m`. -/
theorem ctrM_table {m : Nat} (hm : 2 ≤ m) : reversible (ctrM m) = true ∧
    deterministic (ctrM m) = true ∧ (∀ r ∈ ctrM m, r.q = 0 ∨ r.q = 1) ∧ QClosed (ctrM m) m :=
  ⟨ctrM_reversible m, ctrM_deterministic m, ctrM_states m, ctrM_closed hm⟩

end URTM.TwoState
