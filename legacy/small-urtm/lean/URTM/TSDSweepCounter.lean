/-
  The binary counter that attains the sharp sweep depth bound for two symbols. Handwritten.

  The table is `ctrTbl` (`TSDSweepSharp.lean`), with states `A = 0` and `B = 1`, started in state `A`
  on cell `-1` of the blank tape (`ctrC`):

      A0 -> 0 R B,  A1 -> 0 L A,  B0 -> 1 L A,  B1 -> 1 R B.

  * `ctr_inc`     : one sweep into the half-line `[k, ∞)` adds 1 to the binary number written there
                    (least significant digit on cell `k`).
  * `ctr_counter` : for every `r ≥ 1` the head returns from its `r`-th entry into cell `0`, and the
                    rightmost cell that it has visited by then is `⌊log₂ r⌋`.
  * `ctr_attains` : for every `d` the bound `2 ^ d ≤ e(0)` of `qsweep_depth_sharp_rev2` (two symbols)
                    is an equality at some time at which all its hypotheses hold.
-/
import URTM.TSDSweepSharp

namespace URTM.TwoState

/-- The cells `k, k+1, …` contain the binary digits of `n`, the least significant one on `k`. -/
def Digits (t : Int → Nat) (k : Int) (n : Nat) : Prop := ∀ i : Nat, t (k + i) = n / 2 ^ i % 2

theorem Digits.head {t : Int → Nat} {k : Int} {n : Nat} (h : Digits t k n) : t k = n % 2 := by
  have := h 0
  simpa using this

theorem Digits.tail {t : Int → Nat} {k : Int} {n : Nat} (h : Digits t k n) :
    Digits t (k + 1) (n / 2) := by
  intro i
  have h1 := h (i + 1)
  have e : k + ((i + 1 : Nat) : Int) = k + 1 + (i : Int) := by omega
  rw [e] at h1
  rw [h1, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem Digits.cons {t : Int → Nat} {k : Int} {n : Nat} (h0 : t k = n % 2)
    (h : Digits t (k + 1) (n / 2)) : Digits t k n := by
  intro i
  cases i with
  | zero => simpa using h0
  | succ i =>
    have h1 := h i
    have e : k + ((i + 1 : Nat) : Int) = k + 1 + (i : Int) := by omega
    rw [e, h1, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem Digits.congr {t t' : Int → Nat} {k : Int} {n : Nat} (h : Digits t k n)
    (he : ∀ x, k ≤ x → t' x = t x) : Digits t' k n := by
  intro i
  rw [he _ (by omega)]
  exact h i

theorem ctr_A0 {p : Int} {t : Int → Nat} (h : t p = 0) :
    qstep ctrTbl ⟨0, p, t⟩ = some ⟨1, p + 1, write t p 0⟩ := by
  simp [qstep, h, ctrTbl, find?, move]

theorem ctr_A1 {p : Int} {t : Int → Nat} (h : t p = 1) :
    qstep ctrTbl ⟨0, p, t⟩ = some ⟨0, p - 1, write t p 0⟩ := by
  simp [qstep, h, ctrTbl, find?, move]

theorem ctr_B0 {p : Int} {t : Int → Nat} (h : t p = 0) :
    qstep ctrTbl ⟨1, p, t⟩ = some ⟨0, p - 1, write t p 1⟩ := by
  simp [qstep, h, ctrTbl, find?, move]

theorem ctr_B1 {p : Int} {t : Int → Nat} (h : t p = 1) :
    qstep ctrTbl ⟨1, p, t⟩ = some ⟨1, p + 1, write t p 1⟩ := by
  simp [qstep, h, ctrTbl, find?, move]

theorem log2_two_mul' {n : Nat} (h : 1 ≤ n) : Nat.log2 (2 * n) = Nat.log2 n + 1 :=
  Nat.log2_two_mul (by omega)

/-- **One sweep is one increment.** The head enters `k` from the left in state `B`; after `j` moves it
    is back on `k - 1` in state `A`, the number on `k, k+1, …` has grown by one, the cells left of `k`
    are unchanged, and in between the head has been on the cells from `k` to `k + ⌊log₂ (n+1)⌋` only.
    If `n + 1 = 2 ^ d`, it has been on `k + d`. -/
theorem ctr_inc (n : Nat) : ∀ (k : Int) (t : Int → Nat), Digits t k n →
    ∃ (j : Nat) (t' : Int → Nat), qrun ctrTbl j ⟨1, k, t⟩ = some ⟨0, k - 1, t'⟩ ∧
      Digits t' k (n + 1) ∧ (∀ x, x < k → t' x = t x) ∧
      (∀ i, i < j → ∃ y, qrun ctrTbl i ⟨1, k, t⟩ = some y ∧ k ≤ y.pos ∧
        y.pos ≤ k + (Nat.log2 (n + 1) : Nat)) ∧
      (∀ d : Nat, n + 1 = 2 ^ d → ∃ i, i < j ∧ ∃ y, qrun ctrTbl i ⟨1, k, t⟩ = some y ∧ y.pos = k + d) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k t hD
    have h0 := hD.head
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · -- the lowest digit is 0: write 1 and turn back
      rw [hn] at h0
      refine ⟨1, write t k 1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [qrun_succ_some _ _ (ctr_B0 h0)]; rfl
      · refine Digits.cons (by rw [write_at]; omega) ?_
        have e : (n + 1) / 2 = n / 2 := by omega
        rw [e]
        exact hD.tail.congr fun x hx => write_off _ _ _ (by omega)
      · intro x hx; exact write_off _ _ _ (by omega)
      · intro i hi
        obtain rfl : i = 0 := by omega
        exact ⟨_, rfl, Int.le_refl _, by simp only; omega⟩
      · intro d hd
        cases d with
        | zero => exact ⟨0, by omega, _, rfl, by simp⟩
        | succ d => rw [Nat.pow_succ] at hd; omega
    · -- the lowest digit is 1: go right, increment the rest, and write 0 on the way back
      rw [hn] at h0
      have hs : write t k 1 = t := by
        funext x
        by_cases hx : x = k
        · rw [hx, write_at, h0]
        · exact write_off _ _ _ hx
      obtain ⟨j, t', h1, h2, h3, h4, h5⟩ := ih (n / 2) (by omega) (k + 1) t hD.tail
      have hB : qstep ctrTbl ⟨1, k, t⟩ = some ⟨1, k + 1, t⟩ := by rw [ctr_B1 h0, hs]
      have hk : t' k = 1 := by rw [h3 k (by omega), h0]
      have e2 : k + 1 - 1 = k := by omega
      rw [e2] at h1
      have hrun : qrun ctrTbl (j + 1) ⟨1, k, t⟩ = some ⟨0, k, t'⟩ := by
        rw [qrun_succ_some _ _ hB]; exact h1
      have hlog : Nat.log2 (n + 1) = Nat.log2 (n / 2 + 1) + 1 := by
        rw [show n + 1 = 2 * (n / 2 + 1) by omega]; exact log2_two_mul' (by omega)
      refine ⟨j + 2, write t' k 0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show j + 2 = (j + 1) + 1 from rfl, qrun_add, hrun]
        show qrun ctrTbl 1 _ = _
        rw [qrun_succ_some _ _ (ctr_A1 hk)]; rfl
      · refine Digits.cons (by rw [write_at]; omega) ?_
        rw [show (n + 1) / 2 = n / 2 + 1 by omega]
        exact h2.congr fun x hx => write_off _ _ _ (by omega)
      · intro x hx
        rw [write_off _ _ _ (by omega)]; exact h3 x (by omega)
      · intro i hi
        cases i with
        | zero => exact ⟨_, rfl, Int.le_refl _, by simp only; omega⟩
        | succ i =>
          by_cases hij : i < j
          · obtain ⟨y, a, b, c⟩ := h4 i hij
            exact ⟨y, by rw [qrun_succ_some _ _ hB]; exact a, by omega, by omega⟩
          · obtain rfl : i = j := by omega
            exact ⟨_, hrun, Int.le_refl _, by simp only; omega⟩
      · intro d hd
        cases d with
        | zero => rw [Nat.pow_zero] at hd; omega
        | succ d =>
          rw [Nat.pow_succ] at hd
          obtain ⟨i, hi, y, a, b⟩ := h5 d (by omega)
          exact ⟨i + 1, by omega, y, by rw [qrun_succ_some _ _ hB]; exact a, by omega⟩

theorem QP_of_qrun {tbl : List Quint} {c y : QConf} {n : Nat} (h : qrun tbl n c = some y) :
    QP tbl c n = y.pos := by simp [QP, qtr, h]

/-- The `r`-th entry into cell `0` takes place at move `s + 1`, the head stays on the cells `x ≥ 0`
    until move `T`, and at time `T` it is back on cell `-1`; the cells `0, 1, …` then contain `r`. -/
structure CtrRound (r s T : Nat) : Prop where
  lt : s < T
  entry : QEntStep ctrTbl ctrC 0 s
  count : QEnt ctrTbl ctrC 0 (s + 1) = r
  inside : ∀ t, s < t → t < T → 0 ≤ QP ctrTbl ctrC t
  back : ∃ tp, qrun ctrTbl T ctrC = some ⟨0, -1, tp⟩ ∧ Digits tp 0 r ∧ tp (-1) = 0
  count' : QEnt ctrTbl ctrC 0 T = r
  le : ∀ t, t ≤ T → QP ctrTbl ctrC t ≤ (Nat.log2 r : Nat)
  reach : ∀ d : Nat, 2 ^ d ≤ r → ∃ t, t ≤ T ∧ QP ctrTbl ctrC t = d

/-- From the head on `-1` with the number `n` on the tape, the next round. -/
theorem ctr_next {n T : Nat} {tp : Int → Nat} (hrun : qrun ctrTbl T ctrC = some ⟨0, -1, tp⟩)
    (hD : Digits tp 0 n) (hb : tp (-1) = 0) (hcnt : QEnt ctrTbl ctrC 0 T = n)
    (hle : ∀ t, t ≤ T → QP ctrTbl ctrC t ≤ (Nat.log2 n : Nat))
    (hreach : ∀ d : Nat, 2 ^ d ≤ n → ∃ t, t ≤ T ∧ QP ctrTbl ctrC t = d) :
    ∃ T', CtrRound (n + 1) T T' := by
  have hw : write tp (-1) 0 = tp := by
    funext x
    by_cases hx : x = -1
    · rw [hx, write_at, hb]
    · exact write_off _ _ _ hx
  have hA : qstep ctrTbl ⟨0, -1, tp⟩ = some ⟨1, 0, tp⟩ := by
    rw [ctr_A0 hb, hw]; rfl
  obtain ⟨j, t', h1, h2, h3, h4, h5⟩ := ctr_inc n 0 tp hD
  have hat : ∀ i, qrun ctrTbl (T + 1 + i) ctrC = qrun ctrTbl i ⟨1, 0, tp⟩ := by
    intro i
    rw [Nat.add_assoc, qrun_add, hrun, Nat.add_comm 1 i]
    exact qrun_succ_some _ _ hA
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at h1; simp [qrun] at h1
    · exact e
  have hin : ∀ i, i < j → 0 ≤ QP ctrTbl ctrC (T + 1 + i) ∧
      QP ctrTbl ctrC (T + 1 + i) ≤ (Nat.log2 (n + 1) : Nat) := by
    intro i hi
    obtain ⟨y, a, b, c⟩ := h4 i hi
    rw [QP_of_qrun ((hat i).trans a)]
    exact ⟨b, by omega⟩
  have hPT : QP ctrTbl ctrC T = -1 := QP_of_qrun hrun
  have hP1 : QP ctrTbl ctrC (T + 1) = 0 := QP_of_qrun ((hat 0).trans rfl)
  have hent : QEntStep ctrTbl ctrC 0 T := ⟨by rw [hPT]; rfl, hP1⟩
  have hc : ∀ i, i ≤ j → QEnt ctrTbl ctrC 0 (T + 1 + i) = n + 1 := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.add_zero, QEnt_succ_of _ _ _ _ hent, hcnt]
    | succ i ih =>
      intro hi
      have hno : ¬ QEntStep ctrTbl ctrC 0 (T + 1 + i) := by
        intro he
        have := (hin i (by omega)).1
        have := he.1
        omega
      rw [← Nat.add_assoc, QEnt_succ_not _ _ _ _ hno]
      exact ih (by omega)
  have hend := (hat j).trans h1
  have hPend : QP ctrTbl ctrC (T + 1 + j) = -1 := QP_of_qrun hend
  have hlog : Nat.log2 n ≤ Nat.log2 (n + 1) := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e]; simp
    · exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  refine ⟨T + 1 + j, by omega, hent, hc 0 (by omega), ?_, ⟨t', hend, h2, ?_⟩, hc j (by omega), ?_, ?_⟩
  · intro t ht1 ht2
    have := (hin (t - (T + 1)) (by omega)).1
    rwa [show T + 1 + (t - (T + 1)) = t by omega] at this
  · rw [h3 (-1) (by omega), hb]
  · intro t ht
    by_cases ht1 : t ≤ T
    · have := hle t ht1
      omega
    · by_cases ht2 : t = T + 1 + j
      · rw [ht2, hPend]; omega
      · have := (hin (t - (T + 1)) (by omega)).2
        rwa [show T + 1 + (t - (T + 1)) = t by omega] at this
  · intro d hd
    by_cases hdn : 2 ^ d ≤ n
    · obtain ⟨t, a, b⟩ := hreach d hdn
      exact ⟨t, by omega, b⟩
    · obtain ⟨i, hi, y, a, b⟩ := h5 d (by omega)
      exact ⟨T + 1 + i, by omega, by rw [QP_of_qrun ((hat i).trans a), b]; omega⟩

theorem ctr_round (r : Nat) : ∃ s T, CtrRound (r + 1) s T := by
  induction r with
  | zero =>
    obtain ⟨T, h⟩ := ctr_next (n := 0) (T := 0) (tp := fun _ => 0) rfl
      (by intro i; simp) rfl rfl
      (by
        intro t ht
        obtain rfl : t = 0 := by omega
        decide)
      (by
        intro d hd
        have := Nat.two_pow_pos d
        omega)
    exact ⟨0, T, h⟩
  | succ r ih =>
    obtain ⟨s, T, h⟩ := ih
    obtain ⟨tp, a, b, c⟩ := h.back
    obtain ⟨T', h'⟩ := ctr_next a b c h.count' h.le h.reach
    exact ⟨T, T', h'⟩

/-- **The counter.** For every `r ≥ 1` the head returns from its `r`-th entry into cell `0`: the entry
    is move `s + 1`, the head is on cells `x ≥ 0` until it is back on cell `-1` after `T` moves. The
    rightmost cell visited during these `T` moves is `⌊log₂ r⌋`. -/
theorem ctr_counter (r : Nat) (hr : 1 ≤ r) : ∃ s T, s < T ∧ QAlive ctrTbl ctrC T ∧
    QEntStep ctrTbl ctrC 0 s ∧ QEnt ctrTbl ctrC 0 (s + 1) = r ∧
    (∀ t, s < t → t < T → 0 ≤ QP ctrTbl ctrC t) ∧ QP ctrTbl ctrC T = -1 ∧
    QEnt ctrTbl ctrC 0 T = r ∧
    (∀ t, t ≤ T → QP ctrTbl ctrC t ≤ (Nat.log2 r : Nat)) ∧
    ∃ t, t ≤ T ∧ QP ctrTbl ctrC t = (Nat.log2 r : Nat) := by
  obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  obtain ⟨s, T, h⟩ := ctr_round r
  obtain ⟨tp, a, _, _⟩ := h.back
  exact ⟨s, T, h.lt, by unfold QAlive; rw [a]; simp, h.entry, h.count, h.inside, QP_of_qrun a,
    h.count', h.le, h.reach _ (Nat.log2_self_le (by omega))⟩

/-- The table is reversible and deterministic, and its symbols are below `m` for every `m ≥ 2`. -/
theorem ctr_table : reversible ctrTbl = true ∧ deterministic ctrTbl = true ∧
    ∀ m, 2 ≤ m → QClosed ctrTbl m := by
  refine ⟨by decide, by decide, fun m hm => ?_⟩
  have h2 : ∀ r ∈ ctrTbl, r.t < 2 := by decide
  intro r hr _
  exact Nat.lt_of_lt_of_le (h2 r hr) hm

/-- **The bound for two symbols is attained for every depth.** At some time `T` all hypotheses of
    `qsweep_depth_sharp_rev2` hold for `ctrTbl`, `k = 0` and `d`, and `e(0) = 2 ^ d`. -/
theorem ctr_attains (d : Nat) : ∃ T, QAlive ctrTbl ctrC T ∧ (∀ x, (0 : Int) ≤ x → ctrC.tape x = 0) ∧
    ctrC.pos < 0 ∧ QP ctrTbl ctrC T < 0 ∧ QReach ctrTbl ctrC T (0 + d) ∧
    QEnt ctrTbl ctrC 0 T = 2 ^ d := by
  obtain ⟨s, T, _, hA, _, _, _, hP, hE, _, t, ht, htd⟩ := ctr_counter (2 ^ d) (Nat.two_pow_pos d)
  rw [Nat.log2_two_pow] at htd
  exact ⟨T, hA, fun _ _ => rfl, by decide, by rw [hP]; decide, ⟨t, ht, by omega⟩, hE⟩

end URTM.TwoState
