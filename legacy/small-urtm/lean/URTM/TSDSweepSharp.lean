/-
  Sharp form of the sweep bound for two-state reversible machines.

  `TSDSweep` shows `Ent (k+1) T + Ent k T / (2·nsym) ≤ Ent k T` and `2 ^ (d / (4·nsym)) ≤ Ent k T`.
  Here only the visits that arrive from the left (the "R-points") are counted. A period of the clock
  of a cell contains at most `nsym` of them, which gives

    * `AliveRun.sweep_step_sharp`  : `Ent (k+1) T + ⌈Ent k T / nsym⌉ ≤ Ent k T`
    * `AliveRun.sweep_depth_sharp` : `nsym ^ d ≤ (nsym - 1) ^ d * Ent k T`
      if the head has reached the cell `k + d` by time `T`

  and the same for quintuple tables: `qsweep_step_sharp_rev2`, `qsweep_depth_sharp_rev2`.
  `⌈a / b⌉` is written `(a + b - 1) / b`.
-/
import URTM.TSDSweepTable

namespace URTM.TwoState

/-! ## Counting the R-points of an orbit -/

/-- The symbols of the R-points among the first `N` points of the orbit. -/
def rlist (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) : Nat → List Nat
  | 0 => []
  | N + 1 =>
    match oorb G q₀ N with
    | some (Dir.R, s) => s :: rlist G q₀ N
    | _ => rlist G q₀ N

/-- The contribution of one point to the number of R-points. -/
def rone : Option (Dir × Nat) → Nat
  | some (Dir.R, _) => 1
  | _ => 0

/-- The number of R-points among the first `N` points of the orbit. -/
def rcnt (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => rcnt G q₀ N + rone (oorb G q₀ N)

theorem rlist_length (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) :
    ∀ N, (rlist G q₀ N).length = rcnt G q₀ N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold rlist rcnt
    rcases h : oorb G q₀ N with _ | ⟨d, s⟩
    · simp [rone, ih]
    · cases d <;> simp [rone, ih]

theorem mem_rlist (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (s : Nat) :
    ∀ N, s ∈ rlist G q₀ N → ∃ i, i < N ∧ oorb G q₀ i = some (Dir.R, s) := by
  intro N
  induction N with
  | zero => intro h; exact absurd h (by simp [rlist])
  | succ N ih =>
    intro h
    unfold rlist at h
    have go : s ∈ rlist G q₀ N → ∃ i, i < N + 1 ∧ oorb G q₀ i = some (Dir.R, s) := fun h' => by
      obtain ⟨i, h1, h2⟩ := ih h'
      exact ⟨i, by omega, h2⟩
    rcases ho : oorb G q₀ N with _ | ⟨d, s'⟩
    · rw [ho] at h; exact go h
    · cases d with
      | L => rw [ho] at h; exact go h
      | Z => rw [ho] at h; exact go h
      | R =>
        rw [ho] at h
        rcases List.mem_cons.mp h with h | h
        · subst h; exact ⟨N, by omega, ho⟩
        · exact go h

/-- If the first `N` points are distinct, the listed symbols are distinct. -/
theorem rlist_nodup (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) :
    ∀ N, (∀ i j, i < j → j < N → oorb G q₀ j ≠ none → oorb G q₀ i ≠ oorb G q₀ j) →
      (rlist G q₀ N).Nodup := by
  intro N
  induction N with
  | zero => intro _; exact List.nodup_nil
  | succ N ih =>
    intro hd
    have IH := ih (fun i j h1 h2 h3 => hd i j h1 (by omega) h3)
    unfold rlist
    rcases ho : oorb G q₀ N with _ | ⟨d, s⟩
    · exact IH
    · cases d with
      | L => exact IH
      | Z => exact IH
      | R =>
        refine List.nodup_cons.mpr ⟨fun hm => ?_, IH⟩
        obtain ⟨i, h1, h2⟩ := mem_rlist G q₀ s N hm
        exact hd i N h1 (by omega) (by rw [ho]; simp) (by rw [h2, ho])

/-- A list of distinct numbers below `n` has length at most `n`. -/
theorem nodup_length_le : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ h
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l => exact absurd (h a (by simp)) (by omega)
  | succ n ih =>
    intro l hn h
    have h1 : (l.erase n).length ≤ n := by
      refine ih _ (hn.erase n) (fun x hx => ?_)
      have hx' := (List.Nodup.mem_erase_iff hn).mp hx
      have := h x hx'.2
      have := hx'.1
      omega
    by_cases hm : n ∈ l
    · have := List.length_erase_of_mem hm; omega
    · rw [List.erase_of_not_mem hm] at h1; omega

theorem rcnt_mono (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (a : Nat) :
    ∀ b, rcnt G q₀ a ≤ rcnt G q₀ (a + b) := by
  intro b
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih => show _ ≤ rcnt G q₀ (a + b) + _; omega

theorem rcnt_shift (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (p : Nat)
    (hp : oorb G q₀ p = some q₀) :
    ∀ b, rcnt G q₀ (p + b) = rcnt G q₀ p + rcnt G q₀ b := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    have h := oorb_per G q₀ p hp 1 b
    rw [Nat.one_mul] at h
    show rcnt G q₀ (p + b) + rone (oorb G q₀ (p + b)) = _ + (rcnt G q₀ b + rone (oorb G q₀ b))
    rw [ih, h]; omega

theorem rcnt_mul (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (p : Nat)
    (hp : oorb G q₀ p = some q₀) :
    ∀ m s, rcnt G q₀ (m * p + s) = m * rcnt G q₀ p + rcnt G q₀ s := by
  intro m
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    intro s
    rw [show (m + 1) * p + s = p + (m * p + s) by rw [Nat.add_mul, Nat.one_mul]; omega,
      rcnt_shift G q₀ p hp, ih, Nat.add_mul, Nat.one_mul]
    omega

/-- **At most `nsym` R-points before the first return**: if the orbit of `(R, 0)` does not return to
    its first point at the times `1, …, N - 1`, its first `N` points contain at most `nsym` R-points. -/
theorem rcnt_le_nsym {π : Rule} (hZ : NoZ π) (hrev : Rev π) {nsym : Nat} (hcl : Closed π nsym)
    (hpos : 0 < nsym) (N : Nat)
    (hno : ∀ i, 1 ≤ i → i < N → oorb (clk π) (Dir.R, 0) i ≠ some (Dir.R, 0)) :
    rcnt (clk π) (Dir.R, 0) N ≤ nsym := by
  rw [← rlist_length]
  refine nodup_length_le nsym _ (rlist_nodup _ _ N ?_) (fun s hs => ?_)
  · intro i j hij hjN hne heq
    have hb := oorb_back (fun a a' b h1 h2 => clk_inj hrev h1 h2) (Dir.R, 0) i j hij heq hne
    exact hno (j - i) (by omega) (by omega) hb.symm
  · obtain ⟨i, _, hi⟩ := mem_rlist _ _ s N hs
    exact (oorb_valid hZ hcl _ ⟨by simp, hpos⟩ i _ hi).2

/-! ## Entries are visits at R-points -/

section Sharp
variable {π : Rule} {c : Conf2} {T : Nat}

/-- The number of visits to `k` before time `t` that arrive in direction R. -/
def Rv (π : Rule) (c : Conf2) (k : Int) : Nat → Nat
  | 0 => 0
  | t + 1 => Rv π c k t + if P π c t = k then rone (some ((tr π c t).dir, 0)) else 0

theorem AliveRun.Rv_Ent (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k) :
    ∀ t, t ≤ T → Rv π c k (t + 1) = Ent π c k t := by
  intro t
  induction t with
  | zero =>
    intro _
    have : ¬ P π c 0 = k := by show ¬ c.pos = k; omega
    simp [Rv, Ent, this]
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have e1 : Rv π c k (t + 1 + 1) = Rv π c k (t + 1)
        + (if P π c (t + 1) = k then rone (some ((tr π c (t + 1)).dir, 0)) else 0) := rfl
    have e2 : Ent π c k (t + 1) = Ent π c k t + (if EntStep π c k t then 1 else 0) := rfl
    rw [e1, e2, IH]
    congr 1
    rcases hR.stepMove hZ t (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
    · by_cases hk : P π c (t + 1) = k
      · rw [if_pos hk, if_pos (show EntStep π c k t from ⟨by omega, hk⟩), hd]; rfl
      · rw [if_neg hk, if_neg (fun h : EntStep π c k t => hk h.2)]
    · rw [if_neg (fun h : EntStep π c k t => by have := h.1; have := h.2; omega), hd]
      by_cases hk : P π c (t + 1) = k
      · rw [if_pos hk]; rfl
      · rw [if_neg hk]

theorem AliveRun.Rv_rcnt (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (hk0 : c.tape k = 0) :
    ∀ t, t ≤ T + 1 → Rv π c k t = rcnt (clk π) (Dir.R, 0) (Vis π c k t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have e1 : Rv π c k (t + 1) = Rv π c k t
        + (if P π c t = k then rone (some ((tr π c t).dir, 0)) else 0) := rfl
    rw [e1, IH]
    by_cases hk : P π c t = k
    · rw [if_pos hk, Vis_succ_of π c k t hk]
      have hcl := hR.clock hZ k h0 (t + 1) t (by omega) (by omega) hk
      rw [hk0] at hcl
      show _ = rcnt (clk π) (Dir.R, 0) (Vis π c k t)
        + rone (oorb (clk π) (Dir.R, 0) (Vis π c k t))
      rw [hcl]
      cases (tr π c t).dir <;> rfl
    · rw [if_neg hk, Vis_succ_not π c k t hk]; rfl

/-- **Entries into `[k,∞)` = R-points among the visits to `k`**, when the head is not on `k`. -/
theorem AliveRun.Ent_rcnt (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (hk0 : c.tape k = 0) (hT : P π c T < k) :
    Ent π c k T = rcnt (clk π) (Dir.R, 0) (Vis π c k T) := by
  rw [← hR.Rv_Ent hZ k h0 T (Nat.le_refl _), hR.Rv_rcnt hZ k h0 hk0 (T + 1) (Nat.le_refl _),
    Vis_succ_not π c k T (by omega)]

/-! ## The sharp step -/

/-- The sum of the weights is at least `Ent k T / nsym`, in the form without division. -/
theorem AliveRun.sweep_wsum_sharp (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k) :
    ∃ b : Nat, Ent π c k T ≤ nsym * b ∧ (b : Int) ≤ wsum (clk π) (Dir.R, 0) (Vis π c k T) := by
  have hk0 := hblank k (Int.le_refl _)
  rw [hR.Ent_rcnt hZ k h0 hk0 hT]
  by_cases hN0 : Vis π c k T = 0
  · rw [hN0]; exact ⟨0, by simp [rcnt], by simp [wsum]⟩
  have hN1 : 1 ≤ Vis π c k T := by omega
  have hposN := hR.wsum_pos hZ k hblank h0 T (Nat.le_refl _) hT hN1
  by_cases hret : ∃ i, 1 ≤ i ∧ i < Vis π c k T ∧ oorb (clk π) (Dir.R, 0) i = some (Dir.R, 0)
  · -- the clock returns: let `p` be the first return
    obtain ⟨i, hi1, hi2, hi3⟩ := hret
    obtain ⟨p, _, hp2, ⟨hp1', hp⟩, hp4⟩ :=
      exists_first (fun u => 1 ≤ u ∧ oorb (clk π) (Dir.R, 0) u = some (Dir.R, 0)) i 0
        (by rw [Nat.zero_add]; exact ⟨hi1, hi3⟩)
    have hg : rcnt (clk π) (Dir.R, 0) p ≤ nsym :=
      rcnt_le_nsym hZ hrev hcl hpos p (fun j h1 h2 h3 => hp4 j (by omega) h2 ⟨h1, h3⟩)
    have hwp := hR.wsum_pos_at hZ k hblank h0 p hp1' (by omega) 0 hp
    obtain ⟨v, hxN⟩ := hR.clock_next hZ k h0 hk0 hT hN1
    have hdm : Vis π c k T / p * p + Vis π c k T % p = Vis π c k T := by
      have := Nat.div_add_mod (Vis π c k T) p
      rw [Nat.mul_comm] at this; exact this
    have hmodlt : Vis π c k T % p < p := Nat.mod_lt _ (by omega)
    have hmain := wsum_ge_mul (clk π) (Dir.R, 0) p hp hwp (Vis π c k T / p) (Vis π c k T % p)
    have hcnt := rcnt_mul (clk π) (Dir.R, 0) p hp (Vis π c k T / p) (Vis π c k T % p)
    rw [hdm] at hmain hcnt
    have hq : Vis π c k T / p * rcnt (clk π) (Dir.R, 0) p ≤ nsym * (Vis π c k T / p) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hg
    by_cases hs0 : Vis π c k T % p = 0
    · refine ⟨Vis π c k T / p, ?_, ?_⟩
      · rw [hcnt, hs0]; show _ + 0 ≤ _; omega
      · rw [hs0] at hmain
        have : wsum (clk π) (Dir.R, 0) 0 = 0 := rfl
        omega
    · refine ⟨Vis π c k T / p + 1, ?_, ?_⟩
      · have hm := rcnt_mono (clk π) (Dir.R, 0) (Vis π c k T % p) (p - Vis π c k T % p)
        rw [show Vis π c k T % p + (p - Vis π c k T % p) = p by omega] at hm
        rw [hcnt, Nat.mul_add, Nat.mul_one]; omega
      · have hxs : oorb (clk π) (Dir.R, 0) (Vis π c k T % p) = some (Dir.R, v) := by
          rw [← oorb_per (clk π) (Dir.R, 0) p hp (Vis π c k T / p) (Vis π c k T % p), hdm]
          exact hxN
        have := hR.wsum_pos_at hZ k hblank h0 (Vis π c k T % p) (by omega) (by omega) v hxs
        push_cast; omega
  · -- no return: at most `nsym` R-points in all
    have := rcnt_le_nsym hZ hrev hcl hpos (Vis π c k T) (fun i h1 h2 h3 => hret ⟨i, h1, h2, h3⟩)
    exact ⟨1, by omega, by omega⟩

/-- `⌈a / m⌉ ≤ b` from `a ≤ m * b`. -/
theorem ceil_div_le {a m b : Nat} (hm : 0 < m) (h : a ≤ m * b) : (a + m - 1) / m ≤ b := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hm, Nat.succ_mul, Nat.mul_comm b m]
  omega

/-- `a ≤ m * ⌈a / m⌉`. -/
theorem le_mul_ceil_div (a : Nat) {m : Nat} (hm : 0 < m) : a ≤ m * ((a + m - 1) / m) := by
  have h1 := Nat.div_add_mod (a + m - 1) m
  have h2 := Nat.mod_lt (a + m - 1) hm
  omega

/-- **Sharp step**: if the head starts to the left of `k`, all cells from `k` on are blank, and the
    head is to the left of `k` at time `T`, then `Ent (k+1) T + ⌈Ent k T / nsym⌉ ≤ Ent k T`. -/
theorem AliveRun.sweep_step_sharp (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k) :
    Ent π c (k + 1) T + (Ent π c k T + nsym - 1) / nsym ≤ Ent π c k T := by
  obtain ⟨b, hb1, hb2⟩ := hR.sweep_wsum_sharp hZ hrev hcl hpos k hblank h0 hT
  have hd := hR.Ent_diff hZ k h0 (hblank k (Int.le_refl _)) T (Nat.le_refl _) hT
  have := ceil_div_le hpos hb1
  omega

/-! ## The sharp depth bound -/

/-- One level, multiplied out: `m * a' ≤ (m - 1) * a` from `a' + ⌈a / m⌉ ≤ a`. -/
theorem mul_step {a a' m : Nat} (hm : 0 < m) (h : a' + (a + m - 1) / m ≤ a) :
    m * a' ≤ (m - 1) * a := by
  have h1 := le_mul_ceil_div a hm
  have h2 := Nat.mul_le_mul_left m h
  rw [Nat.mul_add] at h2
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- **Sharp depth bound**: under the same assumptions, if the head has reached `k + d` by time `T`,
    then `nsym ^ d ≤ (nsym - 1) ^ d * Ent k T`. -/
theorem AliveRun.sweep_depth_sharp (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k)
    (d t : Nat) (ht : t ≤ T) (hd : k + d ≤ P π c t) :
    nsym ^ d ≤ (nsym - 1) ^ d * Ent π c k T := by
  have key : ∀ j : Nat, nsym ^ j * Ent π c (k + j) T ≤ (nsym - 1) ^ j * Ent π c k T := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := mul_step hpos (hR.sweep_step_sharp hZ hrev hcl hpos (k + j)
        (fun x hx => hblank x (by omega)) (by omega) (by omega))
      rw [show k + ((j + 1 : Nat) : Int) = k + j + 1 by push_cast; omega]
      calc nsym ^ (j + 1) * Ent π c (k + j + 1) T
          = nsym ^ j * (nsym * Ent π c (k + j + 1) T) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ nsym ^ j * ((nsym - 1) * Ent π c (k + j) T) := Nat.mul_le_mul_left _ hs
        _ = (nsym - 1) * (nsym ^ j * Ent π c (k + j) T) := Nat.mul_left_comm _ _ _
        _ ≤ (nsym - 1) * ((nsym - 1) ^ j * Ent π c k T) := Nat.mul_le_mul_left _ ih
        _ = (nsym - 1) ^ (j + 1) * Ent π c k T := by
            rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
  have h1 := hR.reached hZ k h0 d t ht hd d (Nat.le_refl _)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ h1) (key d)

end Sharp

/-! ## Quintuple tables -/

theorem qsweep_step_sharp {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR)
    {nsym : Nat} (hcl : QClosed tbl nsym) (hpos : 0 < nsym)
    {c : QConf} (hst : c.st = qL ∨ c.st = qR) {T : Nat} (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k) :
    QEnt tbl c (k + 1) T + (QEnt tbl c k T + nsym - 1) / nsym ≤ QEnt tbl c k T := by
  have := (AliveRun_ruleNZ h hst hA).sweep_step_sharp (ruleNZ_NoZ tbl qL qR) (ruleNZ_Rev h)
    (ruleNZ_Closed hcl qL qR) hpos k hblank h0 (by rw [P_ruleNZ h c hst T]; exact hT)
  rwa [Ent_ruleNZ h c hst, Ent_ruleNZ h c hst] at this

theorem qsweep_depth_sharp {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR)
    {nsym : Nat} (hcl : QClosed tbl nsym) (hpos : 0 < nsym)
    {c : QConf} (hst : c.st = qL ∨ c.st = qR) {T : Nat} (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) :
    nsym ^ d ≤ (nsym - 1) ^ d * QEnt tbl c k T := by
  obtain ⟨t, ht, htd⟩ := hd
  have := (AliveRun_ruleNZ h hst hA).sweep_depth_sharp (ruleNZ_NoZ tbl qL qR) (ruleNZ_Rev h)
    (ruleNZ_Closed hcl qL qR) hpos k hblank h0 (by rw [P_ruleNZ h c hst T]; exact hT)
    d t ht (by rw [P_ruleNZ h c hst t]; exact htd)
  rwa [Ent_ruleNZ h c hst] at this

/-- An entry into `[k,∞)` by time `T` means that `k` has been reached by time `T`. -/
theorem QReach_of_QEnt {tbl : List Quint} {c : QConf} {k : Int} :
    ∀ T, QEnt tbl c k T ≠ 0 → QReach tbl c T k := by
  intro T
  induction T with
  | zero => intro h; exact absurd rfl h
  | succ T ih =>
    intro h
    by_cases he : QEntStep tbl c k T
    · exact ⟨T + 1, Nat.le_refl _, by rw [he.2]; exact Int.le_refl _⟩
    · rw [QEnt_succ_not tbl c k T he] at h
      obtain ⟨t, h1, h2⟩ := ih h
      exact ⟨t, by omega, h2⟩

/-- Every reversible table with two states either falls under `Case3` or moves in one direction only. -/
theorem case3_or_mono (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) :
    (∃ qL qR, Case3 tbl qL qR ∧ ∀ q, (q = q₀ ∨ q = q₁) → (q = qL ∨ q = qR)) ∨
      (∀ r ∈ tbl, r.d ≠ Dir.L) ∨ (∀ r ∈ tbl, r.d ≠ Dir.R) := by
  by_cases hL : ∃ a ∈ tbl, a.d = Dir.L
  · by_cases hR : ∃ b ∈ tbl, b.d = Dir.R
    · left
      obtain ⟨a, ha, had⟩ := hL
      obtain ⟨b, hb, hbd⟩ := hR
      have hab : a.q ≠ b.q := by
        intro e
        have := same_next_state_same_dir hrev ha hb e
        rw [had, hbd] at this; exact Dir.noConfusion this
      have hmem : ∀ q, (q = q₀ ∨ q = q₁) → (q = a.q ∨ q = b.q) := by
        intro q hq
        have h1 := hstates a ha
        have h2 := hstates b hb
        omega
      exact ⟨a.q, b.q,
        ⟨hrev, hab, fun r hr => hmem r.q (hstates r hr), ⟨a, ha, rfl, had⟩, ⟨b, hb, rfl, hbd⟩⟩,
        hmem⟩
    · exact Or.inr (Or.inr fun r hr e => hR ⟨r, hr, e⟩)
  · exact Or.inr (Or.inl fun r hr e => hL ⟨r, hr, e⟩)

/-- **Sharp step, for every reversible table with two states.** -/
theorem qsweep_step_sharp_rev2 (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (hpos : 0 < nsym) {c : QConf} (hst : c.st = q₀ ∨ c.st = q₁) {T : Nat}
    (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k) :
    QEnt tbl c (k + 1) T + (QEnt tbl c k T + nsym - 1) / nsym ≤ QEnt tbl c k T := by
  rcases case3_or_mono tbl hrev q₀ q₁ hstates with ⟨qL, qR, h3, hmem⟩ | hm
  · exact qsweep_step_sharp h3 hcl hpos (hmem c.st hst) hA k hblank h0 hT
  · -- the head moves in one direction only, so it never reaches `k`
    have hno : ¬ QReach tbl c T k := by
      intro hr
      have hr' : QReach tbl c T (k + (0 : Nat)) := by simpa using hr
      rcases hm with hm | hm
      · exact qsweep_unreach_noL hm hA k hT 0 hr'
      · exact qsweep_unreach_noR hm hA k h0 0 hr'
    have e0 : QEnt tbl c k T = 0 := Classical.byContradiction fun h => hno (QReach_of_QEnt T h)
    have e1 : QEnt tbl c (k + 1) T = 0 := Classical.byContradiction fun h => by
      obtain ⟨t, h1, h2⟩ := QReach_of_QEnt T h
      exact hno ⟨t, h1, by omega⟩
    rw [e0, e1, Nat.zero_add, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    exact Nat.le_refl _

/-- **Sharp depth bound, for every reversible table with two states.** -/
theorem qsweep_depth_sharp_rev2 (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (hpos : 0 < nsym) {c : QConf} (hst : c.st = q₀ ∨ c.st = q₁) {T : Nat}
    (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) :
    nsym ^ d ≤ (nsym - 1) ^ d * QEnt tbl c k T := by
  rcases case3_or_mono tbl hrev q₀ q₁ hstates with ⟨qL, qR, h3, hmem⟩ | hm | hm
  · exact qsweep_depth_sharp h3 hcl hpos (hmem c.st hst) hA k hblank h0 hT d hd
  · exact (qsweep_unreach_noL hm hA k hT d hd).elim
  · exact (qsweep_unreach_noR hm hA k h0 d hd).elim

/-- With one symbol the head does not get beyond the cell `k`. -/
theorem depth_one {d e : Nat} (h : 1 ^ d ≤ (1 - 1) ^ d * e) : d = 0 := by
  cases d with
  | zero => rfl
  | succ d => simp at h

/-- With two symbols the bound is `2 ^ d ≤ e`, that is, `d ≤ log₂ e`. -/
theorem depth_two {d e : Nat} (h : 2 ^ d ≤ (2 - 1) ^ d * e) : 2 ^ d ≤ e := by simpa using h

/-! ## The bound is attained: a binary counter with two symbols -/

/-- The counter of the paper, with `A = 0` and `B = 1`. -/
def ctrTbl : List Quint :=
  [⟨0, 0, 0, Dir.R, 1⟩, ⟨0, 1, 0, Dir.L, 0⟩, ⟨1, 0, 1, Dir.L, 0⟩, ⟨1, 1, 1, Dir.R, 1⟩]
def ctrC : QConf := ⟨0, -1, fun _ => 0⟩

/-- After 14 moves the head has returned from its 4th entry into cell 0, and it has been on cell 2. -/
theorem ctr_check : reversible ctrTbl = true ∧ QEnt ctrTbl ctrC 0 14 = 4 ∧
    QEnt ctrTbl ctrC 1 14 = 2 ∧ QEnt ctrTbl ctrC 2 14 = 1 ∧ QP ctrTbl ctrC 14 = -1 := by decide

/-- The hypotheses of `qsweep_step_sharp_rev2` hold for the counter, and both sides are equal to 4. -/
example : QEnt ctrTbl ctrC (0 + 1) 14 + (QEnt ctrTbl ctrC 0 14 + 2 - 1) / 2 ≤ QEnt ctrTbl ctrC 0 14 :=
  qsweep_step_sharp_rev2 ctrTbl (by decide) 0 1 (by decide) (by unfold QClosed; decide) (by decide)
    (Or.inl rfl) (by unfold QAlive; decide) 0 (fun _ _ => rfl) (by decide) (by decide)

/-- The hypotheses of `qsweep_depth_sharp_rev2` hold for the counter with `d = 2`, where
    `2 ^ 2 = 1 ^ 2 * 4`. -/
example : 2 ^ 2 ≤ (2 - 1) ^ 2 * QEnt ctrTbl ctrC 0 14 :=
  qsweep_depth_sharp_rev2 ctrTbl (by decide) 0 1 (by decide) (by unfold QClosed; decide) (by decide)
    (Or.inl rfl) (by unfold QAlive; decide) 0 (fun _ _ => rfl) (by decide) (by decide) 2
    ⟨11, by decide, by decide⟩

end URTM.TwoState
