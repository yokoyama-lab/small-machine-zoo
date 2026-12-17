/-
  BB_rev(2,m) の下界を与える族 1 の歩数を、**すべての m ≥ 2** で示す（`docs/14` §5）。
  2026-10-24。**手書き**。族 2 は `BBRevFam.lean`。

  族 1（bbchallenge の記法。A = 状態 0、B = 状態 1）:
    `0RB 2LA 3LA … (m−1)LA ---  _  1LA 1RB 2RB … (m−1)RB`
  すなわち A0→0RB、A(s)→(s+1)LA（s = 1..m−2）、A(m−1) は未定義（停止）、
  B0→1LA、B(s)→sRB（s = 1..m−1）。

  ここで閉じるもの:
    * `fam1_reversible`・`fam1_deterministic`・`fam1_closed`・`fam1_noZ`・`fam1_states`・`fam1_case3`。
    * `fam1_haltRun` : m ≥ 2 なら、空白テープ・位置 0・状態 A から、移動 m(m+1) − 1 回のあと停止する
      （bbchallenge の数え方では m(m+1) 歩）。
    * `fam1_halt_cell` : 停止する配置は、状態 A・セル 1・読む記号 m − 1。
    * `bbrev2_lower_fam1` : 存在の形。`bbrev2_lower_max` : 2 つの族を合わせた下界。

  証明の形: 周 k の始まり `D k` は「状態 A、位置 0（根）、セル x（0 < x ≤ k）に k + 1 − x、ほかは 0」。
  `D k` から 2k + 2 歩で `D (k+1)` に移る（A0 で右へ、B は 1..k をそのまま通り、新しいセル k+1 で
  B0→1LA、A は k..1 を 1 ずつ増やしながら根へ戻る）。k = m − 1 の周では A がセル 1 で記号 m − 1 を
  読んで止まる（2m − 1 歩）。合計 Σ_{k=0}^{m−2}(2k+2) + (2m − 1) = m(m+1) − 1。
-/
import URTM.BBRevFam

namespace URTM.TwoState

/-- if を割り、矛盾した枝を omega で落とす。 -/
local macro "crush" : tactic =>
  `(tactic| (repeat' (first | omega | split | (subst_vars; omega) | (exfalso; simp_all))))

/-! ## 1. 表 -/

/-- 族 1 の A の行。 -/
def row1A (m s : Nat) : Option Quint :=
  if s = 0 then some ⟨0, 0, 0, Dir.R, 1⟩
  else if s ≤ m - 2 then some ⟨0, s, s + 1, Dir.L, 0⟩
  else none

/-- 族 1 の B の行。 -/
def row1B (s : Nat) : Option Quint :=
  if s = 0 then some ⟨1, 0, 1, Dir.L, 0⟩ else some ⟨1, s, s, Dir.R, 1⟩

/-- 族 1 の表（A の行を記号 0..m−1 の順に、続いて B の行）。 -/
def fam1 (m : Nat) : List Quint :=
  (List.range m).filterMap (row1A m) ++ (List.range m).filterMap row1B

theorem row1A_cases {m s : Nat} {r : Quint} (h : row1A m s = some r) :
    (s = 0 ∧ r = ⟨0, 0, 0, Dir.R, 1⟩) ∨ (1 ≤ s ∧ s ≤ m - 2 ∧ r = ⟨0, s, s + 1, Dir.L, 0⟩) := by
  unfold row1A at h
  by_cases h0 : s = 0
  · rw [if_pos h0] at h; exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · rw [if_neg h0] at h
    by_cases h1 : s ≤ m - 2
    · rw [if_pos h1] at h; exact Or.inr ⟨by omega, h1, (Option.some.inj h).symm⟩
    · rw [if_neg h1] at h; exact absurd h (by simp)

theorem row1B_cases {s : Nat} {r : Quint} (h : row1B s = some r) :
    (s = 0 ∧ r = ⟨1, 0, 1, Dir.L, 0⟩) ∨ (1 ≤ s ∧ r = ⟨1, s, s, Dir.R, 1⟩) := by
  unfold row1B at h
  by_cases h0 : s = 0
  · rw [if_pos h0] at h; exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · rw [if_neg h0] at h; exact Or.inr ⟨by omega, (Option.some.inj h).symm⟩

theorem fam1_mem {m : Nat} {r : Quint} (hr : r ∈ fam1 m) :
    ∃ s, s < m ∧ (row1A m s = some r ∨ row1B s = some r) := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inl h⟩
  · obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inr h⟩

theorem mem_fam1_A {m s : Nat} {r : Quint} (hs : s < m) (h : row1A m s = some r) : r ∈ fam1 m :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs, h⟩)

theorem mem_fam1_B {m s : Nat} {r : Quint} (hs : s < m) (h : row1B s = some r) : r ∈ fam1 m :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs, h⟩)

/-! ## 2. 表の性質 -/

theorem fam1_deterministic {m : Nat} : deterministic (fam1 m) = true := by
  apply allPairs_of_pairwise
  rw [fam1, List.pairwise_append, List.pairwise_filterMap, List.pairwise_filterMap]
  refine ⟨List.pairwise_lt_range.imp ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b hab x hx y hy
    rcases row1A_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases row1A_cases hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [detPair] <;> omega
  · intro a b hab x hx y hy
    rcases row1B_cases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases row1B_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [detPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, _, hy⟩ := List.mem_filterMap.mp hy
    rcases row1A_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases row1B_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [detPair]

theorem fam1_reversible {m : Nat} : reversible (fam1 m) = true := by
  apply allPairs_of_pairwise
  rw [fam1, List.pairwise_append, List.pairwise_filterMap, List.pairwise_filterMap]
  refine ⟨List.pairwise_lt_range.imp ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b hab x hx y hy
    rcases row1A_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases row1A_cases hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [revPair] <;> omega
  · intro a b hab x hx y hy
    rcases row1B_cases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases row1B_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [revPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, _, hy⟩ := List.mem_filterMap.mp hy
    rcases row1A_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases row1B_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [revPair] <;> omega

theorem fam1_closed {m : Nat} (hm : 2 ≤ m) : QClosed (fam1 m) m := by
  intro r hr hrs
  obtain ⟨s, hs, h | h⟩ := fam1_mem hr
  · rcases row1A_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
  · rcases row1B_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hrs ⊢ <;> omega

theorem fam1_noZ {m : Nat} : ∀ r ∈ fam1 m, r.d ≠ Dir.Z := by
  intro r hr
  obtain ⟨s, _, h | h⟩ := fam1_mem hr
  · rcases row1A_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · rcases row1B_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem fam1_states {m : Nat} : ∀ r ∈ fam1 m, (r.p = 0 ∨ r.p = 1) ∧ (r.q = 0 ∨ r.q = 1) := by
  intro r hr
  obtain ⟨s, _, h | h⟩ := fam1_mem hr
  · rcases row1A_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · rcases row1B_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- 構造定理の場合 (iii) の仮定（qL = 0 = A、qR = 1 = B）。 -/
theorem fam1_case3 {m : Nat} (hm : 1 ≤ m) : Case3 (fam1 m) 0 1 where
  rev := fam1_reversible
  ne := by decide
  states := fun r hr => (fam1_states r hr).2
  hasL := ⟨⟨1, 0, 1, Dir.L, 0⟩, mem_fam1_B (s := 0) (by omega) rfl, rfl, rfl⟩
  hasR := ⟨⟨0, 0, 0, Dir.R, 1⟩, mem_fam1_A (s := 0) (by omega) rfl, rfl, rfl⟩

/-! ## 3. 表引きと 1 歩 -/

theorem find?_fam1_A {m s : Nat} (hs : s < m) : URTM.find? (fam1 m) 0 s = row1A m s := by
  cases h : row1A m s with
  | some r =>
    have hrs : r.p = 0 ∧ r.s = s := by
      rcases row1A_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
    have := find?_of_mem_det fam1_deterministic (mem_fam1_A hs h)
    rw [hrs.1, hrs.2] at this
    exact this
  | none =>
    unfold URTM.find?
    rw [List.find?_eq_none]
    intro x hx hpx
    simp only [Bool.and_eq_true, beq_iff_eq] at hpx
    obtain ⟨s', _, h' | h'⟩ := fam1_mem hx
    · have hxs : x.s = s' := by
        rcases row1A_cases h' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
      rw [hpx.2] at hxs
      rw [hxs, h'] at h
      exact absurd h (by simp)
    · have hxp : x.p = 1 := by
        rcases row1B_cases h' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      omega

theorem find?_fam1_B {m s : Nat} (hs : s < m) : URTM.find? (fam1 m) 1 s = row1B s := by
  cases h : row1B s with
  | some r =>
    have hrs : r.p = 1 ∧ r.s = s := by
      rcases row1B_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
    have := find?_of_mem_det fam1_deterministic (mem_fam1_B hs h)
    rw [hrs.1, hrs.2] at this
    exact this
  | none =>
    exact absurd h (by unfold row1B; split <;> simp)

section Steps
variable {m : Nat} {c : QConf}

theorem s1A0 (hm : 1 ≤ m) (hst : c.st = 0) (hs : c.tape c.pos = 0) :
    qrun (fam1 m) 1 c = some ⟨1, c.pos + 1, write c.tape c.pos 0⟩ :=
  qrun_one_of_find (r := ⟨0, 0, 0, Dir.R, 1⟩)
    (by rw [hst, find?_fam1_A (by omega), hs]; rfl)

theorem s1Ainc (s : Nat) (hst : c.st = 0) (hs : c.tape c.pos = s) (h1 : 1 ≤ s) (h2 : s ≤ m - 2) :
    qrun (fam1 m) 1 c = some ⟨0, c.pos - 1, write c.tape c.pos (s + 1)⟩ :=
  qrun_one_of_find (r := ⟨0, s, s + 1, Dir.L, 0⟩)
    (by rw [hst, hs, find?_fam1_A (by omega)]; unfold row1A; rw [if_neg (by omega), if_pos h2])

theorem s1halt (hm : 2 ≤ m) (hst : c.st = 0) (hs : c.tape c.pos = m - 1) :
    qstep (fam1 m) c = none := by
  unfold qstep
  rw [hst, find?_fam1_A (by omega), hs]
  unfold row1A
  rw [if_neg (by omega), if_neg (by omega)]

theorem s1B0 (hm : 1 ≤ m) (hst : c.st = 1) (hs : c.tape c.pos = 0) :
    qrun (fam1 m) 1 c = some ⟨0, c.pos - 1, write c.tape c.pos 1⟩ :=
  qrun_one_of_find (r := ⟨1, 0, 1, Dir.L, 0⟩)
    (by rw [hst, find?_fam1_B (by omega), hs]; rfl)

theorem s1Bpass (hst : c.st = 1) (h1 : 1 ≤ c.tape c.pos) (h2 : c.tape c.pos < m) :
    qrun (fam1 m) 1 c = some ⟨1, c.pos + 1, c.tape⟩ := by
  have h := qrun_one_of_find (tbl := fam1 m) (c := c) (r := ⟨1, c.tape c.pos, c.tape c.pos, Dir.R, 1⟩)
    (by rw [hst, find?_fam1_B h2]; unfold row1B; rw [if_neg (by omega)])
  rw [h]
  congr 1
  simp only [QConf.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  funext x
  simp only [write]
  split
  · subst_vars; rfl
  · rfl

end Steps

/-- B の右への通過: 記号 1..m−1 のセルをそのまま n セル進む。 -/
theorem sweep1R {m : Nat} : ∀ (n : Nat) (c : QConf), c.st = 1 →
    (∀ x, c.pos ≤ x → x < c.pos + n → 1 ≤ c.tape x ∧ c.tape x < m) →
    qrun (fam1 m) n c = some ⟨1, c.pos + n, c.tape⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hst _
    obtain ⟨st, pos, tape⟩ := c
    dsimp only at hst
    subst hst
    show some _ = some _
    congr 1
    simp only [QConf.mk.injEq, true_and, and_true]
    omega
  | succ n ih =>
    intro c hst hin
    have h0 := hin c.pos (Int.le_refl _) (by omega)
    rw [show n + 1 = 1 + n by omega]
    refine qrun_trans (s1Bpass hst h0.1 h0.2) ?_
    rw [ih _ rfl (by
      intro x hx1 hx2
      dsimp only at hx1 hx2 ⊢
      exact hin x (by omega) (by omega))]
    congr 1
    simp only [QConf.mk.injEq, true_and, and_true]
    omega

/-- A の左への掃引: 記号 1..m−2 のセルを 1 ずつ増やしながら n セル戻る。 -/
theorem sweep1L {m : Nat} : ∀ (n : Nat) (c : QConf), c.st = 0 →
    (∀ x, c.pos - n < x → x ≤ c.pos → 1 ≤ c.tape x ∧ c.tape x ≤ m - 2) →
    qrun (fam1 m) n c = some ⟨0, c.pos - n,
      fun x => c.tape x + (if c.pos - n < x ∧ x ≤ c.pos then 1 else 0)⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hst _
    obtain ⟨st, pos, tape⟩ := c
    dsimp only at hst
    subst hst
    show some _ = some _
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro c hst hin
    have h0 := hin c.pos (by omega) (Int.le_refl _)
    rw [show n + 1 = 1 + n by omega]
    refine qrun_trans (s1Ainc _ hst rfl h0.1 h0.2) ?_
    rw [ih _ rfl (by
      intro x hx1 hx2
      dsimp only at hx1 hx2 ⊢
      simp only [write]
      rw [if_neg (by omega)]
      exact hin x (by omega) (by omega))]
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    simp only [write]
    crush

/-! ## 4. 周の正準形と主定理 -/

/-- 周 k の始まりのテープ: セル x（0 < x ≤ k）に k + 1 − x。 -/
def Dt (k : Nat) (x : Int) : Nat := if 0 < x ∧ x ≤ k then (k + 1 - x).toNat else 0

/-- 周 k の始まりの配置（状態 A、根 = 位置 0）。 -/
def D (k : Nat) : QConf := ⟨0, 0, Dt k⟩

theorem D_zero : D 0 = ⟨0, 0, fun _ => 0⟩ := by
  simp only [D, QConf.mk.injEq, true_and]
  funext x
  simp only [Dt]
  crush

/-- 1 周（2k + 2 歩）: `D k` から `D (k+1)` へ（k ≤ m − 2）。 -/
theorem phase1 {m k : Nat} (hkm : k + 2 ≤ m) :
    qrun (fam1 m) (2 * k + 2) (D k) = some (D (k + 1)) := by
  rw [show 2 * k + 2 = 1 + (k + (1 + k)) by omega]
  refine qrun_trans (s1A0 (by omega) rfl ?_) ?_
  · simp only [D, Dt]; crush
  refine qrun_trans (sweep1R k _ rfl ?_) ?_
  · intro x h1 h2
    simp only [D, Dt, write] at h1 h2 ⊢
    constructor <;> crush
  refine qrun_trans (s1B0 (by omega) rfl ?_) ?_
  · simp only [D, Dt, write]; crush
  refine qrun_eq (sweep1L k _ rfl ?_) ?_
  · intro x h1 h2
    simp only [D, Dt, write] at h1 h2 ⊢
    constructor <;> crush
  simp only [D, QConf.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  funext x
  simp only [Dt, write]
  crush

/-- j 周（Σ_{k<j}(2k+2) = j² + j 歩）で `D 0` から `D j` へ。 -/
theorem phases1 {m : Nat} : ∀ j, j + 1 ≤ m → qrun (fam1 m) (j * j + j) (D 0) = some (D j)
  | 0, _ => rfl
  | j + 1, h => by
    have := qrun_trans (phases1 j (by omega)) (phase1 (m := m) (k := j) (by omega))
    rw [show (j + 1) * (j + 1) + (j + 1) = j * j + j + (2 * j + 2) by rw [sq_succ]; omega]
    exact this

/-- 最後の周（k = m − 1、2k + 1 歩）: セル 1 で記号 m − 1 を読む配置へ。 -/
theorem final1 {m k : Nat} (hk : 1 ≤ k) (hkm : k + 1 = m) :
    ∃ d, qrun (fam1 m) (2 * k + 1) (D k) = some d ∧ d.st = 0 ∧ d.pos = 1 ∧ d.tape 1 = m - 1 := by
  rw [show 2 * k + 1 = 1 + (k + (1 + (k - 1))) by omega]
  refine ⟨_, qrun_trans (s1A0 (by omega) rfl ?_) (qrun_trans (sweep1R k _ rfl ?_)
    (qrun_trans (s1B0 (by omega) rfl ?_) (sweep1L (k - 1) _ rfl ?_))), rfl, ?_, ?_⟩
  · simp only [D, Dt]; crush
  · intro x h1 h2
    simp only [D, Dt, write] at h1 h2 ⊢
    constructor <;> crush
  · simp only [D, Dt, write]; crush
  · intro x h1 h2
    simp only [D, Dt, write] at h1 h2 ⊢
    constructor <;> crush
  · simp only [D]; omega
  · simp only [D, Dt, write]; crush

/-- 族 1 は、移動 m(m+1) − 1 回でセル 1・状態 A・記号 m − 1 の配置に着く（m ≥ 2）。 -/
theorem fam1_run {m : Nat} (hm : 2 ≤ m) :
    ∃ d, qrun (fam1 m) (m * (m + 1) - 1) ⟨0, 0, fun _ => 0⟩ = some d ∧
      d.st = 0 ∧ d.pos = 1 ∧ d.tape 1 = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hph := phases1 (m := n + 2) (n + 1) (by omega)
  obtain ⟨d, hd, hst, hpos, ht⟩ := final1 (m := n + 2) (k := n + 1) (by omega) (by omega)
  refine ⟨d, ?_, hst, hpos, ht⟩
  have e : (n + 2) * (n + 2 + 1) - 1 = (n + 1) * (n + 1) + (n + 1) + (2 * (n + 1) + 1) := by
    rw [sq_succ, show n + 2 + 1 = n + 1 + 1 + 1 by omega, show n + 2 = n + 1 + 1 by omega]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [e, ← D_zero]
  exact qrun_trans hph hd

/-- **族 1 の歩数**（m ≥ 2）: 空白テープ・位置 0・状態 A から、移動 m(m+1) − 1 回のあと停止する。
    bbchallenge の数え方（停止の 1 歩を含む）では m(m+1) 歩。 -/
theorem fam1_haltRun {m : Nat} (hm : 2 ≤ m) :
    QHaltRun (fam1 m) ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1) := by
  obtain ⟨d, hd, hst, hpos, ht⟩ := fam1_run hm
  refine ⟨by rw [hd]; simp, ?_⟩
  rw [qrun_succ_right, hd]
  exact s1halt hm hst (by rw [hpos]; exact ht)

/-- 停止はセル 1 で、状態 A が記号 m − 1 を読んだとき。 -/
theorem fam1_halt_cell {m : Nat} (hm : 2 ≤ m) :
    (qtr (fam1 m) ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1)).pos = 1 ∧
    (qtr (fam1 m) ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1)).st = 0 ∧
    (qtr (fam1 m) ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1)).tape 1 = m - 1 := by
  obtain ⟨d, hd, hst, hpos, ht⟩ := fam1_run hm
  have e : qtr (fam1 m) ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1) = d := by
    unfold qtr; rw [hd]; rfl
  rw [e]; exact ⟨hpos, hst, ht⟩

/-- **下界（存在の形、族 1）**: m ≥ 2 なら、2 状態・m 記号・可逆・決定的・0 シフトなしの表で、
    空白テープから移動 m(m+1) − 1 回のあと停止する（停止の 1 歩を含めて m(m+1) 歩）ものがある。 -/
theorem bbrev2_lower_fam1 {m : Nat} (hm : 2 ≤ m) :
    ∃ tbl : List Quint, reversible tbl = true ∧ deterministic tbl = true ∧ QClosed tbl m ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ (∀ r ∈ tbl, (r.p = 0 ∨ r.p = 1) ∧ (r.q = 0 ∨ r.q = 1)) ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ (m * (m + 1) - 1) :=
  ⟨fam1 m, fam1_reversible, fam1_deterministic, fam1_closed hm, fam1_noZ, fam1_states,
    fam1_haltRun hm⟩

/-- **2 つの族を合わせた下界**: m ≥ 4 なら、仮定を満たす表で、移動 max(m(m+1) − 1, 2m² − 6m + 4) 回の
    あと停止するものがある（m ≤ 6 では族 1、m ≥ 7 では族 2 が長い）。 -/
theorem bbrev2_lower_max {m : Nat} (hm : 4 ≤ m) :
    ∃ tbl : List Quint, reversible tbl = true ∧ deterministic tbl = true ∧ QClosed tbl m ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ (∀ r ∈ tbl, (r.p = 0 ∨ r.p = 1) ∧ (r.q = 0 ∨ r.q = 1)) ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ (max (m * (m + 1) - 1) (2 * m ^ 2 - 6 * m + 4)) := by
  by_cases h : m * (m + 1) - 1 ≤ 2 * m ^ 2 - 6 * m + 4
  · rw [Nat.max_eq_right h]; exact bbrev2_lower hm
  · rw [Nat.max_eq_left (by omega)]; exact bbrev2_lower_fam1 (by omega)

/-! ## 5. 空虚でないことの確認（具体的な表。有界の検算で、証明には使わない） -/

/-- m = 4 の表は bbchallenge の `0RB2LA3LA---_1LA1RB2RB3RB` そのもの。 -/
example : fam1 4 = [⟨0, 0, 0, Dir.R, 1⟩, ⟨0, 1, 2, Dir.L, 0⟩, ⟨0, 2, 3, Dir.L, 0⟩,
    ⟨1, 0, 1, Dir.L, 0⟩, ⟨1, 1, 1, Dir.R, 1⟩, ⟨1, 2, 2, Dir.R, 1⟩, ⟨1, 3, 3, Dir.R, 1⟩] := by decide

/-- 主定理の m = 6 の場合（移動 41 回。停止の 1 歩を含めて 42 歩 = BB_rev(2,6) の値）。 -/
example : QHaltRun (fam1 6) ⟨0, 0, fun _ => 0⟩ 41 := fam1_haltRun (by decide)

/-- 主定理と独立な素朴実行（カーネルの評価）: m = 4・6 で移動 19・41 回のあと停止。 -/
example : (qrun (fam1 4) 19 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam1 4) 20 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide
example : (qrun (fam1 6) 41 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam1 6) 42 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide

example : reversible (fam1 6) = true ∧ deterministic (fam1 6) = true := by decide

end URTM.TwoState
