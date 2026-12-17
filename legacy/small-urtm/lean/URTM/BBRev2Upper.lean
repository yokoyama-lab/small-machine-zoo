/-
  可逆 2 状態ビジービーバー BB_rev(2,m) の上界。**手書き**。研究台帳 R-urtm-29（出口 X-urtm2state-03）。
  紙の証明: docs/16_bbrev2_lemmas_upper_2026-10-16.md §2・§2.1（記号は docs/14 §2.1〜2.5）。

  設定（bbchallenge 流）: 状態 A, B の 2 つ、記号 {0..m−1}（空白 0）、移動は L/R だけ、
  Morita Def. 5.4 の意味で可逆、空白テープの位置 0 から状態 A で開始、遷移が未定義なら停止。
  歩数は停止の 1 歩も数える（Lean の `HaltRun π c T` では T 回動いて T で停止するので、歩数は T + 1）。

  主定理:
    * `bbrev2_upper`          : 停止するなら T + 1 ≤ 2(m+1)²（m ≥ 1）
    * `bbrev2_upper_improved` : m ≥ 4 なら T + 1 ≤ 2m² + 1
  どちらも五つ組の表（`Quint`）の言明。方向状態機械の版は `upper_rule`・`upper_rule_improved`。

  部品（論文で個別に引ける形で残す。e₁ = [1,∞) への入場回数、e₋₁ = (−∞,−1] への入場回数、x_h = 停止したセル）:
    * (A) 帳簿 `HaltRun.ledger`         : T + |x_h| = 2·(外向きの移動の数)
    * (B) 深さの和 `HaltRun.outR_le`・`outL_le` : 右の外向きの移動の数 ≤ tri e₁、左は ≤ tri e₋₁
          （tri k = k(k+1)/2。右の 1 段は既存の `HaltRun.depth_step`、左は鏡像 `HaltRun.depth_step_left`）
    * 補題 1（セルの訪問列は軌道）の全セル版 `HaltRun.clockL`（右のセル・根・左のセル）
    * (C) 点の予算 `oc_le_of_path`      : 軌道が道なら、L（R）へ出る訪問点は m 個以下
    * (D) `HaltRun.Ent_eq_oc`・`EntL_eq_oc` : セル x から右（左）へ出た回数 = 軌道の訪問点のうち R（L）へ出る点の数
    * (D′) `HaltRun.balance`            : 辺の上りと下りの回数の差は、始点・終点がどちら側かだけで決まる
    * 根と左の鎖 `HaltRun.root_left`    : 停止が右（x_h ≥ 1）なら e₋₁ < e₁
      （紙の §2.1 の場合 3a/3b の細分の代わり。根とセル −1 が同じ軌道 O_L をたどり、
       どちらの訪問列も R へ出る点で終わることから出る）
    * E ≤ (m+1)²（紙の §2.1 の案の中心）`HaltRun.out_le_sq`

  紙の証明との違い: 紙は O_L・O_R が道か閉路かで場合 1〜4 に分ける。ここでは停止したセルの側だけで分ける:
    * x_h ≤ 0: O_L が道になり、根の訪問点は相異なる → e₁ ≤ m、e₋₁ ≤ m（改良では e₁ + e₋₁ ≤ 2m − 1 も）
      （`HaltRun.left_halt_bounds`）
    * x_h ≥ 1: O_R が道になり、セル 1 の戻りは相異なる点 → e₁ ≤ m + 1。さらに `root_left` で e₋₁ < e₁
      （`HaltRun.right_halt_bounds`）。改良では、e₋₁ ≥ 1 なら e₁ ≤ m（`HaltRun.e1_le_of_left`。
      ここだけ O_L が道か閉路かで分ける）、e₋₁ = 0 なら E ≤ tri (m+1) で、m ≥ 4 なら (m+1)(m+2) ≤ 2m² + 1。
  単調な場合（左右の一方へしか動かない表）は `table_reduce` の中で、既存の `QHaltRun.mono_pos_bound`
  （右単調。左単調は鏡像の表 `mirT`）から 2 回以下の移動で止まることを出す。
  場合 (iii) の表は `ruleNZ`（`TSDSweepTable`）で方向状態機械へ移し、状態 0 が R で入られる側なら
  鏡像 `mirπ` で開始の向きを L にそろえる（`upper_rule_dir`）。
-/
import URTM.TSDSweepTable

namespace URTM.TwoState

/-! ## 0. 数え上げと三角数（自前。mathlib 非依存） -/

/-- 添字 i < n のうち述語が真のものの数。 -/
def cntB (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cntB P n + if P n then 1 else 0

theorem cntB_succ (P : Nat → Bool) (n : Nat) :
    cntB P (n + 1) = cntB P n + if P n then 1 else 0 := rfl

theorem cntB_mono (P : Nat → Bool) (n : Nat) : ∀ k, cntB P n ≤ cntB P (n + k) := by
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, cntB_succ]
    split <;> omega

theorem cntB_mono' (P : Nat → Bool) {n n' : Nat} (h : n ≤ n') : cntB P n ≤ cntB P n' := by
  have := cntB_mono P n (n' - n)
  rwa [show n + (n' - n) = n' by omega] at this

theorem cntB_congr {P Q : Nat → Bool} : ∀ n, (∀ i, i < n → P i = Q i) → cntB P n = cntB Q n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [cntB_succ, cntB_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem cntB_pos {P : Nat → Bool} : ∀ n, 0 < cntB P n → ∃ i, i < n ∧ P i = true := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by simp [cntB])
  | succ n ih =>
    intro h
    by_cases hp : P n = true
    · exact ⟨n, by omega, hp⟩
    · rw [cntB_succ, if_neg hp] at h
      obtain ⟨i, hi, hpi⟩ := ih (by omega)
      exact ⟨i, by omega, hpi⟩

/-- **数え上げの鳩の巣**: 述語が真の添字に、m 未満の値を単射に割り当てられるなら、その数は m 以下。 -/
theorem cntB_le_of_inj : ∀ (n m : Nat) (P : Nat → Bool) (g : Nat → Nat),
    (∀ i, i < n → P i = true → g i < m) →
    (∀ i j, i < n → j < n → P i = true → P j = true → g i = g j → i = j) →
    cntB P n ≤ m := by
  intro n
  induction n with
  | zero => intro m _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro m P g hlt hinj
    by_cases hp : P n = true
    · have hv := hlt n (by omega) hp
      have hne : ∀ i, i < n → P i = true → g i ≠ g n := by
        intro i hi hpi e
        have := hinj i n (by omega) (by omega) hpi hp e
        omega
      have key := ih (m - 1) P (fun i => if g i < g n then g i else g i - 1)
        (by
          intro i hi hpi
          have h1 := hlt i (by omega) hpi
          have h2 := hne i hi hpi
          by_cases hc : g i < g n
          · simp only [hc, if_true]; omega
          · simp only [hc, if_false]; omega)
        (by
          intro i j hi hj hpi hpj he
          have h1 := hne i hi hpi
          have h2 := hne j hj hpj
          apply hinj i j (by omega) (by omega) hpi hpj
          by_cases ha : g i < g n <;> by_cases hb : g j < g n <;>
            simp only [ha, hb, if_true, if_false] at he <;> omega)
      rw [cntB_succ, if_pos hp]
      omega
    · rw [cntB_succ, if_neg hp]
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _))
        (ih m P g (fun i hi => hlt i (by omega))
          (fun i j hi hj => hinj i j (by omega) (by omega)))

/-- 三角数 tri k = 0 + 1 + ⋯ + k = k(k+1)/2。 -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

theorem tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := rfl

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  have key : ∀ n, tri a ≤ tri (a + n) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [show a + (n + 1) = (a + n) + 1 by omega, tri_succ]; omega
  have := key (b - a)
  rwa [show a + (b - a) = b by omega] at this

theorem le_tri (a : Nat) : a ≤ tri a := by
  cases a with
  | zero => exact Nat.le_refl _
  | succ a => rw [tri_succ]; omega

theorem two_tri (k : Nat) : 2 * tri k = k * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri_succ, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- tri (m+1) + tri m = (m+1)²。 -/
theorem tri_succ_add_tri (m : Nat) : tri (m + 1) + tri m = (m + 1) ^ 2 := by
  have h1 := two_tri m
  rw [tri_succ, Nat.pow_two]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h1 ⊢
  omega

/-- tri m + tri (m−1) = m²（m ≥ 1）。 -/
theorem tri_add_tri_pred (m : Nat) (hm : 1 ≤ m) : tri m + tri (m - 1) = m ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  exact tri_succ_add_tri k

/-- 1 段の減少: b < a か b = 0 なら a + tri b ≤ tri a。 -/
theorem add_tri_le {a b : Nat} (h : b < a ∨ b = 0) : a + tri b ≤ tri a := by
  rcases h with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have := tri_mono (show b ≤ k by omega)
    rw [tri_succ]; omega
  · subst h; have := le_tri a; show a + 0 ≤ tri a; omega

/-- 後ろへ足す有限和 Σ_{j<n} a j。 -/
def sumB (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumB a n + a n

/-- **狭義減少（0 になるまで）の列の和**: Σ_{j<N} a j + tri (a N) ≤ tri (a 0)。 -/
theorem sumB_le_tri (a : Nat → Nat) (h : ∀ j, a (j + 1) < a j ∨ a (j + 1) = 0) :
    ∀ N, sumB a N + tri (a N) ≤ tri (a 0) := by
  intro N
  induction N with
  | zero => show 0 + tri (a 0) ≤ tri (a 0); omega
  | succ N ih =>
    have := add_tri_le (h N)
    show sumB a N + a N + tri (a (N + 1)) ≤ tri (a 0)
    omega

/-- 凸性 (S): x, y ≤ m、x + y ≤ 2m − 1 なら tri x + tri y ≤ tri m + tri (m − 1)。 -/
theorem tri_convex {x y m : Nat} (hx : x ≤ m) (hy : y ≤ m) (hxy : x + y + 1 ≤ 2 * m) :
    tri x + tri y ≤ tri m + tri (m - 1) := by
  by_cases h1 : x = m
  · subst h1
    have := tri_mono (show y ≤ x - 1 by omega); omega
  · by_cases h2 : y = m
    · subst h2
      have := tri_mono (show x ≤ y - 1 by omega); omega
    · have a1 := tri_mono (show x ≤ m - 1 by omega)
      have a2 := tri_mono (show y ≤ m - 1 by omega)
      have a3 := tri_mono (show m - 1 ≤ m by omega)
      omega

/-! ## 1. 軌道の基本（決定性だけで出るもの） -/

theorem oorb_add {α : Type} (G : α → Option α) (a : α) (i : Nat) :
    ∀ r, oorb G a (i + r) = (oorb G a i).bind (fun p => oorb G p r) := by
  intro r
  induction r with
  | zero =>
    show oorb G a i = (oorb G a i).bind (fun p => some p)
    cases oorb G a i <;> rfl
  | succ r ih =>
    show (oorb G a (i + r)).bind G = (oorb G a i).bind (fun p => (oorb G p r).bind G)
    rw [ih]
    cases oorb G a i <;> rfl

theorem oorb_ne_none_of_le {α : Type} (G : α → Option α) (a : α) {i j : Nat} (hij : i ≤ j)
    (h : oorb G a j ≠ none) : oorb G a i ≠ none := by
  intro hi
  apply h
  have := oorb_none_mono G a i (j - i) hi
  rwa [show i + (j - i) = j by omega] at this

/-- 軌道が道（どこかで未定義）なら、定義されている点は相異なる。 -/
theorem oorb_ne_of_path {α : Type} (G : α → Option α) (a : α) {N : Nat} (hN : oorb G a N = none)
    {i j : Nat} (hij : i < j) (hj : oorb G a j ≠ none) : oorb G a i ≠ oorb G a j := by
  intro he
  have htot := oorb_total_of_repeat G a i j hij he
    (fun m hm => oorb_ne_none_of_le G a hm hj)
  exact htot N hN

/-- 2 つの軌道が 1 点を共有し、片方が全域なら、もう片方も全域。 -/
theorem oorb_total_of_meet {α : Type} (G : α → Option α) (a b : α) {i j : Nat} {p : α}
    (hi : oorb G a i = some p) (hj : oorb G b j = some p) (htot : ∀ n, oorb G b n ≠ none) :
    ∀ n, oorb G a n ≠ none := by
  intro n
  by_cases hn : n ≤ i
  · exact oorb_ne_none_of_le G a hn (by rw [hi]; simp)
  · have e1 := oorb_add G a i (n - i)
    have e2 := oorb_add G b j (n - i)
    rw [show i + (n - i) = n by omega, hi] at e1
    rw [hj] at e2
    rw [e1]
    show oorb G p (n - i) ≠ none
    have := htot (j + (n - i))
    rw [e2] at this
    exact this

/-- 有効な点（向きは L/R、記号は m 未満）から出る道は 2m 歩以内に未定義に当たる。 -/
theorem oorb_path_len {π : Rule} (hZ : NoZ π) {m : Nat} (hcl : Closed π m) {q₀ : Dir × Nat}
    (hq₀ : QValid m q₀) {N : Nat} (hN : oorb (clk π) q₀ N = none) :
    oorb (clk π) q₀ (2 * m) = none := by
  refine Classical.byContradiction fun hne => ?_
  have hdef : ∀ i, i ≤ 2 * m → oorb (clk π) q₀ i ≠ none :=
    fun i hi => oorb_ne_none_of_le _ _ hi hne
  have hcodes : ∀ i, i ≤ 2 * m → qcode ((oorb (clk π) q₀ i).getD q₀) < 2 * m := by
    intro i hi
    cases hq : oorb (clk π) q₀ i with
    | none => exact absurd hq (hdef i hi)
    | some q => exact qcode_lt (oorb_valid hZ hcl _ hq₀ i q hq)
  obtain ⟨i, j, hij, hjN, hq⟩ := pigeon (2 * m)
    (fun i => qcode ((oorb (clk π) q₀ i).getD q₀)) hcodes
  have heq : oorb (clk π) q₀ i = oorb (clk π) q₀ j := by
    cases hqi : oorb (clk π) q₀ i with
    | none => exact absurd hqi (hdef i (by omega))
    | some qi =>
      cases hqj : oorb (clk π) q₀ j with
      | none => exact absurd hqj (hdef j hjN)
      | some qj =>
        simp only [hqi, hqj, Option.getD] at hq
        rw [qcode_inj (oorb_valid hZ hcl _ hq₀ i qi hqi) (oorb_valid hZ hcl _ hq₀ j qj hqj) hq]
  exact oorb_ne_of_path _ _ hN hij (hdef j hjN) heq

/-! ## 2. 点の予算 (C): 道の上の、向き d へ出る点の数 -/

/-- 点 o（軌道の 1 点）が向き d へ出るか。 -/
def exitB (π : Rule) (d : Dir) (o : Option (Dir × Nat)) : Bool :=
  match o with
  | none => false
  | some p =>
    match π p.1 p.2 with
    | none => false
    | some r => decide (r.2 = d)

/-- 点 o で書く記号（未定義なら 0）。 -/
def wsym (π : Rule) (o : Option (Dir × Nat)) : Nat :=
  match o with
  | none => 0
  | some p =>
    match π p.1 p.2 with
    | none => 0
    | some r => r.1

theorem exitB_true {π : Rule} {d : Dir} {o : Option (Dir × Nat)} (h : exitB π d o = true) :
    ∃ p v, o = some p ∧ π p.1 p.2 = some (v, d) ∧ wsym π o = v := by
  cases o with
  | none => exact absurd h (by simp [exitB])
  | some p =>
    simp only [exitB] at h
    cases hr : π p.1 p.2 with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some r =>
      rw [hr] at h
      obtain ⟨v, e⟩ := r
      have he : e = d := of_decide_eq_true h
      subst he
      exact ⟨p, v, rfl, hr, by simp [wsym, hr]⟩

theorem exitB_of {π : Rule} {d : Dir} {p : Dir × Nat} {v : Nat} (h : π p.1 p.2 = some (v, d)) :
    exitB π d (some p) = true := by
  simp [exitB, h]

theorem exitB_ne {π : Rule} {d e : Dir} {p : Dir × Nat} {v : Nat} (h : π p.1 p.2 = some (v, e))
    (hde : e ≠ d) : exitB π d (some p) = false := by
  simp [exitB, h, hde]

/-- 軌道 q₀ の最初の n 点のうち、向き d へ出る点の数。 -/
def oc (π : Rule) (q₀ : Dir × Nat) (d : Dir) (n : Nat) : Nat :=
  cntB (fun i => exitB π d (oorb (clk π) q₀ i)) n

theorem oc_succ (π : Rule) (q₀ : Dir × Nat) (d : Dir) (n : Nat) :
    oc π q₀ d (n + 1) = oc π q₀ d n + if exitB π d (oorb (clk π) q₀ n) then 1 else 0 := rfl

theorem oc_mono (π : Rule) (q₀ : Dir × Nat) (d : Dir) {n n' : Nat} (h : n ≤ n') :
    oc π q₀ d n ≤ oc π q₀ d n' := cntB_mono' _ h

/-- **点の予算 (C) と (D)**: 軌道が道なら、向き d へ出る点の数は m 以下
    （同じ向きへ出る点は書く記号が相異なる＝可逆性、記号は m 未満＝閉じている）。 -/
theorem oc_le_of_path {π : Rule} (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hcl : Closed π m)
    {q₀ : Dir × Nat} (hq₀ : QValid m q₀) {N : Nat} (hN : oorb (clk π) q₀ N = none)
    (d : Dir) (n : Nat) : oc π q₀ d n ≤ m := by
  apply cntB_le_of_inj n m _ (fun i => wsym π (oorb (clk π) q₀ i))
  · intro i _ hP
    obtain ⟨p, v, ho, hπ, hw⟩ := exitB_true hP
    have hv : QValid m p := oorb_valid hZ hcl q₀ hq₀ i p ho
    show wsym π (oorb (clk π) q₀ i) < m
    rw [hw]; exact hcl _ _ _ _ hv.2 hπ
  · intro i j _ _ hPi hPj he
    obtain ⟨p, v, ho, hπ, hw⟩ := exitB_true hPi
    obtain ⟨p', v', ho', hπ', hw'⟩ := exitB_true hPj
    have hvv : v = v' := by
      have : wsym π (oorb (clk π) q₀ i) = wsym π (oorb (clk π) q₀ j) := he
      rw [hw, hw'] at this; exact this
    subst hvv
    obtain ⟨h1, h2⟩ := hrev _ _ _ _ _ _ hπ hπ'
    have hpp : p = p' := Prod.ext h1 h2
    refine Classical.byContradiction fun hne => ?_
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact oorb_ne_of_path _ _ hN h (by rw [ho']; simp) (by rw [ho, ho', hpp])
    · exact oorb_ne_of_path _ _ hN h (by rw [ho]; simp) (by rw [ho, ho', hpp])

/-- 予算の 1 点上乗せ: 道の外に、向き d へ出る有効な点がもう 1 つあれば、道の点の数は m − 1 以下。 -/
theorem oc_add_one_le_of_path {π : Rule} (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hcl : Closed π m)
    {q₀ : Dir × Nat} (hq₀ : QValid m q₀) {N : Nat} (hN : oorb (clk π) q₀ N = none)
    (d : Dir) (n : Nat) {p₁ : Dir × Nat} {v₁ : Nat} (hπ₁ : π p₁.1 p₁.2 = some (v₁, d))
    (hv₁ : QValid m p₁) (hout : ∀ i, oorb (clk π) q₀ i ≠ some p₁) :
    oc π q₀ d n + 1 ≤ m := by
  let P : Nat → Bool := fun i => decide (i = n) || exitB π d (oorb (clk π) q₀ i)
  let g : Nat → Nat := fun i => if i = n then v₁ else wsym π (oorb (clk π) q₀ i)
  have hcnt : cntB P (n + 1) = oc π q₀ d n + 1 := by
    rw [cntB_succ]
    have hP : P n = true := by simp [P]
    rw [if_pos hP]
    congr 1
    apply cntB_congr
    intro i hi
    simp [P, show i ≠ n by omega]
  rw [← hcnt]
  apply cntB_le_of_inj (n + 1) m P g
  · intro i hi hPi
    by_cases hin : i = n
    · simp only [g, hin, if_true]; exact hcl _ _ _ _ hv₁.2 hπ₁
    · have hPi' : exitB π d (oorb (clk π) q₀ i) = true := by simpa [P, hin] using hPi
      obtain ⟨p, v, ho, hπ, hw⟩ := exitB_true hPi'
      have hv : QValid m p := oorb_valid hZ hcl q₀ hq₀ i p ho
      simp only [g, hin, if_false]; rw [hw]; exact hcl _ _ _ _ hv.2 hπ
  · -- 道の点が p₁ と同じ記号を書くなら、可逆性から p₁ そのもの（道の外という仮定に反する）
    have key : ∀ i, i ≠ n → P i = true → g i ≠ v₁ := by
      intro i hin hPi he
      have hPi' : exitB π d (oorb (clk π) q₀ i) = true := by simpa [P, hin] using hPi
      obtain ⟨p, v, ho, hπ, hw⟩ := exitB_true hPi'
      have hvv : v = v₁ := by simp only [g, hin, if_false] at he; rw [hw] at he; exact he
      subst hvv
      obtain ⟨h1, h2⟩ := hrev _ _ _ _ _ _ hπ hπ₁
      exact hout i (by rw [ho, Prod.ext h1 h2])
    intro i j hi hj hPi hPj he
    by_cases hin : i = n <;> by_cases hjn : j = n
    · rw [hin, hjn]
    · exact absurd (by simp only [g, hin, if_true] at he; exact he.symm) (key j hjn hPj)
    · exact absurd (by simp only [g, hjn, if_true] at he; exact he) (key i hin hPi)
    · have hPi' : exitB π d (oorb (clk π) q₀ i) = true := by simpa [P, hin] using hPi
      have hPj' : exitB π d (oorb (clk π) q₀ j) = true := by simpa [P, hjn] using hPj
      obtain ⟨p, v, ho, hπ, hw⟩ := exitB_true hPi'
      obtain ⟨p', v', ho', hπ', hw'⟩ := exitB_true hPj'
      have hvv : v = v' := by
        simp only [g, hin, hjn, if_false] at he; rw [hw, hw'] at he; exact he
      subst hvv
      obtain ⟨h1, h2⟩ := hrev _ _ _ _ _ _ hπ hπ'
      have hpp : p = p' := Prod.ext h1 h2
      refine Classical.byContradiction fun hne => ?_
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact oorb_ne_of_path _ _ hN h (by rw [ho']; simp) (by rw [ho, ho', hpp])
      · exact oorb_ne_of_path _ _ hN h (by rw [ho]; simp) (by rw [ho, ho', hpp])

/-- 道の上で R・L へ出る点の合計は、未定義に当たる番号 K より 1 少ない数以下。 -/
theorem oc_RL_le {π : Rule} (q₀ : Dir × Nat) {K : Nat} (hK : oorb (clk π) q₀ K = none) :
    ∀ n, oc π q₀ Dir.R n + oc π q₀ Dir.L n ≤ min n (K - 1) := by
  intro n
  induction n with
  | zero => show 0 + 0 ≤ min 0 (K - 1); omega
  | succ n ih =>
    rw [oc_succ, oc_succ]
    -- n 番の点が出るなら、n+1 番の点は定義されている
    have hnext : ∀ d, exitB π d (oorb (clk π) q₀ n) = true → n + 1 < K := by
      intro d h
      obtain ⟨p, v, ho, hπ, _⟩ := exitB_true h
      refine Classical.byContradiction fun hc => ?_
      have hnone := oorb_none_mono (clk π) q₀ K (n + 1 - K) hK
      rw [show K + (n + 1 - K) = n + 1 by omega] at hnone
      have : oorb (clk π) q₀ (n + 1) = (oorb (clk π) q₀ n).bind (clk π) := rfl
      rw [this, ho] at hnone
      simp [clk, hπ] at hnone
    cases hR : exitB π Dir.R (oorb (clk π) q₀ n) <;>
      cases hL : exitB π Dir.L (oorb (clk π) q₀ n)
    · simp only [Bool.false_eq_true, if_false]; omega
    · have := hnext _ hL; simp only [Bool.false_eq_true, if_false, if_true]; omega
    · have := hnext _ hR; simp only [Bool.false_eq_true, if_false, if_true]; omega
    · exfalso
      obtain ⟨p, v, ho, hπ, _⟩ := exitB_true hR
      obtain ⟨p', v', ho', hπ', _⟩ := exitB_true hL
      rw [ho] at ho'
      have : p = p' := Option.some.inj ho'
      subst this
      rw [hπ] at hπ'
      have := congrArg Prod.snd (Option.some.inj hπ')
      exact Dir.noConfusion this

/-! ## 3. 補題 1（セルの訪問列は軌道）の全セル版: 開始の向きが L の実行 -/

/-- 開始の向きが L の実行で、セル x の最初の訪問の点: x が開始位置より右なら (R, 記号)、そうでなければ (L, 記号)。 -/
def ip0 (c : Conf2) (x : Int) : Dir × Nat := (if c.pos < x then Dir.R else Dir.L, c.tape x)

section Clock2
variable {π : Rule} {c : Conf2} {T : Nat}

/-- 連続する 2 回の訪問: 次の訪問の点は、前の訪問の点に `clk` を当てたもの。 -/
theorem HaltRun.clock_next (hZ : NoZ π) (hR : HaltRun π c T) (x : Int) {t' t : Nat}
    (ht't : t' < t) (htT : t ≤ T) (h' : P π c t' = x) (h : P π c t = x)
    (hnv : ∀ u, t' < u → u < t → P π c u ≠ x) :
    clk π ((tr π c t').dir, (tr π c t').tape x) = some ((tr π c t).dir, (tr π c t).tape x) := by
  have hst := hR.step t' (by omega)
  obtain ⟨v, d', hr, htp, hps, _⟩ := step2_some π hst
  have hread : (tr π c t').tape (tr π c t').pos = (tr π c t').tape x := by
    show (tr π c t').tape (P π c t') = _; rw [h']
  rw [hread] at hr
  have hne1 : t' + 1 ≠ t := by
    intro he
    have := hR.move1 hZ t' (by omega)
    rw [he] at this; omega
  have htape : (tr π c t).tape x = v := by
    have e : t = (t' + 1) + (t - (t' + 1)) := by omega
    rw [e, hR.cell_frozen x (t' + 1) (t - (t' + 1)) (by omega)
      (fun u h1 h2 => hnv u (by omega) (by omega)), htp]
    show write (tr π c t').tape (tr π c t').pos v x = v
    rw [show (tr π c t').pos = x from h']; exact write_at _ _ _
  have hz := hZ _ _ _ _ hr
  simp only [clk, hr, Option.map]
  rw [htape]
  have hside := hR.same_side hZ x (t' + 1) (t - 1 - (t' + 1)) (by omega)
    (fun u h1 h2 => hnv u (by omega) (by omega))
  rw [show t' + 1 + (t - 1 - (t' + 1)) = t - 1 by omega] at hside
  obtain ⟨tm, htm⟩ : ∃ tm, t = tm + 1 := ⟨t - 1, by omega⟩
  rw [htm, show tm + 1 - 1 = tm by omega] at hside
  rw [htm] at h ⊢
  cases d' with
  | Z => exact absurd rfl hz
  | R =>
    have hp1 : P π c (t' + 1) = x + 1 := by
      show (tr π c (t' + 1)).pos = _; rw [hps, show (tr π c t').pos = x from h']; rfl
    have := hside.2 (by omega)
    rcases hR.stepMove hZ tm (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
    · omega
    · rw [hd]; rfl
  | L =>
    have hp1 : P π c (t' + 1) = x - 1 := by
      show (tr π c (t' + 1)).pos = _; rw [hps, show (tr π c t').pos = x from h']; rfl
    have := hside.1 (by omega)
    rcases hR.stepMove hZ tm (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
    · rw [hd]; rfl
    · omega

/-- **補題 1（全セル版）**: 開始の向きが L の停止する実行で、セル x の i 回目の訪問の点（向き, 記号）は
    最初の点 `ip0 c x` に `clk` を i−1 回当てたもの。右のセル（x > 開始位置）・根（x = 開始位置）・
    左のセル（x < 開始位置）のどれでもよい（既存の `HaltRun.clock` は右のセルだけ）。 -/
theorem HaltRun.clockL (hZ : NoZ π) (hR : HaltRun π c T) (hd : c.dir = Dir.L) (x : Int) :
    ∀ (N t : Nat), t < N → t ≤ T → P π c t = x →
      oorb (clk π) (ip0 c x) (Vis π c x t) = some ((tr π c t).dir, (tr π c t).tape x) := by
  intro N
  induction N with
  | zero => intro t ht; omega
  | succ N ih =>
    intro t htN htT hPt
    by_cases hv : Vis π c x t = 0
    · rw [hv]
      have hnv : ∀ u, u < t → P π c u ≠ x := by
        intro u hu he
        have := Vis_mono π c x (u + 1) (t - (u + 1))
        rw [show u + 1 + (t - (u + 1)) = t by omega, Vis_succ_of π c x u he] at this
        omega
      rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · -- 時刻 0: 開始位置のセル（根）
        subst ht0
        have hx : c.pos = x := hPt
        subst hx
        show some (ip0 c c.pos) = some ((tr π c 0).dir, (tr π c 0).tape c.pos)
        rw [tr_zero]
        simp [ip0, hd]
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hside := hR.same_side hZ x 0 t' (by omega) (fun u _ h2 => hnv u (by omega))
        rw [Nat.zero_add] at hside
        have hc0 : c.pos ≠ x := fun he => hnv 0 (by omega) he
        have htape := hR.cell_frozen x 0 (t' + 1) (by omega) (fun u _ h2 => hnv u (by omega))
        rw [Nat.zero_add] at htape
        rw [htape, tr_zero]
        rcases Int.lt_or_gt_of_ne hc0 with hlt | hgt
        · have h1 : P π c t' < x := hside.1 hlt
          rcases hR.stepMove hZ t' (by omega) with ⟨hp, hdd⟩ | ⟨hp, hdd⟩
          · simp only [ip0, hlt, if_true, hdd]; rfl
          · omega
        · have h1 : x < P π c t' := hside.2 hgt
          rcases hR.stepMove hZ t' (by omega) with ⟨hp, hdd⟩ | ⟨hp, hdd⟩
          · omega
          · simp only [ip0, show ¬ c.pos < x by omega, if_false, hdd]; rfl
    · obtain ⟨u₀, hu₀a, hu₀b⟩ : ∃ u, u < t ∧ P π c u = x := by
        refine Classical.byContradiction fun hn => hv ?_
        have := Vis_const π c x 0 t (fun u _ h2 he => hn ⟨u, by omega, he⟩)
        rw [Nat.zero_add] at this; rw [this]; rfl
      obtain ⟨t', ht'a, ht'b, ht'c, ht'd⟩ :=
        exists_last (fun u => P π c u = x) (t - 1 - u₀) u₀ hu₀b
      have ht't : t' < t := by omega
      have hnv : ∀ u, t' < u → u < t → P π c u ≠ x := fun u h1 h2 => ht'd u h1 (by omega)
      have IH := ih t' (by omega) (by omega) ht'c
      have hVis : Vis π c x t = Vis π c x t' + 1 := by
        have e : t = (t' + 1) + (t - (t' + 1)) := by omega
        rw [e, Vis_const π c x (t' + 1) _ (fun u h1 h2 => hnv u (by omega) (by omega)),
          Vis_succ_of π c x t' ht'c]
      rw [hVis]
      show (oorb (clk π) (ip0 c x) (Vis π c x t')).bind (clk π) = _
      rw [IH]
      exact hR.clock_next hZ x ht't htT ht'c hPt hnv

/-- 停止の時刻の点では `clk` が未定義。 -/
theorem HaltRun.clk_halt (hR : HaltRun π c T) :
    clk π ((tr π c T).dir, (tr π c T).tape (P π c T)) = none := by
  have h := hR.halt
  unfold step2 at h
  show (π (tr π c T).dir ((tr π c T).tape (tr π c T).pos)).map _ = none
  cases hr : π (tr π c T).dir ((tr π c T).tape (tr π c T).pos) with
  | none => rfl
  | some r => rw [hr] at h; exact absurd h (by simp)

/-- **停止したセルの軌道は道**: 停止したセル x_h の軌道は、訪問回数 + 1 番で未定義に当たる。 -/
theorem HaltRun.halt_orbit (hZ : NoZ π) (hR : HaltRun π c T) (hd : c.dir = Dir.L) :
    oorb (clk π) (ip0 c (P π c T)) (Vis π c (P π c T) T + 1) = none := by
  have h := hR.clockL hZ hd (P π c T) (T + 1) T (by omega) (Nat.le_refl _) rfl
  show (oorb (clk π) (ip0 c (P π c T)) (Vis π c (P π c T) T)).bind (clk π) = none
  rw [h]; exact hR.clk_halt

/-! ## 4. 出口の数え上げ (D): セルから右・左へ出た回数は、軌道の点のうち R・L へ出る点の数 -/

theorem EntL_succ_of (π : Rule) (c : Conf2) (a : Int) (t : Nat) (h : LStep π c a t) :
    EntL π c a (t + 1) = EntL π c a t + 1 := by simp [EntL, h]

theorem EntL_succ_not (π : Rule) (c : Conf2) (a : Int) (t : Nat) (h : ¬ LStep π c a t) :
    EntL π c a (t + 1) = EntL π c a t := by simp [EntL, h]

/-- セル x から時刻 t までに右へ出た回数（= [x+1,∞) への入場回数）は、軌道 `ip0 c x` の
    最初の Vis 点のうち R へ出る点の数。 -/
theorem HaltRun.Ent_eq_oc (hZ : NoZ π) (hR : HaltRun π c T) (hd : c.dir = Dir.L) (x : Int) :
    ∀ t, t ≤ T → Ent π c (x + 1) t = oc π (ip0 c x) Dir.R (Vis π c x t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    by_cases hP : P π c t = x
    · rw [Vis_succ_of π c x t hP, oc_succ, ← IH,
        hR.clockL hZ hd x (t + 1) t (by omega) (by omega) hP]
      obtain ⟨v, d', hr, _, hps, _⟩ := step2_some π (hR.step t (by omega))
      have hread : (tr π c t).tape (tr π c t).pos = (tr π c t).tape x := by
        show (tr π c t).tape (P π c t) = _; rw [hP]
      rw [hread] at hr
      have hpos : P π c (t + 1) = move d' x := by
        show (tr π c (t + 1)).pos = _; rw [hps, show (tr π c t).pos = x from hP]
      cases d' with
      | Z => exact absurd rfl (hZ _ _ _ _ hr)
      | R =>
        rw [exitB_of (p := ((tr π c t).dir, (tr π c t).tape x)) hr, if_pos rfl,
          Ent_succ_of π c (x + 1) t ⟨by omega, by rw [hpos, move_R]⟩]
      | L =>
        rw [exitB_ne (p := ((tr π c t).dir, (tr π c t).tape x)) hr (by decide),
          Ent_succ_not π c (x + 1) t (fun h => by have := h.2; rw [hpos, move_L] at this; omega)]
        simp
    · rw [Vis_succ_not π c x t hP,
        Ent_succ_not π c (x + 1) t (fun h => hP (by have := h.1; omega))]
      exact IH

/-- セル x から時刻 t までに左へ出た回数（= (−∞,x−1] への入場回数）は、軌道 `ip0 c x` の
    最初の Vis 点のうち L へ出る点の数。 -/
theorem HaltRun.EntL_eq_oc (hZ : NoZ π) (hR : HaltRun π c T) (hd : c.dir = Dir.L) (x : Int) :
    ∀ t, t ≤ T → EntL π c x t = oc π (ip0 c x) Dir.L (Vis π c x t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    by_cases hP : P π c t = x
    · rw [Vis_succ_of π c x t hP, oc_succ, ← IH,
        hR.clockL hZ hd x (t + 1) t (by omega) (by omega) hP]
      obtain ⟨v, d', hr, _, hps, _⟩ := step2_some π (hR.step t (by omega))
      have hread : (tr π c t).tape (tr π c t).pos = (tr π c t).tape x := by
        show (tr π c t).tape (P π c t) = _; rw [hP]
      rw [hread] at hr
      have hpos : P π c (t + 1) = move d' x := by
        show (tr π c (t + 1)).pos = _; rw [hps, show (tr π c t).pos = x from hP]
      cases d' with
      | Z => exact absurd rfl (hZ _ _ _ _ hr)
      | L =>
        rw [exitB_of (p := ((tr π c t).dir, (tr π c t).tape x)) hr, if_pos rfl,
          EntL_succ_of π c x t ⟨hP, by rw [hpos, move_L]⟩]
      | R =>
        rw [exitB_ne (p := ((tr π c t).dir, (tr π c t).tape x)) hr (by decide),
          EntL_succ_not π c x t (fun h => by have := h.2; rw [hpos, move_R] at this; omega)]
        simp
    · rw [Vis_succ_not π c x t hP, EntL_succ_not π c x t (fun h => hP h.1)]
      exact IH

/-! ## 5. (D′) 辺の上りと下りの釣り合い -/

/-- **(D′)**: 辺 (k−1, k) を上った回数（`Ent k`）と下った回数（`EntL k`）の差は、始点と時刻 t の
    位置が k 以上かどうかだけで決まる。 -/
theorem HaltRun.balance (hZ : NoZ π) (hR : HaltRun π c T) (k : Int) :
    ∀ t, t ≤ T → Ent π c k t + (if k ≤ P π c 0 then 1 else 0) =
      EntL π c k t + (if k ≤ P π c t then 1 else 0) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    rcases hR.move1 hZ t (by omega) with hm | hm
    · have hnL : ¬ LStep π c k t := fun h => by have := h.1; have := h.2; omega
      rw [EntL_succ_not π c k t hnL]
      by_cases hE : P π c t = k - 1
      · rw [Ent_succ_of π c k t ⟨hE, by omega⟩]
        rw [if_neg (show ¬ k ≤ P π c t by omega)] at IH
        rw [if_pos (show k ≤ P π c (t + 1) by omega)]
        omega
      · rw [Ent_succ_not π c k t (fun h => hE h.1)]
        by_cases a : k ≤ P π c t
        · rw [if_pos a] at IH; rw [if_pos (show k ≤ P π c (t + 1) by omega)]; omega
        · rw [if_neg a] at IH; rw [if_neg (show ¬ k ≤ P π c (t + 1) by omega)]; omega
    · have hnE : ¬ EntStep π c k t := fun h => by have := h.1; have := h.2; omega
      rw [Ent_succ_not π c k t hnE]
      by_cases hL : P π c t = k
      · rw [EntL_succ_of π c k t ⟨hL, by omega⟩]
        rw [if_pos (show k ≤ P π c t by omega)] at IH
        rw [if_neg (show ¬ k ≤ P π c (t + 1) by omega)]
        omega
      · rw [EntL_succ_not π c k t (fun h => hL h.1)]
        by_cases a : k ≤ P π c t
        · rw [if_pos a] at IH; rw [if_pos (show k ≤ P π c (t + 1) by omega)]; omega
        · rw [if_neg a] at IH; rw [if_neg (show ¬ k ≤ P π c (t + 1) by omega)]; omega

/-! ## 6. (A) 帳簿と (B) 深さの和 -/

/-- 外向きの移動の数（右側）: 0 以上の位置から右へ動いた回数。 -/
def outR (π : Rule) (c : Conf2) : Nat → Nat
  | 0 => 0
  | t + 1 => outR π c t + if 0 ≤ P π c t ∧ P π c (t + 1) = P π c t + 1 then 1 else 0

/-- 外向きの移動の数（左側）: 0 以下の位置から左へ動いた回数。 -/
def outL (π : Rule) (c : Conf2) : Nat → Nat
  | 0 => 0
  | t + 1 => outL π c t + if P π c t ≤ 0 ∧ P π c (t + 1) = P π c t - 1 then 1 else 0

/-- **(A) 帳簿**: 位置 0 から出た実行では、時刻 t までの移動の数 t と |位置| の和は、
    外向きの移動の数の 2 倍（紙の T = 2E − |x_h| + 1 の、停止の 1 歩を数えない形）。 -/
theorem HaltRun.ledger (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0) :
    ∀ t, t ≤ T → t + (P π c t).natAbs = 2 * (outR π c t + outL π c t) := by
  intro t
  induction t with
  | zero => intro _; show 0 + (c.pos).natAbs = 2 * (0 + 0); rw [h0]; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    simp only [outR, outL]
    rcases hR.move1 hZ t (by omega) with hm | hm
    · rw [if_neg (show ¬ (P π c t ≤ 0 ∧ P π c (t + 1) = P π c t - 1) from fun h => by omega)]
      by_cases a : 0 ≤ P π c t
      · rw [if_pos ⟨a, hm⟩]; omega
      · rw [if_neg (fun h => a h.1)]; omega
    · rw [if_neg (show ¬ (0 ≤ P π c t ∧ P π c (t + 1) = P π c t + 1) from fun h => by omega)]
      by_cases a : P π c t ≤ 0
      · rw [if_pos ⟨a, hm⟩]; omega
      · rw [if_neg (fun h => a h.1)]; omega

theorem sumB_add (f g : Nat → Nat) : ∀ N, sumB (fun j => f j + g j) N = sumB f N + sumB g N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    show sumB (fun j => f j + g j) N + (f N + g N) = (sumB f N + f N) + (sumB g N + g N)
    rw [ih]; omega

/-- ある時刻の 1 歩が、どの境界 1 + j（j < N）の入場か。 -/
theorem ent_ind_sum (π : Rule) (c : Conf2) (t : Nat) : ∀ N : Nat,
    sumB (fun j => if EntStep π c (1 + (j : Int)) t then 1 else 0) N =
      if 0 ≤ P π c t ∧ P π c t < N ∧ P π c (t + 1) = P π c t + 1 then 1 else 0 := by
  intro N
  induction N with
  | zero => rw [if_neg (fun h => by have := h.1; have := h.2.1; omega)]; rfl
  | succ N ih =>
    show sumB _ N + (if EntStep π c (1 + ((N : Nat) : Int)) t then 1 else 0) = _
    rw [ih]
    by_cases hA : 0 ≤ P π c t ∧ P π c t < N ∧ P π c (t + 1) = P π c t + 1
    · have hB : ¬ EntStep π c (1 + (N : Int)) t := fun h => by have := h.1; have := hA.2.1; omega
      rw [if_pos hA, if_neg hB, if_pos ⟨hA.1, by have := hA.2.1; omega, hA.2.2⟩]
    · by_cases hB : EntStep π c (1 + (N : Int)) t
      · have b1 := hB.1
        have b2 := hB.2
        rw [if_neg hA, if_pos hB, if_pos ⟨by omega, by omega, by omega⟩]
      · have hC : ¬ (0 ≤ P π c t ∧ P π c t < ((N + 1 : Nat) : Int) ∧
            P π c (t + 1) = P π c t + 1) := by
          intro h
          obtain ⟨a, b, d⟩ := h
          by_cases hN : P π c t = N
          · exact hB ⟨by omega, by omega⟩
          · exact hA ⟨a, by omega, d⟩
        rw [if_neg hA, if_neg hB, if_neg hC]

/-- 右側の外向きの移動の数は、各境界 [1+j,∞) への入場回数の和（位置が N 未満にとどまる間）。 -/
theorem outR_eq_sum (π : Rule) (c : Conf2) (N : Nat) : ∀ t, (∀ s, s < t → P π c s < N) →
    outR π c t = sumB (fun j => Ent π c (1 + (j : Int)) t) N := by
  intro t
  induction t with
  | zero =>
    intro _
    show 0 = sumB (fun j => Ent π c (1 + (j : Int)) 0) N
    have : ∀ M, sumB (fun j => Ent π c (1 + (j : Int)) 0) M = 0 := by
      intro M; induction M with
      | zero => rfl
      | succ M ih => show sumB _ M + 0 = 0; rw [ih]
    rw [this]
  | succ t ih =>
    intro h
    have IH := ih (fun s hs => h s (by omega))
    have e : (fun j : Nat => Ent π c (1 + (j : Int)) (t + 1)) =
        fun j : Nat => Ent π c (1 + (j : Int)) t + if EntStep π c (1 + (j : Int)) t then 1 else 0 := rfl
    show outR π c t + _ = _
    rw [e, sumB_add, ← IH, ent_ind_sum]
    have ht := h t (by omega)
    by_cases a : 0 ≤ P π c t ∧ P π c (t + 1) = P π c t + 1
    · rw [if_pos a, if_pos ⟨a.1, ht, a.2⟩]
    · rw [if_neg a, if_neg (fun h' => a ⟨h'.1, h'.2.2⟩)]

/-- **(B) 右側の深さの和**: 空白テープの位置 0 から出た停止する実行で、右側の外向きの移動の数は
    tri e₁ 以下（e₁ = [1,∞) への入場回数。各境界の入場回数は奥へ行くほど狭義に減る＝`depth_step`）。 -/
theorem HaltRun.outR_le (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0)
    (hblank : ∀ x, c.tape x = 0) : outR π c T ≤ tri (Ent π c 1 T) := by
  have hdb := hR.depth_bound hZ 1 (fun x _ => hblank x) (by omega)
  have hsum := outR_eq_sum π c (Ent π c 1 T + 1) T
    (fun s hs => by have := hdb s (by omega); push_cast; omega)
  rw [hsum]
  have hdec : ∀ j : Nat, Ent π c (1 + ((j + 1 : Nat) : Int)) T < Ent π c (1 + (j : Int)) T ∨
      Ent π c (1 + ((j + 1 : Nat) : Int)) T = 0 := by
    intro j
    have := hR.depth_step hZ (1 + (j : Int)) (fun x _ => hblank x) (by omega)
    rw [show (1 + ((j + 1 : Nat) : Int)) = 1 + (j : Int) + 1 by push_cast; omega]
    exact this
  have key := sumB_le_tri (fun j => Ent π c (1 + (j : Int)) T) hdec (Ent π c 1 T + 1)
  have e0 : Ent π c (1 + ((0 : Nat) : Int)) T = Ent π c 1 T := by
    rw [show (1 + ((0 : Nat) : Int)) = 1 by omega]
  rw [e0] at key
  omega

theorem outL_eq_mir (π : Rule) (c : Conf2) : ∀ t, outL π c t = outR (mirπ π) (mirC c) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [outR, outL]
    rw [ih, P_mir, P_mir]
    by_cases a : P π c t ≤ 0 ∧ P π c (t + 1) = P π c t - 1
    · rw [if_pos a, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg a, if_neg (fun h => a ⟨by omega, by omega⟩)]

/-- **(B) 左側の深さの和**: 左側の外向きの移動の数は tri e₋₁ 以下（e₋₁ = (−∞,−1] への入場回数）。 -/
theorem HaltRun.outL_le (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0)
    (hblank : ∀ x, c.tape x = 0) : outL π c T ≤ tri (EntL π c 0 T) := by
  rw [outL_eq_mir, EntL_eq_mir]
  have := hR.mir.outR_le (NoZ_mir hZ) (by show -c.pos = 0; omega)
    (fun x => by show c.tape (-x) = 0; exact hblank _)
  rwa [show (1 : Int) - 0 = 1 by omega]

/-- **(B) 左の 1 段**（`HaltRun.depth_step` の鏡像）: (−∞,a−2] への入場は (−∞,a−1] への入場より真に少ない（0 でなければ）。 -/
theorem HaltRun.depth_step_left (hZ : NoZ π) (hR : HaltRun π c T) (a : Int)
    (hblank : ∀ x, x ≤ a - 1 → c.tape x = 0) (h0 : a ≤ c.pos) :
    EntL π c (a - 1) T < EntL π c a T ∨ EntL π c (a - 1) T = 0 := by
  rw [EntL_eq_mir, EntL_eq_mir]
  have := hR.mir.depth_step (NoZ_mir hZ) (1 - a)
    (fun x hx => by show c.tape (-x) = 0; exact hblank (-x) (by omega))
    (by show -c.pos < 1 - a; omega)
  rwa [show (1 : Int) - (a - 1) = 1 - a + 1 by omega]

end Clock2

/-! ## 7. 根と左の鎖、e₁・e₋₁ の上界 -/

section Main
variable {π : Rule} {c : Conf2} {T : Nat}

theorem ip0_blank_pos (c : Conf2) (h0 : c.pos = 0) (hblank : ∀ x, c.tape x = 0) {x : Int}
    (hx : 0 < x) : ip0 c x = (Dir.R, 0) := by
  simp [ip0, h0, hblank, hx]

theorem ip0_blank_nonpos (c : Conf2) (h0 : c.pos = 0) (hblank : ∀ x, c.tape x = 0) {x : Int}
    (hx : x ≤ 0) : ip0 c x = (Dir.L, 0) := by
  simp [ip0, h0, hblank, show ¬ (0 : Int) < x by omega]

theorem ip0_valid (c : Conf2) (hblank : ∀ x, c.tape x = 0) {m : Nat} (hm : 1 ≤ m) (x : Int) :
    QValid m (ip0 c x) := by
  refine ⟨?_, ?_⟩
  · show (if c.pos < x then Dir.R else Dir.L) ≠ Dir.Z
    split <;> simp
  · show c.tape x < m
    rw [hblank]; omega

/-- **(D′) の系**: 位置 0 から出て右（x_h ≥ 1）で止まるなら、e₁ = (セル 1 から左へ戻った回数) + 1
    （戻らなかった遠征は最後の 1 回だけ）。 -/
theorem HaltRun.ent1_right (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0)
    (hx : 1 ≤ P π c T) : Ent π c 1 T = EntL π c 1 T + 1 := by
  have hbal := hR.balance hZ 1 T (Nat.le_refl _)
  rw [if_neg (show ¬ (1 : Int) ≤ P π c 0 by show ¬ (1 : Int) ≤ c.pos; omega), if_pos hx] at hbal
  omega

/-- 停止が右（x_h ≥ 1）なら、根の最後の訪問は R へ出る。 -/
theorem HaltRun.root_last_R (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0)
    (hd : c.dir = Dir.L) (hx : 1 ≤ P π c T) :
    1 ≤ Vis π c 0 T ∧
      oc π (ip0 c 0) Dir.R (Vis π c 0 T) = oc π (ip0 c 0) Dir.R (Vis π c 0 T - 1) + 1 := by
  have hP0 : P π c 0 = 0 := h0
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · exfalso; rw [h] at hx; omega
    · exact h
  obtain ⟨s, _, hsT, hs0, hsL⟩ := exists_last (fun u => P π c u = 0) (T - 1) 0 hP0
  have hs0' : P π c s = 0 := hs0
  have hsT' : s < T := by omega
  have hnv : ∀ u, s < u → u ≤ T → P π c u ≠ 0 := by
    intro u h1 h2
    by_cases hu : u = T
    · rw [hu]; omega
    · exact hsL u h1 (by omega)
  have hVis : Vis π c 0 T = Vis π c 0 s + 1 := by
    have e : T = (s + 1) + (T - (s + 1)) := by omega
    rw [e, Vis_const π c 0 (s + 1) _ (fun u h1 h2 => hnv u (by omega) (by omega)),
      Vis_succ_of π c 0 s hs0']
  have hup : P π c (s + 1) = 1 := by
    rcases hR.move1 hZ s hsT' with h | h
    · omega
    · exfalso
      have hside := hR.same_side hZ 0 (s + 1) (T - (s + 1)) (by omega)
        (fun u h1 h2 => hnv u (by omega) (by omega))
      rw [show s + 1 + (T - (s + 1)) = T by omega] at hside
      have := hside.1 (by omega)
      omega
  have hE : EntStep π c 1 s := ⟨by omega, hup⟩
  have a1 := hR.Ent_eq_oc hZ hd 0 s (by omega)
  have a2 := hR.Ent_eq_oc hZ hd 0 (s + 1) (by omega)
  rw [Vis_succ_of π c 0 s hs0'] at a2
  rw [show (0 : Int) + 1 = 1 by omega] at a1 a2
  rw [Ent_succ_of π c 1 s hE] at a2
  refine ⟨by omega, ?_⟩
  rw [hVis, show Vis π c 0 s + 1 - 1 = Vis π c 0 s by omega]
  omega

/-- **根と左の鎖**: 空白テープの位置 0・向き L から出て右（x_h ≥ 1）で止まるなら、e₋₁ < e₁。
    根とセル −1 は同じ軌道 O_L = 軌道 (L,0) をたどる。根の訪問列は R へ出る点で終わり、
    R へ出る点の数が e₁、L へ出る点の数が e₋₁。セル −1 では R へ出る点の数が e₋₁（左の遠征はすべて戻る）、
    L へ出る点の数が e₋₂。e₋₁ ≥ e₁ ならセル −1 の訪問列は根の訪問列を含み、e₋₂ ≥ e₋₁ ≥ 1 が
    左の 1 段（狭義減少）に反する。紙の §2.1 の場合 3a/3b の細分（g(k)・λ・ρ）の代わり。 -/
theorem HaltRun.root_left (hZ : NoZ π) (hR : HaltRun π c T) (h0 : c.pos = 0)
    (hd : c.dir = Dir.L) (hblank : ∀ x, c.tape x = 0) (hx : 1 ≤ P π c T) :
    EntL π c 0 T < Ent π c 1 T := by
  have hip : ip0 c (-1) = ip0 c 0 := by
    rw [ip0_blank_nonpos c h0 hblank (show (-1 : Int) ≤ 0 by omega),
      ip0_blank_nonpos c h0 hblank (Int.le_refl 0)]
  have e1 := hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)
  rw [show (0 : Int) + 1 = 1 by omega] at e1
  have eL := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
  have f1 := hR.Ent_eq_oc hZ hd (-1) T (Nat.le_refl _)
  rw [show (-1 : Int) + 1 = 0 by omega, hip] at f1
  have fL := hR.EntL_eq_oc hZ hd (-1) T (Nat.le_refl _)
  rw [hip] at fL
  have hbal := hR.balance hZ 0 T (Nat.le_refl _)
  rw [if_pos (show (0 : Int) ≤ P π c 0 by show (0 : Int) ≤ c.pos; omega),
    if_pos (show (0 : Int) ≤ P π c T by omega)] at hbal
  have hB := hR.depth_step_left hZ 0 (fun x _ => hblank x) (by omega)
  rw [show (0 : Int) - 1 = -1 by omega] at hB
  obtain ⟨hV1, hlast⟩ := hR.root_last_R hZ h0 hd hx
  have he1 := hR.ent1_right hZ h0 hx
  refine Classical.byContradiction fun hc => ?_
  by_cases hV : Vis π c 0 T ≤ Vis π c (-1) T
  · have := oc_mono π (ip0 c 0) Dir.L hV
    rcases hB with hB | hB <;> omega
  · have := oc_mono π (ip0 c 0) Dir.R (show Vis π c (-1) T ≤ Vis π c 0 T - 1 by omega)
    omega

/-- **停止が右（x_h ≥ 1）のとき**: e₁ ≤ m + 1（O_R が道で、セル 1 の戻りは L へ出る相異なる点）かつ e₋₁ < e₁。 -/
theorem HaltRun.right_halt_bounds (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m)
    (hcl : Closed π m) (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L)
    (hblank : ∀ x, c.tape x = 0) (hx : 1 ≤ P π c T) :
    Ent π c 1 T ≤ m + 1 ∧ EntL π c 0 T < Ent π c 1 T := by
  have hipR : ip0 c (P π c T) = ip0 c 1 := by
    rw [ip0_blank_pos c h0 hblank (by omega), ip0_blank_pos c h0 hblank (by omega)]
  have hpath := hR.halt_orbit hZ hd
  rw [hipR] at hpath
  have hret := hR.EntL_eq_oc hZ hd 1 T (Nat.le_refl _)
  have hle := oc_le_of_path hZ hrev hcl (ip0_valid c hblank hm 1) hpath Dir.L (Vis π c 1 T)
  have he1 := hR.ent1_right hZ h0 hx
  exact ⟨by omega, hR.root_left hZ h0 hd hblank hx⟩

/-- **停止が根か左（x_h ≤ 0）のとき**: O_L が道になり、根の訪問点は相異なる。
    e₁ ≤ m、e₋₁ ≤ m、さらに e₁ + e₋₁ ≤ 2m − 1（道の終点の未定義の点も 2m 個の点の 1 つ）。 -/
theorem HaltRun.left_halt_bounds (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m)
    (hcl : Closed π m) (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L)
    (hblank : ∀ x, c.tape x = 0) (hx : P π c T ≤ 0) :
    Ent π c 1 T ≤ m ∧ EntL π c 0 T ≤ m ∧ Ent π c 1 T + EntL π c 0 T + 1 ≤ 2 * m := by
  have hipL : ip0 c (P π c T) = ip0 c 0 := by
    rw [ip0_blank_nonpos c h0 hblank hx, ip0_blank_nonpos c h0 hblank (Int.le_refl 0)]
  have hpath := hR.halt_orbit hZ hd
  rw [hipL] at hpath
  have a1 := hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)
  rw [show (0 : Int) + 1 = 1 by omega] at a1
  have a2 := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
  have hv0 := ip0_valid c hblank hm 0
  have b1 := oc_le_of_path hZ hrev hcl hv0 hpath Dir.R (Vis π c 0 T)
  have b2 := oc_le_of_path hZ hrev hcl hv0 hpath Dir.L (Vis π c 0 T)
  have hlen := oorb_path_len hZ hcl hv0 hpath
  have hs := oc_RL_le (π := π) (ip0 c 0) hlen (Vis π c 0 T)
  refine ⟨by omega, by omega, by omega⟩

/-- 停止が右で、根が左へも出たなら e₁ ≤ m（改良の上界の要）。O_L が道なら根の R へ出る点で、
    O_L が閉路なら根が使った L へ出る点が O_R の外にあることで、予算が 1 つ減る。 -/
theorem HaltRun.e1_le_of_left (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m)
    (hcl : Closed π m) (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L)
    (hblank : ∀ x, c.tape x = 0) (hx : 1 ≤ P π c T) (heL : 1 ≤ EntL π c 0 T) :
    Ent π c 1 T ≤ m := by
  have hv0 := ip0_valid c hblank hm 0
  have hv1 := ip0_valid c hblank hm 1
  have a1 := hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)
  rw [show (0 : Int) + 1 = 1 by omega] at a1
  by_cases hLp : ∃ N, oorb (clk π) (ip0 c 0) N = none
  · obtain ⟨N, hN⟩ := hLp
    have := oc_le_of_path hZ hrev hcl hv0 hN Dir.R (Vis π c 0 T)
    omega
  · have htot : ∀ n, oorb (clk π) (ip0 c 0) n ≠ none := fun n hn => hLp ⟨n, hn⟩
    have hipR : ip0 c (P π c T) = ip0 c 1 := by
      rw [ip0_blank_pos c h0 hblank (by omega), ip0_blank_pos c h0 hblank (by omega)]
    have hpath := hR.halt_orbit hZ hd
    rw [hipR] at hpath
    have a2 := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
    obtain ⟨j, _, hjL⟩ := cntB_pos (P := fun i => exitB π Dir.L (oorb (clk π) (ip0 c 0) i))
      (Vis π c 0 T) (show 0 < oc π (ip0 c 0) Dir.L (Vis π c 0 T) by omega)
    have hjL' : exitB π Dir.L (oorb (clk π) (ip0 c 0) j) = true := hjL
    obtain ⟨p₁, v₁, ho, hπ₁, _⟩ := exitB_true hjL'
    have hv₁ : QValid m p₁ := oorb_valid hZ hcl _ hv0 j p₁ ho
    have hout : ∀ i, oorb (clk π) (ip0 c 1) i ≠ some p₁ := by
      intro i hi
      exact oorb_total_of_meet (clk π) (ip0 c 1) (ip0 c 0) hi ho htot _ hpath
    have hret := hR.EntL_eq_oc hZ hd 1 T (Nat.le_refl _)
    have := oc_add_one_le_of_path hZ hrev hcl hv1 hpath Dir.L (Vis π c 1 T) hπ₁ hv₁ hout
    have he1 := hR.ent1_right hZ h0 hx
    omega

/-! ## 8. 主定理（方向状態機械） -/

/-- **E ≤ (m+1)²**（紙の §2.1 の案）: 外向きの移動の総数 E = outR + outL の上界。 -/
theorem HaltRun.out_le_sq (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m) (hcl : Closed π m)
    (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L) (hblank : ∀ x, c.tape x = 0) :
    outR π c T + outL π c T ≤ (m + 1) ^ 2 := by
  have hoR := hR.outR_le hZ h0 hblank
  have hoL := hR.outL_le hZ h0 hblank
  have hsq := tri_succ_add_tri m
  have hts := tri_succ m
  by_cases hx : 1 ≤ P π c T
  · obtain ⟨h1, h2⟩ := hR.right_halt_bounds hZ hrev hm hcl h0 hd hblank hx
    have t1 := tri_mono h1
    have t2 := tri_mono (show EntL π c 0 T ≤ m by omega)
    omega
  · obtain ⟨h1, h2, _⟩ := hR.left_halt_bounds hZ hrev hm hcl h0 hd hblank (by omega)
    have t1 := tri_mono h1
    have t2 := tri_mono h2
    omega

/-- **上界（案）・方向状態機械の版**: 可逆・0 シフトなし・記号 m 未満で閉じた規則で、
    空白テープの位置 0・向き L から T 回動いて止まるなら T + 1 ≤ 2(m+1)²。 -/
theorem upper_rule (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m) (hcl : Closed π m)
    (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L) (hblank : ∀ x, c.tape x = 0) :
    T + 1 ≤ 2 * (m + 1) ^ 2 := by
  have hled := hR.ledger hZ h0 T (Nat.le_refl _)
  have hoR := hR.outR_le hZ h0 hblank
  have hoL := hR.outL_le hZ h0 hblank
  have hsq := tri_succ_add_tri m
  have hts := tri_succ m
  by_cases hx : 1 ≤ P π c T
  · obtain ⟨h1, h2⟩ := hR.right_halt_bounds hZ hrev hm hcl h0 hd hblank hx
    have t1 := tri_mono h1
    have t2 := tri_mono (show EntL π c 0 T ≤ m by omega)
    omega
  · obtain ⟨h1, h2, _⟩ := hR.left_halt_bounds hZ hrev hm hcl h0 hd hblank (by omega)
    have t1 := tri_mono h1
    have t2 := tri_mono h2
    omega

/-- **上界（改良）・方向状態機械の版**: m ≥ 4 なら T + 1 ≤ 2m² + 1。 -/
theorem upper_rule_improved (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 4 ≤ m)
    (hcl : Closed π m) (hR : HaltRun π c T) (h0 : c.pos = 0) (hd : c.dir = Dir.L)
    (hblank : ∀ x, c.tape x = 0) : T + 1 ≤ 2 * m ^ 2 + 1 := by
  have hm1 : 1 ≤ m := by omega
  have hled := hR.ledger hZ h0 T (Nat.le_refl _)
  have hoR := hR.outR_le hZ h0 hblank
  have hoL := hR.outL_le hZ h0 hblank
  have hsq := tri_add_tri_pred m hm1
  by_cases hx : 1 ≤ P π c T
  · obtain ⟨h1, h2⟩ := hR.right_halt_bounds hZ hrev hm1 hcl h0 hd hblank hx
    by_cases heL : EntL π c 0 T = 0
    · -- 根が左へ出ない: E ≤ tri (m+1)、T + 1 ≤ (m+1)(m+2) ≤ 2m² + 1（m ≥ 4）
      rw [heL] at hoL
      have t1 := tri_mono h1
      have h2t := two_tri (m + 1)
      have hmm : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have ht0 : tri 0 = 0 := rfl
      rw [Nat.pow_two]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h2t
      omega
    · have he1m := hR.e1_le_of_left hZ hrev hm1 hcl h0 hd hblank hx (by omega)
      have t1 := tri_mono he1m
      have t2 := tri_mono (show EntL π c 0 T ≤ m - 1 by omega)
      omega
  · obtain ⟨h1, h2, h3⟩ := hR.left_halt_bounds hZ hrev hm1 hcl h0 hd hblank (by omega)
    have := tri_convex h1 h2 h3
    omega

end Main

/-! ## 9. 五つ組の表へ -/

theorem Rev_mir {π : Rule} (hrev : Rev π) : Rev (mirπ π) := by
  intro d₁ s₁ d₂ s₂ v e h₁ h₂
  simp only [mirπ] at h₁ h₂
  cases hr₁ : π (flipD d₁) s₁ with
  | none => rw [hr₁] at h₁; exact absurd h₁ (by simp)
  | some r₁ =>
    cases hr₂ : π (flipD d₂) s₂ with
    | none => rw [hr₂] at h₂; exact absurd h₂ (by simp)
    | some r₂ =>
      rw [hr₁] at h₁
      rw [hr₂] at h₂
      obtain ⟨a₁, b₁⟩ := r₁
      obtain ⟨a₂, b₂⟩ := r₂
      have k₁ : (a₁, flipD b₁) = (v, e) := Option.some.inj h₁
      have k₂ : (a₂, flipD b₂) = (v, e) := Option.some.inj h₂
      have ha : a₁ = a₂ := by
        have x₁ : a₁ = v := congrArg Prod.fst k₁
        have x₂ : a₂ = v := congrArg Prod.fst k₂
        rw [x₁, x₂]
      have hb : b₁ = b₂ := by
        have x₁ : flipD b₁ = e := congrArg Prod.snd k₁
        have x₂ : flipD b₂ = e := congrArg Prod.snd k₂
        rw [← flipD_flipD b₁, ← flipD_flipD b₂, x₁, x₂]
      subst ha; subst hb
      obtain ⟨hd, hs⟩ := hrev _ _ _ _ _ _ hr₁ hr₂
      exact ⟨by rw [← flipD_flipD d₁, ← flipD_flipD d₂, hd], hs⟩

/-- 開始の向きが L でも R でも（R なら鏡像で L に移す）。 -/
theorem upper_rule_dir {π : Rule} (hZ : NoZ π) (hrev : Rev π) {m : Nat} (hm : 1 ≤ m)
    (hcl : Closed π m) {d : Dir} (hdZ : d ≠ Dir.Z) {T : Nat}
    (hR : HaltRun π ⟨blankT, 0, d⟩ T) :
    T + 1 ≤ 2 * (m + 1) ^ 2 ∧ (4 ≤ m → T + 1 ≤ 2 * m ^ 2 + 1) := by
  cases d with
  | L =>
    exact ⟨upper_rule hZ hrev hm hcl hR rfl rfl (fun _ => rfl),
      fun h4 => upper_rule_improved hZ hrev h4 hcl hR rfl rfl (fun _ => rfl)⟩
  | Z => exact absurd rfl hdZ
  | R =>
    have hR' := hR.mir
    have h0 : (mirC ⟨blankT, 0, Dir.R⟩).pos = 0 := by show -(0 : Int) = 0; rfl
    exact ⟨upper_rule (NoZ_mir hZ) (Rev_mir hrev) hm (Closed_mir hcl) hR' h0 rfl (fun _ => rfl),
      fun h4 => upper_rule_improved (NoZ_mir hZ) (Rev_mir hrev) h4 (Closed_mir hcl) hR' h0 rfl
        (fun _ => rfl)⟩

/-- すべての規則が右へ動くなら、位置は毎歩 1 つ右へ。 -/
theorem QHaltRun.pos_allR {tbl : List Quint} {c : QConf} {T : Nat} (hR : QHaltRun tbl c T)
    (hall : ∀ r ∈ tbl, r.d = Dir.R) : ∀ t, t ≤ T → QP tbl c t = c.pos + t := by
  intro t
  induction t with
  | zero => intro _; show c.pos = c.pos + ((0 : Nat) : Int); omega
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    obtain ⟨r, hr, _, e⟩ := qstep_some (hR.step t (by omega))
    show (qtr tbl c (t + 1)).pos = _
    rw [e]
    show move r.d (qtr tbl c t).pos = _
    rw [hall r hr, move_R]
    have h1 : (qtr tbl c t).pos = QP tbl c t := rfl
    rw [h1, IH]
    push_cast
    omega

theorem QHaltRun.toMirT {tbl : List Quint} {c : QConf} {T : Nat} (hR : QHaltRun tbl c T) :
    QHaltRun (mirT tbl) (mirQ c) T := by
  refine ⟨?_, ?_⟩
  · rw [qrun_mir]
    intro h
    apply hR.alive
    cases e : qrun tbl T c with
    | none => rfl
    | some y => rw [e] at h; exact absurd h (by simp)
  · rw [qrun_mir, hR.dead]; rfl

/-- **表から方向状態機械へ**: 可逆・状態 0, 1・0 シフトなしの表の、空白・位置 0・状態 0 からの
    停止する実行は、(a) 単調（左右の一方へしか動かない）なら 2 回以下の移動で止まり、
    (b) 場合 (iii) なら、可逆・0 シフトなし・閉じた方向状態機械の、空白・位置 0・向き L か R からの
    同じ長さの停止する実行に移る。 -/
theorem table_reduce (tbl : List Quint) (hrev : reversible tbl = true)
    (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) (hnz : ∀ r ∈ tbl, r.d ≠ Dir.Z) {m : Nat}
    (hcl : QClosed tbl m) {T : Nat} (hR : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) :
    T ≤ 2 ∨ ∃ (π : Rule) (d : Dir), NoZ π ∧ Rev π ∧ Closed π m ∧ d ≠ Dir.Z ∧
      HaltRun π ⟨blankT, 0, d⟩ T := by
  by_cases hL : ∃ a ∈ tbl, a.d = Dir.L
  · by_cases hRr : ∃ b ∈ tbl, b.d = Dir.R
    · right
      obtain ⟨a, ha, had⟩ := hL
      obtain ⟨b, hb, hbd⟩ := hRr
      have hab : a.q ≠ b.q := by
        intro e
        have := same_next_state_same_dir hrev ha hb e
        rw [had, hbd] at this; exact Dir.noConfusion this
      have hmem : ∀ q, (q = 0 ∨ q = 1) → (q = a.q ∨ q = b.q) := by
        intro q hq
        have h1 := hst a ha
        have h2 := hst b hb
        omega
      have h3 : Case3 tbl a.q b.q :=
        ⟨hrev, hab, fun r hr => hmem r.q (hst r hr), ⟨a, ha, rfl, had⟩, ⟨b, hb, rfl, hbd⟩⟩
      have hst0 : (⟨0, 0, fun _ => 0⟩ : QConf).st = a.q ∨ (⟨0, 0, fun _ => 0⟩ : QConf).st = b.q :=
        hmem 0 (Or.inl rfl)
      refine ⟨ruleNZ tbl a.q b.q, dirOf a.q 0, ruleNZ_NoZ tbl a.q b.q, ruleNZ_Rev h3,
        ruleNZ_Closed hcl a.q b.q, by unfold dirOf; split <;> simp, ?_⟩
      refine ⟨?_, ?_⟩
      · show run2 (ruleNZ tbl a.q b.q) T (toC2 a.q ⟨0, 0, fun _ => 0⟩) ≠ none
        rw [run2_ruleNZ h3 T _ hst0]
        intro h
        apply hR.alive
        cases e' : qrun tbl T ⟨0, 0, fun _ => 0⟩ with
        | none => rfl
        | some y => rw [e'] at h; exact absurd h (by simp)
      · show run2 (ruleNZ tbl a.q b.q) (T + 1) (toC2 a.q ⟨0, 0, fun _ => 0⟩) = none
        rw [run2_ruleNZ h3 (T + 1) _ hst0, hR.dead]; rfl
    · left
      have hallL : ∀ r ∈ tbl, r.d = Dir.L := by
        intro r hr
        have h1 := hnz r hr
        cases hd : r.d with
        | L => rfl
        | Z => exact absurd hd h1
        | R => exact absurd ⟨r, hr, hd⟩ hRr
      have hR' := hR.toMirT
      have hallR : ∀ r ∈ mirT tbl, r.d = Dir.R := by
        intro r hr
        obtain ⟨r₀, hr₀, e⟩ := mem_mirT hr
        rw [e]
        show flipD r₀.d = Dir.R
        rw [hallL r₀ hr₀]; rfl
      have hmono : RightMono (mirT tbl) := fun r hr e => by
        rw [hallR r hr] at e; exact Dir.noConfusion e
      have hstM : ∀ r ∈ mirT tbl, r.q = 0 ∨ r.q = 1 := by
        intro r hr
        obtain ⟨r₀, hr₀, e⟩ := mem_mirT hr
        rw [e]; exact hst r₀ hr₀
      have hb := hR'.mono_pos_bound hmono hstM (Or.inl rfl) 0
        (by show -(0 : Int) ≤ 0; omega) (fun x _ => rfl)
      have hp := hR'.pos_allR hallR T (Nat.le_refl _)
      have := hb T (Nat.le_refl _)
      have h00 : (mirQ ⟨0, 0, fun _ => 0⟩).pos = 0 := by show -(0 : Int) = 0; rfl
      rw [h00] at hp
      omega
  · left
    have hallR : ∀ r ∈ tbl, r.d = Dir.R := by
      intro r hr
      have h1 := hnz r hr
      cases hd : r.d with
      | L => exact absurd ⟨r, hr, hd⟩ hL
      | Z => exact absurd hd h1
      | R => rfl
    have hmono : RightMono tbl := fun r hr e => by rw [hallR r hr] at e; exact Dir.noConfusion e
    have hb := hR.mono_pos_bound hmono hst (Or.inl rfl) 0 (Int.le_refl 0) (fun x _ => rfl)
    have hp := hR.pos_allR hallR T (Nat.le_refl _)
    have := hb T (Nat.le_refl _)
    have h00 : (⟨0, 0, fun _ => 0⟩ : QConf).pos = 0 := rfl
    rw [h00] at hp
    omega

/-- **主定理 1（上界・案）**: Morita の五つ組の表で、可逆（Def. 5.4）、状態は 0（= A）と 1（= B）だけ、
    0 シフトなし、記号は m 未満で閉じている（m ≥ 1）とする。空白テープの位置 0・状態 0 から
    T 回動いて止まるなら、停止の 1 歩を含む歩数 T + 1 は 2(m+1)² 以下。 -/
theorem bbrev2_upper (tbl : List Quint) (m : Nat) (hm : 1 ≤ m) (hrev : reversible tbl = true)
    (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1) (hnz : ∀ r ∈ tbl, r.d ≠ Dir.Z) (hcl : QClosed tbl m)
    (T : Nat) (hR : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) : T + 1 ≤ 2 * (m + 1) ^ 2 := by
  rcases table_reduce tbl hrev hst hnz hcl hR with h | ⟨π, d, hZ, hrv, hc, hdZ, hR'⟩
  · have h4 : 4 ≤ (m + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (show 2 ≤ m + 1 by omega) (show 2 ≤ m + 1 by omega)
    omega
  · exact (upper_rule_dir hZ hrv hm hc hdZ hR').1

/-- **主定理 2（上界・改良）**: 同じ仮定で m ≥ 4 なら、歩数 T + 1 は 2m² + 1 以下。 -/
theorem bbrev2_upper_improved (tbl : List Quint) (m : Nat) (hm : 4 ≤ m)
    (hrev : reversible tbl = true) (hst : ∀ r ∈ tbl, r.q = 0 ∨ r.q = 1)
    (hnz : ∀ r ∈ tbl, r.d ≠ Dir.Z) (hcl : QClosed tbl m)
    (T : Nat) (hR : QHaltRun tbl ⟨0, 0, fun _ => 0⟩ T) : T + 1 ≤ 2 * m ^ 2 + 1 := by
  rcases table_reduce tbl hrev hst hnz hcl hR with h | ⟨π, d, hZ, hrv, hc, hdZ, hR'⟩
  · have h16 : 16 ≤ m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hm hm
    omega
  · exact (upper_rule_dir hZ hrv (by omega) hc hdZ hR').2 hm

/-! ## 10. 仮定が空虚でないことの確認（王者の表）

  m = 2 と m = 4 の王者（`tools/bbrev` の厳密値 BB_rev(2,2) = 6・BB_rev(2,4) = 20 に届く表。
  状態 0 = A は L で入られる状態、状態 1 = B は R で入られる状態）。どちらもセル 1 で止まる。
  可逆性・状態・0 シフトなし・閉じていること・停止する実行（`QHaltRun`）をすべて `decide` で確かめ、
  主定理に当てる。 -/

def champ2 : List Quint := [⟨0, 0, 0, Dir.R, 1⟩, ⟨1, 0, 1, Dir.L, 0⟩, ⟨1, 1, 1, Dir.R, 1⟩]

theorem champ2_rev : reversible champ2 = true := by decide
theorem champ2_states : ∀ r ∈ champ2, r.q = 0 ∨ r.q = 1 := by decide
theorem champ2_nz : ∀ r ∈ champ2, r.d ≠ Dir.Z := by decide
theorem champ2_closed : QClosed champ2 2 := by unfold QClosed; decide
theorem champ2_halt : QHaltRun champ2 ⟨0, 0, fun _ => 0⟩ 5 := ⟨by decide, by decide⟩

/-- m = 2 の王者は 5 回動いて止まる（歩数 6）。上界 2(m+1)² = 18。 -/
theorem champ2_bound : 5 + 1 ≤ 2 * (2 + 1) ^ 2 :=
  bbrev2_upper champ2 2 (by decide) champ2_rev champ2_states champ2_nz champ2_closed 5 champ2_halt

def champ4 : List Quint :=
  [⟨0, 0, 0, Dir.R, 1⟩, ⟨0, 2, 1, Dir.L, 0⟩, ⟨0, 3, 2, Dir.L, 0⟩, ⟨1, 0, 3, Dir.L, 0⟩,
   ⟨1, 1, 1, Dir.R, 1⟩, ⟨1, 2, 2, Dir.R, 1⟩, ⟨1, 3, 3, Dir.R, 1⟩]

theorem champ4_rev : reversible champ4 = true := by decide
theorem champ4_states : ∀ r ∈ champ4, r.q = 0 ∨ r.q = 1 := by decide
theorem champ4_nz : ∀ r ∈ champ4, r.d ≠ Dir.Z := by decide
theorem champ4_closed : QClosed champ4 4 := by unfold QClosed; decide
theorem champ4_halt : QHaltRun champ4 ⟨0, 0, fun _ => 0⟩ 19 := ⟨by decide, by decide⟩

/-- m = 4 の王者は 19 回動いて止まる（歩数 20）。案の上界 2(m+1)² = 50、改良の上界 2m² + 1 = 33。 -/
theorem champ4_bound : 19 + 1 ≤ 2 * (4 + 1) ^ 2 ∧ 19 + 1 ≤ 2 * 4 ^ 2 + 1 :=
  ⟨bbrev2_upper champ4 4 (by decide) champ4_rev champ4_states champ4_nz champ4_closed 19 champ4_halt,
   bbrev2_upper_improved champ4 4 (by decide) champ4_rev champ4_states champ4_nz champ4_closed 19
     champ4_halt⟩

end URTM.TwoState
