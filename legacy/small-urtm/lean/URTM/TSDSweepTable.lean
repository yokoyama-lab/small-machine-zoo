/-
  2 状態 RTM の往復掃引（SWEEP）の深さ: **Morita の五つ組の表の実行についての系**。**手書き**。
  研究台帳 P-urtm-10 の残り（2026-10-16）。

  `TSDSweep` の `AliveRun.sweep_depth` は方向状態機械（`Rule`・`Conf2`）の上の定理だった。
  ここではそれを `TSDMorita` の表の実行（`QConf`・`qstep`・`qrun`）の言葉に移す。

  表の配置の言葉で定義するもの:
    * `QAlive tbl c T`   : 表の実行が時刻 T まで生きている（停止は仮定しない）
    * `QEnt tbl c k t`   : 時刻 t までに、ヘッドが k-1 → k と動いた回数（[k,∞) への入場回数）
    * `QReach tbl c T x` : 時刻 T までのある時刻に、ヘッドが x 以右に居る（深さ）

  主定理:
    * `qsweep_depth` : 場合 (iii)（`Case3`: 可逆・2 状態・左へ動いて qL に入る規則と
      右へ動いて qR に入る規則が両方ある。`qrun_iff_run2` と同じ仮定）で、
      k 以右が空白・ヘッドが k の左から始まり時刻 T に k の左へ戻っているなら、
      時刻 T までに k + d へ達していれば `2 ^ (d / (4·nsym)) ≤ QEnt tbl c k T`
    * `qsweep_step`  : 同じ仮定で `QEnt (k+1) T + QEnt k T / (2·nsym) ≤ QEnt k T`
    * `qsweep_unreach_noL`・`qsweep_unreach_noR` : 場合 (iii) 以外（左へ動く規則が無い／
      右へ動く規則が無い）では、仮定（k の左から出て k + d に達し、T に k の左へ戻る）が
      **同時には成り立たない**（ヘッドが単調にしか動かないので）
    * `ruleOf_not_Rev` : 橋の注意（下）を Lean で: `ruleOf` は `Rev` を満たさない
    * `qsweep_depth_rev2` : 以上をまとめて、**可逆（Def. 5.4）で状態が 2 つの任意の表**について
      同じ上界（場合分けは `decide2_correct` と同じ）

  橋の注意: `ruleOf` は方向 Z を qL と同じに読むので、`Rule` として `Rev` を満たさない
  （Z と L が同じ規則を引く）。そこで Z では未定義にした `ruleNZ` を使う。表の配置を `toC2` で
  写した配置の方向は L か R なので、`ruleNZ` と `ruleOf` の実行は一致する。
-/
import URTM.TSDSweep
import URTM.TSDFinal

namespace URTM.TwoState

/-! ## 1. 表の配置の言葉での定義 -/

/-- 表の実行が時刻 T まで生きている（停止は仮定しない）。 -/
def QAlive (tbl : List Quint) (c : QConf) (T : Nat) : Prop := qrun tbl T c ≠ none

/-- 表の実行での入場の 1 歩: ヘッドが k-1 → k。 -/
def QEntStep (tbl : List Quint) (c : QConf) (k : Int) (t : Nat) : Prop :=
  QP tbl c t = k - 1 ∧ QP tbl c (t + 1) = k

instance (tbl : List Quint) (c : QConf) (k : Int) (t : Nat) : Decidable (QEntStep tbl c k t) := by
  unfold QEntStep; infer_instance

/-- 表の実行で、時刻 t までの [k,∞) への入場回数。 -/
def QEnt (tbl : List Quint) (c : QConf) (k : Int) : Nat → Nat
  | 0 => 0
  | t + 1 => QEnt tbl c k t + if QEntStep tbl c k t then 1 else 0

/-- 深さ: 時刻 T までのある時刻に、ヘッドが x 以右に居る。 -/
def QReach (tbl : List Quint) (c : QConf) (T : Nat) (x : Int) : Prop :=
  ∃ t, t ≤ T ∧ x ≤ QP tbl c t

/-! ## 2. Z を未定義にした方向状態機械 -/

/-- `ruleOf` の方向 Z を未定義にしたもの（`ruleOf` は Z を qL と同じに読むので `Rev` を満たさない）。 -/
def ruleNZ (tbl : List Quint) (qL qR : Nat) : Rule := fun d s =>
  match d with
  | Dir.L => ruleOf tbl qL qR Dir.L s
  | Dir.Z => none
  | Dir.R => ruleOf tbl qL qR Dir.R s

theorem ruleNZ_of_ne {tbl : List Quint} {qL qR : Nat} {d : Dir} (hd : d ≠ Dir.Z) :
    ruleNZ tbl qL qR d = ruleOf tbl qL qR d := by
  funext s
  cases d with
  | L => rfl
  | Z => exact absurd rfl hd
  | R => rfl

theorem ruleNZ_some {tbl : List Quint} {qL qR : Nat} {d : Dir} {s v : Nat} {e : Dir}
    (h : ruleNZ tbl qL qR d s = some (v, e)) :
    d ≠ Dir.Z ∧ ruleOf tbl qL qR d s = some (v, e) := by
  cases d with
  | L => exact ⟨by simp, h⟩
  | Z => exact absurd h (by simp [ruleNZ])
  | R => exact ⟨by simp, h⟩

theorem ruleOf_some {tbl : List Quint} {qL qR : Nat} {d : Dir} {s v : Nat} {e : Dir}
    (h : ruleOf tbl qL qR d s = some (v, e)) :
    ∃ r, r ∈ tbl ∧ r.p = stOf qL qR d ∧ r.s = s ∧ r.t = v ∧ dirOf qL r.q = e := by
  unfold ruleOf at h
  cases hf : find? tbl (stOf qL qR d) s with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some r =>
    rw [hf] at h
    obtain ⟨hr, hp, hs⟩ := find?_spec hf
    have hh : (r.t, dirOf qL r.q) = (v, e) := Option.some.inj h
    exact ⟨r, hr, hp, hs, congrArg Prod.fst hh, congrArg Prod.snd hh⟩

theorem dirOf_inj {qL qR q₁ q₂ : Nat} (h₁ : q₁ = qL ∨ q₁ = qR)
    (h₂ : q₂ = qL ∨ q₂ = qR) (h : dirOf qL q₁ = dirOf qL q₂) : q₁ = q₂ := by
  unfold dirOf at h
  by_cases a : q₁ = qL <;> by_cases b : q₂ = qL <;> simp [a, b] at h <;> omega

theorem ruleNZ_NoZ (tbl : List Quint) (qL qR : Nat) : NoZ (ruleNZ tbl qL qR) := by
  intro d s v d' h
  exact ruleOf_NoZ tbl qL qR d s v d' (ruleNZ_some h).2

theorem ruleNZ_Closed {tbl : List Quint} {nsym : Nat} (hcl : QClosed tbl nsym) (qL qR : Nat) :
    Closed (ruleNZ tbl qL qR) nsym := by
  intro d s v d' hs h
  exact ruleOf_Closed hcl qL qR d s v d' hs (ruleNZ_some h).2

/-- `ruleOf` そのものは（qL で読める規則が 1 本でもあれば）`Rev` を満たさない:
    方向 Z と L が同じ規則を引くため。`ruleNZ` を使う理由。 -/
theorem ruleOf_not_Rev {tbl : List Quint} {qL qR s : Nat} {x : Nat × Dir}
    (hx : ruleOf tbl qL qR Dir.L s = some x) : ¬ Rev (ruleOf tbl qL qR) := by
  intro hrev
  obtain ⟨v, e⟩ := x
  have hz : ruleOf tbl qL qR Dir.Z s = some (v, e) := hx
  exact absurd (hrev Dir.L s Dir.Z s v e hx hz).1 (by decide)

/-- **可逆性の写し**: 場合 (iii) の表から作った `ruleNZ` は `Rev` を満たす。 -/
theorem ruleNZ_Rev {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) :
    Rev (ruleNZ tbl qL qR) := by
  intro d₁ s₁ d₂ s₂ v e h₁ h₂
  obtain ⟨hz₁, h₁'⟩ := ruleNZ_some h₁
  obtain ⟨hz₂, h₂'⟩ := ruleNZ_some h₂
  obtain ⟨r₁, hr₁, hp₁, hs₁, ht₁, hq₁⟩ := ruleOf_some h₁'
  obtain ⟨r₂, hr₂, hp₂, hs₂, ht₂, hq₂⟩ := ruleOf_some h₂'
  have hq : r₁.q = r₂.q :=
    dirOf_inj (h.states r₁ hr₁) (h.states r₂ hr₂) (by rw [hq₁, hq₂])
  have he : r₁ = r₂ := rule_unique_of_write_next h.rev hr₁ hr₂ hq (by rw [ht₁, ht₂])
  subst he
  refine ⟨?_, by rw [← hs₁, ← hs₂]⟩
  have hst : stOf qL qR d₁ = stOf qL qR d₂ := by rw [← hp₁, ← hp₂]
  have hne := h.ne
  cases d₁ <;> cases d₂ <;> simp_all [stOf]

/-! ## 3. 表の実行と `ruleNZ` の実行の一致 -/

theorem toC2_dir_ne (qL : Nat) (c : QConf) : (toC2 qL c).dir ≠ Dir.Z := by
  show dirOf qL c.st ≠ Dir.Z
  unfold dirOf; split <;> simp

theorem step2_ruleNZ {tbl : List Quint} {qL qR : Nat} (x : Conf2) (hx : x.dir ≠ Dir.Z) :
    step2 (ruleNZ tbl qL qR) x = step2 (ruleOf tbl qL qR) x := by
  unfold step2
  rw [ruleNZ_of_ne hx]

/-- 場合 (iii) では、`ruleNZ` の実行は表の実行を `toC2` で写したものに 1 歩ずつ等しい。 -/
theorem run2_ruleNZ {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) :
    ∀ (n : Nat) (c : QConf), (c.st = qL ∨ c.st = qR) →
      run2 (ruleNZ tbl qL qR) n (toC2 qL c) = (qrun tbl n c).map (toC2 qL) := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hst
    have hz := step2_ruleNZ (tbl := tbl) (qL := qL) (qR := qR) (toC2 qL c) (toC2_dir_ne qL c)
    rcases qstep_iff h c hst with ⟨h1, h2⟩ | ⟨c', h1, hst', h2⟩
    · rw [qrun_succ_none tbl n h1, run2_succ_none _ n (by rw [hz]; exact h2)]; rfl
    · rw [qrun_succ_some tbl n h1, run2_succ_some _ n (by rw [hz]; exact h2)]
      exact ih c' hst'

theorem tr_ruleNZ {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) (c : QConf)
    (hst : c.st = qL ∨ c.st = qR) (t : Nat) :
    tr (ruleNZ tbl qL qR) (toC2 qL c) t = toC2 qL (qtr tbl c t) := by
  unfold tr qtr
  rw [run2_ruleNZ h t c hst]
  cases qrun tbl t c <;> rfl

theorem P_ruleNZ {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) (c : QConf)
    (hst : c.st = qL ∨ c.st = qR) (t : Nat) :
    P (ruleNZ tbl qL qR) (toC2 qL c) t = QP tbl c t := by
  show (tr (ruleNZ tbl qL qR) (toC2 qL c) t).pos = (qtr tbl c t).pos
  rw [tr_ruleNZ h c hst t]; rfl

theorem QEnt_succ_of (tbl : List Quint) (c : QConf) (k : Int) (t : Nat) (h : QEntStep tbl c k t) :
    QEnt tbl c k (t + 1) = QEnt tbl c k t + 1 := by simp [QEnt, h]

theorem QEnt_succ_not (tbl : List Quint) (c : QConf) (k : Int) (t : Nat)
    (h : ¬ QEntStep tbl c k t) : QEnt tbl c k (t + 1) = QEnt tbl c k t := by simp [QEnt, h]

theorem Ent_ruleNZ {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) (c : QConf)
    (hst : c.st = qL ∨ c.st = qR) (k : Int) :
    ∀ t, Ent (ruleNZ tbl qL qR) (toC2 qL c) k t = QEnt tbl c k t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hiff : EntStep (ruleNZ tbl qL qR) (toC2 qL c) k t ↔ QEntStep tbl c k t := by
      unfold EntStep QEntStep
      rw [P_ruleNZ h c hst t, P_ruleNZ h c hst (t + 1)]
    by_cases he : QEntStep tbl c k t
    · rw [Ent_succ_of _ _ k t (hiff.mpr he), QEnt_succ_of tbl c k t he, ih]
    · rw [Ent_succ_not _ _ k t (fun h' => he (hiff.mp h')), QEnt_succ_not tbl c k t he, ih]

theorem AliveRun_ruleNZ {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) {c : QConf}
    (hst : c.st = qL ∨ c.st = qR) {T : Nat} (hA : QAlive tbl c T) :
    AliveRun (ruleNZ tbl qL qR) (toC2 qL c) T := by
  refine ⟨?_⟩
  rw [run2_ruleNZ h T c hst]
  intro hn
  apply hA
  cases e : qrun tbl T c with
  | none => rfl
  | some y => rw [e] at hn; exact absurd hn (by simp)

/-! ## 4. 主定理（場合 (iii)） -/

/-- **境界を 1 つ奥へ進むごとの減り方**（Morita の表の実行）: 場合 (iii) の表で、
    k 以右が空白・ヘッドが k の左から始まり、時刻 T に k の左へ戻っているなら
    `QEnt (k+1) T + QEnt k T / (2·nsym) ≤ QEnt k T`。 -/
theorem qsweep_step {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR)
    {nsym : Nat} (hcl : QClosed tbl nsym) (hpos : 0 < nsym)
    {c : QConf} (hst : c.st = qL ∨ c.st = qR) {T : Nat} (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k) :
    QEnt tbl c (k + 1) T + QEnt tbl c k T / (2 * nsym) ≤ QEnt tbl c k T := by
  have := (AliveRun_ruleNZ h hst hA).sweep_step (ruleNZ_NoZ tbl qL qR) (ruleNZ_Rev h)
    (ruleNZ_Closed hcl qL qR) hpos k hblank h0 (by rw [P_ruleNZ h c hst T]; exact hT)
  rwa [Ent_ruleNZ h c hst, Ent_ruleNZ h c hst] at this

/-- **深さの上界**（Morita の表の実行・場合 (iii)）: 可逆・2 状態で左右両方の移動がある表で、
    k 以右が空白・ヘッドが k の左から始まり、時刻 T に k の左へ戻っているなら、
    時刻 T までに k + d へ達していれば `2 ^ (d / (4·nsym)) ≤ QEnt tbl c k T`。
    すなわち深さ d は [k,∞) への入場回数 m について d < 4·nsym·(log₂ m + 1)。 -/
theorem qsweep_depth {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR)
    {nsym : Nat} (hcl : QClosed tbl nsym) (hpos : 0 < nsym)
    {c : QConf} (hst : c.st = qL ∨ c.st = qR) {T : Nat} (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) :
    2 ^ (d / (4 * nsym)) ≤ QEnt tbl c k T := by
  obtain ⟨t, ht, htd⟩ := hd
  have := (AliveRun_ruleNZ h hst hA).sweep_depth (ruleNZ_NoZ tbl qL qR) (ruleNZ_Rev h)
    (ruleNZ_Closed hcl qL qR) hpos k hblank h0 (by rw [P_ruleNZ h c hst T]; exact hT)
    d t ht (by rw [P_ruleNZ h c hst t]; exact htd)
  rwa [Ent_ruleNZ h c hst] at this

/-! ## 5. 場合 (iii) 以外: ヘッドは単調にしか動かず、仮定が同時に成り立たない -/

theorem qrun_pos_le {tbl : List Quint} (hm : ∀ r ∈ tbl, r.d ≠ Dir.L) :
    ∀ (n : Nat) (c c' : QConf), qrun tbl n c = some c' → c.pos ≤ c'.pos := by
  intro n
  induction n with
  | zero => intro c c' h; have : c = c' := Option.some.inj h; rw [this]; exact Int.le_refl _
  | succ n ih =>
    intro c c' h
    cases hs : qstep tbl c with
    | none => rw [qrun_succ_none tbl n hs] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [qrun_succ_some tbl n hs] at h
      obtain ⟨r, hr, _, rfl⟩ := qstep_some hs
      have h1 : move r.d c.pos ≤ c'.pos := ih _ c' h
      have := hm r hr
      cases hd : r.d with
      | L => exact absurd hd this
      | Z => rw [hd, move_Z] at h1; exact h1
      | R => rw [hd, move_R] at h1; omega

theorem qrun_pos_ge {tbl : List Quint} (hm : ∀ r ∈ tbl, r.d ≠ Dir.R) :
    ∀ (n : Nat) (c c' : QConf), qrun tbl n c = some c' → c'.pos ≤ c.pos := by
  intro n
  induction n with
  | zero => intro c c' h; have : c = c' := Option.some.inj h; rw [this]; exact Int.le_refl _
  | succ n ih =>
    intro c c' h
    cases hs : qstep tbl c with
    | none => rw [qrun_succ_none tbl n hs] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [qrun_succ_some tbl n hs] at h
      obtain ⟨r, hr, _, rfl⟩ := qstep_some hs
      have h1 : c'.pos ≤ move r.d c.pos := ih _ c' h
      have := hm r hr
      cases hd : r.d with
      | R => exact absurd hd this
      | Z => rw [hd, move_Z] at h1; exact h1
      | L => rw [hd, move_L] at h1; omega

/-- 生きている時刻 T までなら、途中の配置から T の配置へ実行が続く。 -/
theorem QAlive.split {tbl : List Quint} {c : QConf} {T : Nat} (hA : QAlive tbl c T)
    (t : Nat) (ht : t ≤ T) :
    qrun tbl t c = some (qtr tbl c t) ∧
      qrun tbl (T - t) (qtr tbl c t) = some (qtr tbl c T) := by
  have hT : qrun tbl T c = some (qtr tbl c T) := by
    cases e : qrun tbl T c with
    | none => exact absurd e hA
    | some y => simp [qtr, e]
  have e2 := qrun_add tbl t (T - t) c
  rw [show t + (T - t) = T by omega, hT] at e2
  cases e : qrun tbl t c with
  | none => rw [e] at e2; exact absurd e2 (by simp)
  | some y =>
    rw [e] at e2
    have hy : qtr tbl c t = y := by simp [qtr, e]
    rw [hy]
    exact ⟨rfl, e2.symm⟩

/-- **左へ動く規則が無い表**（右か 0 シフトだけ）: ヘッドは右へしか動かないので、
    k + d に達したあとで時刻 T に k の左へ戻ることはない（仮定が矛盾する）。 -/
theorem qsweep_unreach_noL {tbl : List Quint} (hm : ∀ r ∈ tbl, r.d ≠ Dir.L)
    {c : QConf} {T : Nat} (hA : QAlive tbl c T) (k : Int) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) : False := by
  obtain ⟨t, ht, htd⟩ := hd
  have h2 := qrun_pos_le hm (T - t) _ _ (hA.split t ht).2
  have : QP tbl c t ≤ QP tbl c T := h2
  omega

/-- **右へ動く規則が無い表**（左か 0 シフトだけ）: ヘッドは左へしか動かないので、
    k の左から出て k + d に達することはない（仮定が矛盾する）。 -/
theorem qsweep_unreach_noR {tbl : List Quint} (hm : ∀ r ∈ tbl, r.d ≠ Dir.R)
    {c : QConf} {T : Nat} (hA : QAlive tbl c T) (k : Int) (h0 : c.pos < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) : False := by
  obtain ⟨t, ht, htd⟩ := hd
  have h2 := qrun_pos_ge hm t _ _ (hA.split t ht).1
  have : QP tbl c t ≤ c.pos := h2
  omega

/-! ## 6. 可逆で 2 状態の任意の表 -/

/-- **深さの上界（Morita の表の実行・可逆で 2 状態の任意の表）**: 可逆（Def. 5.4）で
    状態が q₀, q₁ の 2 つだけの五つ組 TM で、k 以右が空白・ヘッドが k の左から始まり、
    時刻 T に k の左へ戻っているなら、時刻 T までに k + d へ達していれば
    `2 ^ (d / (4·nsym)) ≤ QEnt tbl c k T`。場合 (iii) 以外では仮定が矛盾する。 -/
theorem qsweep_depth_rev2 (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (hpos : 0 < nsym) {c : QConf} (hst : c.st = q₀ ∨ c.st = q₁) {T : Nat}
    (hA : QAlive tbl c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : QP tbl c T < k)
    (d : Nat) (hd : QReach tbl c T (k + d)) :
    2 ^ (d / (4 * nsym)) ≤ QEnt tbl c k T := by
  by_cases hL : ∃ a ∈ tbl, a.d = Dir.L
  · by_cases hR : ∃ b ∈ tbl, b.d = Dir.R
    · obtain ⟨a, ha, had⟩ := hL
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
      have h3 : Case3 tbl a.q b.q :=
        ⟨hrev, hab, fun r hr => hmem r.q (hstates r hr), ⟨a, ha, rfl, had⟩, ⟨b, hb, rfl, hbd⟩⟩
      exact qsweep_depth h3 hcl hpos (hmem c.st hst) hA k hblank h0 hT d hd
    · exact (qsweep_unreach_noR (fun r hr e => hR ⟨r, hr, e⟩) hA k h0 d hd).elim
  · exact (qsweep_unreach_noL (fun r hr e => hL ⟨r, hr, e⟩) hA k hT d hd).elim

/-! ## 7. 仮定が空虚でないことの確認（具体的な表）

  qR=1 で 5 を読めば 5 を書いて右へ、0 を読めば 1 を書いて左へ qL=0、qL で 5 を読めば左へ。
  セル -1 に 5 を置き、qR・位置 -1 から始めると、0 → -1 → -2 と動いて時刻 3 に k=0 の左へ戻る。
  `Case3`・`QClosed`・`QAlive`・空白・戻り・深さ 0 の到達がすべて成り立ち、`QEnt = 1`。 -/

def nvTbl : List Quint := [⟨1, 5, 5, Dir.R, 1⟩, ⟨1, 0, 1, Dir.L, 0⟩, ⟨0, 5, 5, Dir.L, 0⟩]
def nvC : QConf := ⟨1, -1, fun x => if x = -1 then 5 else 0⟩

theorem nv_case3 : Case3 nvTbl 0 1 :=
  ⟨by decide, by decide, by decide, ⟨⟨1, 0, 1, Dir.L, 0⟩, by decide, rfl, rfl⟩,
    ⟨⟨1, 5, 5, Dir.R, 1⟩, by decide, rfl, rfl⟩⟩

theorem nv_closed : QClosed nvTbl 6 := by unfold QClosed; decide
theorem nv_alive : QAlive nvTbl nvC 3 := by unfold QAlive; decide
theorem nv_back : QP nvTbl nvC 3 < 0 := by decide
theorem nv_reach : QReach nvTbl nvC 3 (0 + (0 : Nat)) := ⟨1, by decide, by decide⟩
theorem nv_blank : ∀ x, (0 : Int) ≤ x → nvC.tape x = 0 := by
  intro x hx; show (if x = -1 then 5 else 0) = 0; rw [if_neg (by omega)]
theorem nv_ent : QEnt nvTbl nvC 0 3 = 1 := by decide

example : 2 ^ (0 / (4 * 6)) ≤ QEnt nvTbl nvC 0 3 :=
  qsweep_depth nv_case3 nv_closed (by decide) (Or.inr rfl) nv_alive 0 nv_blank (by decide)
    nv_back 0 nv_reach

end URTM.TwoState
