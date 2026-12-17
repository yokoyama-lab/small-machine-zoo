/-
  **並走の塗り替え（T22）**: 親の表 T と 1 歩ずつ並走する子の表 T' が、親の模倣の 3 項をそのまま受け継ぐことの一般定理。

  (9,14)・(11,7)・(10,7) の模倣の証明は、どれも「子は親と 1 歩ずつ同じ動きをし、子のテープは親のテープを
  領域ごとの写像で塗り替えたもの」という同じ形をしている。ここではそれを表によらない 2 段の定理にする。

  1. `lockstep_simulates`（抽象の並走）: 親の配置と子の配置の関係 R が
     (a) 親の 1 歩を子の 1 歩で写し（`hstep`）、(b) 初期配置で成り立ち（`h0`）、(c) 親の停止配置 `fin` と
     R で結ばれる子の配置は `fin'` しかなく（`hfinR`）、(d) `fin'` は子の停止配置で（`hfin'`）、
     (e) 子が決定的（`hD'`）なら、親の 3 項（停止の順方向・逆方向・非停止の同値）から子の 3 項が出る。
     親が停止しないとき子も停止しないことは (a) だけから出るので、「子が動けるのに親が止まる」配置を
     排除する仮定は要らない。

  2. `recolor_simulates`（塗り替え）: R を次の形に限ると、(a) が有限の検査 `check` に帰着する。
     * 領域（ゾーン）の型 Z と、右へ読む遷移 dR・左へ読む遷移 dL・各ゾーンでの記号の写像 f・生きているゾーン ok
       （`Paint`）。ヘッドの右隣のゾーンを zr とすると、位置 pos+1+j のゾーンは、zr から右へ
       pos+1, …, pos+j の記号を dR で読み進めたもの（`walkR`）。左も同様（`walkL`）。ヘッドのセルのゾーンは zh。
     * 子の配置は、状態を μ で写し、各セルの記号をそのセルのゾーンの f で写したもの（`paint`）。
     * 許される抽象状態の表 adm（親の状態、zl、zh、ヘッドの記号、zr の 5 つ組）に入っていて、
       左右の読み進めが ok でないゾーンに落ちないこと（`Good`）。
     `check` は、親の各規則 ρ と、ρ が働く adm の各抽象状態と、次にヘッドが乗るセルの各記号について、
     書いたセルに付けるゾーンが選べて、行き先の抽象状態が adm に入り、塗り替えた規則
     ⟨μ ρ.p, f zh ρ.s, f z ρ.t, ρ.d, μ ρ.q⟩ が子の表にあることを確かめる（`decide +kernel` で閉じる大きさ）。
     子の表が親の表の像であることも仮定しない（必要なのは塗り替えた規則が子の表にあることだけ）。

  初期配置と停止配置の読み戻し（`hfinR` を個々の表で示すとき）には、リストで書いたテープの塗り替え
  `paint_zip` を使う。

  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHSim

namespace URTM.Lockstep

open URTM URTM.KState URTM.CTSH

/-! ## 1. 抽象の並走 -/

section Transfer
variable {St Ps Sy St' Sy' : Type} {T : Machine St Ps Sy} {T' : Machine St' Ps Sy'}

/-- 停止しない配置からは、任意の長さの道がある。 -/
theorem run_of_never_halts {a : Cfg St Ps Sy} (h : ∀ N e, ¬ HaltsIn T N a e) :
    ∀ N, ∃ b, StepN T N a b := by
  intro N
  induction N with
  | zero => exact ⟨a, .refl a⟩
  | succ N ih =>
    obtain ⟨b, hb⟩ := ih
    have hnh : ¬ Halted T b := fun hh => h N b ⟨hb, hh⟩
    obtain ⟨c, hc⟩ : ∃ c, Step T b c :=
      Classical.byContradiction fun hne => hnh (fun c hc => hne ⟨c, hc⟩)
    exact ⟨c, hb.trans (StepN.single hc)⟩

variable (R : Cfg St Ps Sy → Cfg St' Ps Sy' → Prop)

/-- 並走: 親の n 歩は、R で結ばれた子の n 歩に写る。 -/
theorem lockstep_run
    (hstep : ∀ a a' b, R a a' → Step T a b → ∃ b', Step T' a' b' ∧ R b b')
    {n : Nat} {a b : Cfg St Ps Sy} (h : StepN T n a b) :
    ∀ a', R a a' → ∃ b', StepN T' n a' b' ∧ R b b' := by
  induction h with
  | refl c => intro a' h; exact ⟨a', .refl _, h⟩
  | cons h₁ _ ih =>
    intro a' ha
    obtain ⟨b', hs, hb⟩ := hstep _ _ _ ha h₁
    obtain ⟨c', hs', hc⟩ := ih b' hb
    exact ⟨c', .cons hs hs', hc⟩

/-- **抽象の並走の定理**。親 T が初期配置 a から CTSH C を模倣する 3 項を満たし、関係 R が親の 1 歩を
    子 T' の 1 歩で写し、初期配置 a と a' を結び、親の停止配置 `fin vf mf rm` と結ばれる子の配置が
    `fin' vf mf rm` だけで、それが子の停止配置であり、子が決定的なら、子は a' から同じ 3 項を満たす。 -/
theorem lockstep_simulates (hD' : Deterministic T')
    (hstep : ∀ a a' b, R a a' → Step T a b → ∃ b', Step T' a' b' ∧ R b b')
    {C : CTSH} {w : List Ch} {a : Cfg St Ps Sy} {a' : Cfg St' Ps Sy'} (h0 : R a a')
    {fin : List Ch → Nat → List Ch → Cfg St Ps Sy} {fin' : List Ch → Nat → List Ch → Cfg St' Ps Sy'}
    (hfinR : ∀ vf mf rm e', R (fin vf mf rm) e' → e' = fin' vf mf rm)
    (hfin' : ∀ vf mf rm, Halted T' (fin' vf mf rm))
    (hu : (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
      ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N a e))) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T' N a' (fin' vf mf rm)) ∧
    (∀ N e, HaltsIn T' N a' e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin' vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T' N a' e)) := by
  have fwd : ∀ N vf mf rm, StepN T N a (fin vf mf rm) → HaltsIn T' N a' (fin' vf mf rm) := by
    intro N vf mf rm h
    obtain ⟨b', hs, hb⟩ := lockstep_run R hstep h a' h0
    rw [hfinR _ _ _ _ hb] at hs
    exact ⟨hs, hfin' _ _ _⟩
  have forward : ∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T' N a' (fin' vf mf rm) := by
    intro n vf mf h
    obtain ⟨N, rm, hN, hh⟩ := hu.1 n vf mf h
    exact ⟨N, rm, hN, fwd N vf mf rm hh.1⟩
  have back : ∀ N e, HaltsIn T' N a' e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin' vf mf rm := by
    intro N e he
    by_cases hp : ∃ M e₀, HaltsIn T M a e₀
    · obtain ⟨M, e₀, hM⟩ := hp
      obtain ⟨n, vf, mf, rm, hc, rfl⟩ := hu.2.1 M e₀ hM
      exact ⟨n, vf, mf, rm, hc, Sim.halts_unique hD' he (fwd M vf mf rm hM.1)⟩
    · have hn : ∀ M e₀, ¬ HaltsIn T M a e₀ := fun M e₀ h => hp ⟨M, e₀, h⟩
      obtain ⟨b, hb⟩ := run_of_never_halts hn (N + 1)
      obtain ⟨b', hs, _⟩ := lockstep_run R hstep hb a' h0
      have := (stepN_prefix hD' he.1 he.2 hs).1
      omega
  refine ⟨forward, back, ?_⟩
  constructor
  · intro hn N e he
    obtain ⟨n, vf, mf, _, hf, _⟩ := back N e he
    exact hn n _ hf
  · intro hu' n f hf
    obtain ⟨vf, mf⟩ := f
    obtain ⟨N, rm, _, hN⟩ := forward n vf mf hf
    exact hu' N _ hN

end Transfer

/-! ## 2. ゾーンによる塗り替え -/

/-- 塗り替えの記述: 右へ・左へ読み進めるときのゾーンの遷移、各ゾーンでの記号の写像、生きているゾーン。 -/
structure Paint (Sy Sy' Z : Type) where
  dR : Z → Sy → Z
  dL : Z → Sy → Z
  f : Z → Sy → Sy'
  ok : Z → Bool

/-- 状態の写像を、停止の疑似状態はそのままにして行き先へ延ばす。 -/
def tmap {St St' Ps : Type} (μ : St → St') : Tgt St Ps → Tgt St' Ps
  | .go q => .go (μ q)
  | .halt h => .halt h

section Paint
variable {St Ps Sy St' Sy' Z : Type} (P : Paint Sy Sy' Z)

/-- 位置 i+1 のゾーンが z のときの、位置 i+1+j のゾーン（i+1, …, i+j の記号を dR で読み進める）。 -/
def walkR (t : Int → Sy) : Z → Int → Nat → Z
  | z, _, 0 => z
  | z, i, j + 1 => walkR t (P.dR z (t (i + 1))) (i + 1) j

/-- 位置 i−1 のゾーンが z のときの、位置 i−1−j のゾーン。 -/
def walkL (t : Int → Sy) : Z → Int → Nat → Z
  | z, _, 0 => z
  | z, i, j + 1 => walkL t (P.dL z (t (i - 1))) (i - 1) j

/-- 塗り替えた配置: 状態は μ で、ヘッドのセルは zh の写像で、右側・左側は読み進めたゾーンの写像で写す。 -/
def paint (μ : St → St') (zl zh zr : Z) (c : Cfg St Ps Sy) : Cfg St' Ps Sy' :=
  { st := tmap μ c.st, pos := c.pos,
    tape := fun k =>
      if k = c.pos then P.f zh (c.tape k)
      else if c.pos < k then P.f (walkR P c.tape zr c.pos (k - c.pos - 1).toNat) (c.tape k)
      else P.f (walkL P c.tape zl c.pos (c.pos - k - 1).toNat) (c.tape k) }

/-- 左右の読み進めが死んだゾーンに落ちない。 -/
def Good (zl zr : Z) (c : Cfg St Ps Sy) : Prop :=
  (∀ j, P.ok (walkR P c.tape zr c.pos j) = true) ∧ (∀ j, P.ok (walkL P c.tape zl c.pos j) = true)

/-- 塗り替えの関係: 抽象状態 (状態, zl, zh, ヘッドの記号, zr) が adm にあり、Good で、子は塗り替えた配置。 -/
def Rel (μ : St → St') (adm : List (Tgt St Ps × Z × Z × Sy × Z)) (c : Cfg St Ps Sy)
    (c' : Cfg St' Ps Sy') : Prop :=
  ∃ zl zh zr, (c.st, zl, zh, c.tape c.pos, zr) ∈ adm ∧ Good P zl zr c ∧ c' = paint P μ zl zh zr c

variable [DecidableEq St] [DecidableEq St'] [DecidableEq Ps] [DecidableEq Sy] [DecidableEq Sy']
  [DecidableEq Z]

/-- 規則 ρ が抽象状態 (·, zl, zh, ρ.s, zr) で働くときの検査。syms は記号の全体、zs はゾーンの候補。 -/
def ruleOK (μ : St → St') (T' : Machine St' Ps Sy') (syms : List Sy) (zs : List Z)
    (adm : List (Tgt St Ps × Z × Z × Sy × Z)) (ρ : Rule St Ps Sy) (zl zh zr : Z) : Bool :=
  match ρ.d with
  | .R => syms.all fun y => !P.ok (P.dR zr y) || zs.any fun z =>
      P.ok z && decide (P.dL z ρ.t = zl) && decide ((ρ.q, z, zr, y, P.dR zr y) ∈ adm) &&
      decide ((⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .R, tmap μ ρ.q⟩ : Rule St' Ps Sy') ∈ T')
  | .L => syms.all fun y => !P.ok (P.dL zl y) || zs.any fun z =>
      P.ok z && decide (P.dR z ρ.t = zr) && decide ((ρ.q, P.dL zl y, zl, y, z) ∈ adm) &&
      decide ((⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .L, tmap μ ρ.q⟩ : Rule St' Ps Sy') ∈ T')
  | .Z => zs.any fun z => decide ((ρ.q, zl, z, ρ.t, zr) ∈ adm) &&
      decide ((⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .Z, tmap μ ρ.q⟩ : Rule St' Ps Sy') ∈ T')

/-- **有限の検査**: 親の各規則と、それが働く adm の各抽象状態（左右のゾーンが生きているもの）で `ruleOK`。 -/
def check (μ : St → St') (T : Machine St Ps Sy) (T' : Machine St' Ps Sy') (syms : List Sy) (zs : List Z)
    (adm : List (Tgt St Ps × Z × Z × Sy × Z)) : Bool :=
  T.all fun ρ => adm.all fun s =>
    !(decide (s.1 = .go ρ.p) && decide (s.2.2.2.1 = ρ.s) && P.ok s.2.1 && P.ok s.2.2.2.2) ||
      ruleOK P μ T' syms zs adm ρ s.2.1 s.2.2.1 s.2.2.2.2

end Paint

/-! ### テープの補題 -/

section TapeLemmas
variable {St Ps Sy St' Sy' Z : Type} (P : Paint Sy Sy' Z)

theorem toNat_eq {x : Int} {n : Nat} (h : x = n) : x.toNat = n := by subst h; simp

theorem tape_ext {α : Type} {t₁ t₂ : Int → α} (p : Int) (h0 : t₁ p = t₂ p)
    (hr : ∀ j : Nat, t₁ (p + 1 + j) = t₂ (p + 1 + j))
    (hl : ∀ j : Nat, t₁ (p - 1 - j) = t₂ (p - 1 - j)) : t₁ = t₂ := by
  funext k
  rcases Int.lt_trichotomy k p with h | h | h
  · obtain ⟨j, hj⟩ : ∃ j : Nat, k = p - 1 - j :=
      ⟨(p - 1 - k).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    rw [hj]; exact hl j
  · rw [h]; exact h0
  · obtain ⟨j, hj⟩ : ∃ j : Nat, k = p + 1 + j :=
      ⟨(k - p - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
    rw [hj]; exact hr j

theorem cfg_ext {Q P' S : Type} {c d : Cfg Q P' S} (h1 : c.st = d.st) (h2 : c.pos = d.pos)
    (h3 : c.tape = d.tape) : c = d := by
  cases c; cases d; cases h1; cases h2; cases h3; rfl

variable {μ : St → St'} {zl zh zr : Z} {c : Cfg St Ps Sy}

theorem paint_at {k : Int} (hk : k = c.pos) : (paint P μ zl zh zr c).tape k = P.f zh (c.tape k) := by
  simp only [paint]; rw [if_pos hk]

theorem paint_right {k : Int} (j : Nat) (hk : k = c.pos + 1 + j) :
    (paint P μ zl zh zr c).tape k = P.f (walkR P c.tape zr c.pos j) (c.tape k) := by
  simp only [paint]
  rw [if_neg (by omega), if_pos (by omega), toNat_eq (show k - c.pos - 1 = (j : Int) by omega)]

theorem paint_left {k : Int} (j : Nat) (hk : k = c.pos - 1 - j) :
    (paint P μ zl zh zr c).tape k = P.f (walkL P c.tape zl c.pos j) (c.tape k) := by
  simp only [paint]
  rw [if_neg (by omega), if_neg (by omega), toNat_eq (show c.pos - k - 1 = (j : Int) by omega)]

theorem walkR_congr {t₁ t₂ : Int → Sy} :
    ∀ (j : Nat) (z : Z) (i : Int), (∀ m, i < m → t₁ m = t₂ m) → walkR P t₁ z i j = walkR P t₂ z i j
  | 0, _, _, _ => rfl
  | j + 1, z, i, h => by
    simp only [walkR]
    rw [h (i + 1) (by omega)]
    exact walkR_congr j _ _ (fun m hm => h m (by omega))

theorem walkL_congr {t₁ t₂ : Int → Sy} :
    ∀ (j : Nat) (z : Z) (i : Int), (∀ m, m < i → t₁ m = t₂ m) → walkL P t₁ z i j = walkL P t₂ z i j
  | 0, _, _, _ => rfl
  | j + 1, z, i, h => by
    simp only [walkL]
    rw [h (i - 1) (by omega)]
    exact walkL_congr j _ _ (fun m hm => h m (by omega))

theorem walkR_succ (t : Int → Sy) (z : Z) (i : Int) (j : Nat) :
    walkR P t z i (j + 1) = walkR P t (P.dR z (t (i + 1))) (i + 1) j := rfl

theorem walkL_succ (t : Int → Sy) (z : Z) (i : Int) (j : Nat) :
    walkL P t z i (j + 1) = walkL P t (P.dL z (t (i - 1))) (i - 1) j := rfl

theorem upd_ne {α : Type} {f : Int → α} {i j : Int} {v : α} (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem upd_eq {α : Type} {f : Int → α} {i : Int} {v : α} : upd f i v i = v := by
  simp [upd]

end TapeLemmas

/-! ### 1 歩の保存 -/

section StepLemma
variable {St Ps Sy St' Sy' Z : Type} (P : Paint Sy Sy' Z)
  [DecidableEq St] [DecidableEq St'] [DecidableEq Ps] [DecidableEq Sy] [DecidableEq Sy'] [DecidableEq Z]
variable {μ : St → St'} {T : Machine St Ps Sy} {T' : Machine St' Ps Sy'} {syms : List Sy} {zs : List Z}
  {adm : List (Tgt St Ps × Z × Z × Sy × Z)}

theorem check_spec (hc : check P μ T T' syms zs adm = true) {ρ : Rule St Ps Sy} (hρ : ρ ∈ T)
    {st : Tgt St Ps} {zl zh : Z} {h : Sy} {zr : Z} (hs : (st, zl, zh, h, zr) ∈ adm)
    (hst : st = .go ρ.p) (hh : h = ρ.s) (hl : P.ok zl = true) (hr : P.ok zr = true) :
    ruleOK P μ T' syms zs adm ρ zl zh zr = true := by
  unfold check at hc
  have h1 := List.all_eq_true.mp hc ρ hρ
  have h2 := List.all_eq_true.mp h1 _ hs
  simpa [hst, hh, hl, hr] using h2

/-- **1 歩の保存**: 検査が通れば、塗り替えの関係は親の 1 歩を子の 1 歩で写す。 -/
theorem rel_step (hsyms : ∀ y, y ∈ syms) (hc : check P μ T T' syms zs adm = true) :
    ∀ a a' b, Rel P μ adm a a' → Step T a b → ∃ b', Step T' a' b' ∧ Rel P μ adm b b' := by
  rintro a a' b ⟨zl, zh, zr, hadm, ⟨hgR, hgL⟩, rfl⟩ ⟨ρ, hρ, hst, hrd, rfl⟩
  have hok := check_spec P hc hρ hadm hst hrd (hgL 0) (hgR 0)
  have hst' : (paint P μ zl zh zr a).st = .go (μ ρ.p) := by simp [paint, hst, tmap]
  have hrd' : (paint P μ zl zh zr a).tape (paint P μ zl zh zr a).pos = P.f zh ρ.s := by
    show (paint P μ zl zh zr a).tape a.pos = _
    rw [paint_at P rfl, hrd]
  unfold ruleOK at hok
  cases hd : ρ.d with
  | R =>
    simp only [hd, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at hok
    have hy : P.ok (P.dR zr (a.tape (a.pos + 1))) = true := hgR 1
    rcases hok _ (hsyms (a.tape (a.pos + 1))) with hbad | ⟨z, -, ⟨⟨hzok, hzl⟩, hzadm⟩, hzT⟩
    · rw [hy] at hbad; exact absurd hbad (by decide)
    refine ⟨fire ⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .R, tmap μ ρ.q⟩ (paint P μ zl zh zr a),
      ⟨_, hzT, hst', hrd', rfl⟩, ?_⟩
    have hbpos : (fire ρ a).pos = a.pos + 1 := by simp [fire, hd, mv]
    have hbt : (fire ρ a).tape = upd a.tape a.pos ρ.t := rfl
    have hhead : (fire ρ a).tape (fire ρ a).pos = a.tape (a.pos + 1) := by
      rw [hbpos, hbt, upd_ne (by omega)]
    refine ⟨z, zr, P.dR zr (a.tape (a.pos + 1)), ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hhead]; exact hzadm
    · intro j
      rw [hbpos, hbt, walkR_congr P j _ _ (fun m hm => upd_ne (by omega)), ← walkR_succ]
      exact hgR (j + 1)
    · intro j
      cases j with
      | zero => exact hzok
      | succ j =>
        rw [hbpos, walkL_succ, show a.pos + 1 - 1 = a.pos by omega, hbt, upd_eq, hzl,
          walkL_congr P j _ _ (fun m hm => upd_ne (by omega))]
        exact hgL j
    · refine cfg_ext rfl (by simp [fire, paint, hd, mv]) ?_
      show upd (paint P μ zl zh zr a).tape a.pos (P.f z ρ.t) = _
      refine tape_ext (a.pos + 1) ?_ ?_ ?_
      · rw [upd_ne (by omega), paint_right P 0 (by simp), paint_at P hbpos.symm, hbt, upd_ne (by omega)]
        rfl
      · intro j
        rw [upd_ne (by omega), paint_right P (j + 1) (by simp; omega),
          paint_right P j (by omega), hbt, upd_ne (by omega), hbpos,
          walkR_congr P j _ (a.pos + 1) (fun m hm => upd_ne (by omega))]
        rfl
      · intro j
        cases j with
        | zero =>
          rw [show a.pos + 1 - 1 - ((0 : Nat) : Int) = a.pos by simp, upd_eq,
            paint_left P 0 (by omega), hbt, upd_eq]
          rfl
        | succ j =>
          rw [upd_ne (by omega), paint_left P j (by omega),
            paint_left P (j + 1) (by omega), walkL_succ, hbpos,
            show a.pos + 1 - 1 = a.pos by omega, hbt, upd_eq, hzl, upd_ne (by omega),
            walkL_congr P j _ a.pos (fun m hm => upd_ne (by omega))]
  | L =>
    simp only [hd, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at hok
    have hy : P.ok (P.dL zl (a.tape (a.pos - 1))) = true := hgL 1
    rcases hok _ (hsyms (a.tape (a.pos - 1))) with hbad | ⟨z, -, ⟨⟨hzok, hzr⟩, hzadm⟩, hzT⟩
    · rw [hy] at hbad; exact absurd hbad (by decide)
    refine ⟨fire ⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .L, tmap μ ρ.q⟩ (paint P μ zl zh zr a),
      ⟨_, hzT, hst', hrd', rfl⟩, ?_⟩
    have hbpos : (fire ρ a).pos = a.pos - 1 := by simp [fire, hd, mv]; omega
    have hbt : (fire ρ a).tape = upd a.tape a.pos ρ.t := rfl
    have hhead : (fire ρ a).tape (fire ρ a).pos = a.tape (a.pos - 1) := by
      rw [hbpos, hbt, upd_ne (by omega)]
    refine ⟨P.dL zl (a.tape (a.pos - 1)), zl, z, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hhead]; exact hzadm
    · intro j
      cases j with
      | zero => exact hzok
      | succ j =>
        rw [hbpos, walkR_succ, show a.pos - 1 + 1 = a.pos by omega, hbt, upd_eq, hzr,
          walkR_congr P j _ _ (fun m hm => upd_ne (by omega))]
        exact hgR j
    · intro j
      rw [hbpos, hbt, walkL_congr P j _ _ (fun m hm => upd_ne (by omega)), ← walkL_succ]
      exact hgL (j + 1)
    · refine cfg_ext rfl (by simp [fire, paint, hd, mv]) ?_
      show upd (paint P μ zl zh zr a).tape a.pos (P.f z ρ.t) = _
      refine tape_ext (a.pos - 1) ?_ ?_ ?_
      · rw [upd_ne (by omega), paint_left P 0 (by simp), paint_at P hbpos.symm, hbt, upd_ne (by omega)]
        rfl
      · intro j
        cases j with
        | zero =>
          rw [show a.pos - 1 + 1 + ((0 : Nat) : Int) = a.pos by simp, upd_eq,
            paint_right P 0 (by omega), hbt, upd_eq]
          rfl
        | succ j =>
          rw [upd_ne (by omega), paint_right P j (by omega),
            paint_right P (j + 1) (by omega), walkR_succ, hbpos,
            show a.pos - 1 + 1 = a.pos by omega, hbt, upd_eq, hzr, upd_ne (by omega),
            walkR_congr P j _ a.pos (fun m hm => upd_ne (by omega))]
      · intro j
        rw [upd_ne (by omega), paint_left P (j + 1) (by simp; omega),
          paint_left P j (by omega), hbt, upd_ne (by omega), hbpos,
          walkL_congr P j _ (a.pos - 1) (fun m hm => upd_ne (by omega))]
        rfl
  | Z =>
    simp only [hd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨z, -, hzadm, hzT⟩ := hok
    refine ⟨fire ⟨μ ρ.p, P.f zh ρ.s, P.f z ρ.t, .Z, tmap μ ρ.q⟩ (paint P μ zl zh zr a),
      ⟨_, hzT, hst', hrd', rfl⟩, ?_⟩
    have hbpos : (fire ρ a).pos = a.pos := by simp [fire, hd, mv]
    have hbt : (fire ρ a).tape = upd a.tape a.pos ρ.t := rfl
    have hhead : (fire ρ a).tape (fire ρ a).pos = ρ.t := by rw [hbpos, hbt, upd_eq]
    refine ⟨zl, z, zr, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hhead]; exact hzadm
    · intro j
      rw [hbpos, hbt, walkR_congr P j _ _ (fun m hm => upd_ne (by omega))]
      exact hgR j
    · intro j
      rw [hbpos, hbt, walkL_congr P j _ _ (fun m hm => upd_ne (by omega))]
      exact hgL j
    · refine cfg_ext rfl (by simp [fire, paint, hd, mv]) ?_
      show upd (paint P μ zl zh zr a).tape a.pos (P.f z ρ.t) = _
      refine tape_ext a.pos ?_ ?_ ?_
      · rw [upd_eq, paint_at P hbpos.symm, hbt, upd_eq]
      · intro j
        rw [upd_ne (by omega), paint_right P j rfl, paint_right P j (by omega), hbt,
          upd_ne (by omega), hbpos, walkR_congr P j _ a.pos (fun m hm => upd_ne (by omega))]
      · intro j
        rw [upd_ne (by omega), paint_left P j rfl, paint_left P j (by omega), hbt,
          upd_ne (by omega), hbpos, walkL_congr P j _ a.pos (fun m hm => upd_ne (by omega))]

/-- **塗り替えの定理（変換定理）**。親 T が初期配置 a から CTSH C を模倣する 3 項を満たし、
    塗り替え (P, μ, adm) の有限の検査 `check` が通り、子 T' が決定的で、初期配置で関係が成り立ち
    （`h0`）、親の停止配置の塗り替えが `fin'` で（`hfinR`）、それが子の停止配置なら（`hfin'`）、
    子は a' から同じ 3 項を満たす。 -/
theorem recolor_simulates (hsyms : ∀ y, y ∈ syms) (hc : check P μ T T' syms zs adm = true)
    (hD' : Deterministic T')
    {C : CTSH} {w : List Ch} {a : Cfg St Ps Sy} {a' : Cfg St' Ps Sy'} (h0 : Rel P μ adm a a')
    {fin : List Ch → Nat → List Ch → Cfg St Ps Sy} {fin' : List Ch → Nat → List Ch → Cfg St' Ps Sy'}
    (hfinR : ∀ vf mf rm e', Rel P μ adm (fin vf mf rm) e' → e' = fin' vf mf rm)
    (hfin' : ∀ vf mf rm, Halted T' (fin' vf mf rm))
    (hu : (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T N a (fin vf mf rm)) ∧
      (∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
      ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N a e))) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N ∧ HaltsIn T' N a' (fin' vf mf rm)) ∧
    (∀ N e, HaltsIn T' N a' e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin' vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T' N a' e)) :=
  lockstep_simulates (Rel P μ adm) hD' (rel_step P hsyms hc) h0 hfinR hfin' hu

end StepLemma

/-! ## 3. リストで書いたテープの塗り替え（読み戻し用） -/

section Zip
variable {St Ps Sy St' Sy' Z : Type} (P : Paint Sy Sy' Z)

/-- 右へ読み進めながら写す。 -/
def mapR : Z → List Sy → List Sy'
  | _, [] => []
  | z, x :: xs => P.f z x :: mapR (P.dR z x) xs

/-- 左へ読み進めながら写す（リストはヘッドに近い順）。 -/
def mapL : Z → List Sy → List Sy'
  | _, [] => []
  | z, x :: xs => P.f z x :: mapL (P.dL z x) xs

theorem mapL_length : ∀ (z : Z) (L : List Sy), (mapL P z L).length = L.length
  | _, [] => rfl
  | z, _ :: xs => by simp [mapL, mapL_length _ xs]

variable {bk : Sy} {bk' : Sy'}

theorem tp_right {α : Type} {b : α} (A B : List α) (h : α) (m : Nat) :
    Sim.tp b (A ++ h :: B) (A.length + 1 + m) = B.getD m b := by
  rw [show (A.length : Int) + 1 + m = ((A.length + 1 + m : Nat) : Int) by omega, Sim.tp_ofNat]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show A.length + 1 + m - A.length = m + 1 by omega]
  simp

theorem tp_left {α : Type} {b : α} (A R : List α) (m : Nat) :
    Sim.tp b (A ++ R) (A.length - 1 - m) = A.reverse.getD m b := by
  by_cases hm : m < A.length
  · rw [show (A.length : Int) - 1 - m = ((A.length - 1 - m : Nat) : Int) by omega, Sim.tp_ofNat]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_reverse hm]
  · rw [show (A.length : Int) - 1 - m = Int.negSucc (m - A.length) by rw [Int.negSucc_eq]; omega]
    simp only [Sim.tp, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem walkR_list (hb : ∀ z, P.f z bk = bk') {t : Int → Sy} :
    ∀ (j : Nat) (z : Z) (i : Int) (B : List Sy), (∀ m : Nat, t (i + 1 + m) = B.getD m bk) →
      P.f (walkR P t z i j) (t (i + 1 + j)) = (mapR P z B).getD j bk'
  | 0, z, i, B, hB => by
    have := hB 0
    cases B with
    | nil => simp at this; simp [walkR, this, hb, mapR]
    | cons x B => simp at this; simp [walkR, this, mapR]
  | j + 1, z, i, B, hB => by
    cases B with
    | nil =>
      rw [hB (j + 1)]; simp [hb, mapR]
    | cons x B =>
      have h0 := hB 0
      simp at h0
      rw [walkR_succ, h0, show i + 1 + ((j + 1 : Nat) : Int) = i + 1 + 1 + j by omega]
      simp only [mapR, List.getD_cons_succ]
      exact walkR_list hb j _ (i + 1) B (fun m => by
        rw [show i + 1 + 1 + (m : Int) = i + 1 + ((m + 1 : Nat) : Int) by omega, hB (m + 1)]
        simp)

theorem walkL_list (hb : ∀ z, P.f z bk = bk') {t : Int → Sy} :
    ∀ (j : Nat) (z : Z) (i : Int) (L : List Sy), (∀ m : Nat, t (i - 1 - m) = L.getD m bk) →
      P.f (walkL P t z i j) (t (i - 1 - j)) = (mapL P z L).getD j bk'
  | 0, z, i, L, hL => by
    have := hL 0
    cases L with
    | nil => simp at this; simp [walkL, this, hb, mapL]
    | cons x L => simp at this; simp [walkL, this, mapL]
  | j + 1, z, i, L, hL => by
    cases L with
    | nil =>
      rw [hL (j + 1)]; simp [hb, mapL]
    | cons x L =>
      have h0 := hL 0
      simp at h0
      rw [walkL_succ, h0, show i - 1 - ((j + 1 : Nat) : Int) = i - 1 - 1 - j by omega]
      simp only [mapL, List.getD_cons_succ]
      exact walkL_list hb j _ (i - 1) L (fun m => by
        rw [show i - 1 - 1 - (m : Int) = i - 1 - ((m + 1 : Nat) : Int) by omega, hL (m + 1)]
        simp)

/-- **リストで書いたテープの塗り替え**: テープ A · h · B（ヘッドは h、範囲外は bk）の塗り替えは、
    左を mapL で、ヘッドを f zh で、右を mapR で写したリストのテープ（範囲外は bk'）。
    どのゾーンも bk を bk' に写すことを仮定する。 -/
theorem paint_zip (hb : ∀ z, P.f z bk = bk') (μ : St → St') (zl zh zr : Z) (st : Tgt St Ps)
    (A : List Sy) (h : Sy) (B : List Sy) :
    paint P μ zl zh zr { st := st, pos := A.length, tape := Sim.tp bk (A ++ h :: B) } =
      { st := tmap μ st, pos := A.length,
        tape := Sim.tp bk' ((mapL P zl A.reverse).reverse ++ P.f zh h :: mapR P zr B) } := by
  have hlen : ((mapL P zl A.reverse).reverse).length = A.length := by
    simp [mapL_length]
  refine cfg_ext rfl rfl ?_
  refine tape_ext (A.length : Int) ?_ ?_ ?_
  · rw [paint_at P rfl]
    simp only
    rw [Sim.tp_at, ← hlen, Sim.tp_at]
  · intro j
    rw [paint_right P j rfl]
    simp only
    rw [← hlen, tp_right, hlen]
    exact walkR_list P hb j zr _ B (fun m => tp_right A B h m)
  · intro j
    rw [paint_left P j rfl]
    simp only
    rw [← hlen, tp_left, hlen, List.reverse_reverse]
    exact walkL_list P hb j zl _ A.reverse (fun m => tp_left A (h :: B) m)

/-- ゾーン c が自分自身へ戻り（右へも左へも）、記号を変えないなら、そのゾーンだけの塗り替えは状態の写像だけ。 -/
theorem walkR_fix {c : Z} (hc : ∀ x, P.dR c x = c) (t : Int → Sy) : ∀ j i, walkR P t c i j = c
  | 0, _ => rfl
  | j + 1, i => by rw [walkR_succ, hc]; exact walkR_fix hc t j (i + 1)

theorem walkL_fix {c : Z} (hc : ∀ x, P.dL c x = c) (t : Int → Sy) : ∀ j i, walkL P t c i j = c
  | 0, _ => rfl
  | j + 1, i => by rw [walkL_succ, hc]; exact walkL_fix hc t j (i - 1)

end Zip

end URTM.Lockstep
