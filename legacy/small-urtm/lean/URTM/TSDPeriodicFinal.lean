/-
  2 状態 RTM の停止問題: **周期的な背景での決定可能性。Morita の五つ組の表の層**。**手書き**。
  （台帳 P-urtm-17・出口 X-urtm2state-04/05。docs/16 §3。2026-10-24）

  `TSDFinal.decide2_correct`・`TSDHaltState.decide2_halt_correct` の周期版:
    * §1 `mono_pos_bound_p` : 右単調な表では、右の周期の領域の**同じ位相のセル**
      b+1, b+1+p, b+1+2p の最初の到着時の状態（2 通り）のうち 2 つが一致し、右しか見ない機械の
      自己相似（`qescape`、ずらし p か 2p）で停止と矛盾。よってヘッドは b+2p を越えない
      （旧版 `mono_pos_bound` の「b+2」は p = 1 の場合。有限性の使用箇所はここだった。批判 L1）
    * §1 `mono_time_bound_p` / `decideMonoP_correct` : 右単調な表の判定（停留 Z を含む）
    * §2 `decide2P_correct` : **可逆（Def. 5.4）で状態が 2 つの任意の五つ組 TM** について、
      周期の背景の初期配置から停止するかを決める全域の手続き。場合 (iii) は方向状態機械へ移して
      `decideHaltP`（TSDPeriodicMain）、単調な場合は §1（左単調は鏡像。左の周期が右の周期になる）
    * §2 `decide2P_halt_correct` : 停止用の状態 qf（出ていく規則が無い）を許した版
    * §3 有限の表示（`PInput`）から: `decide2Fin_correct`・`decide2Fin_halt_correct`
    * §4 片側だけ周期（semi-weak）の系
    * §5 空虚でないことの確認（周期の背景で停止する例・停止しない例・単調な例）
-/
import URTM.TSDPeriodicMain
import URTM.TSDHaltState

namespace URTM.TwoState

/-! ## 1. 単調な場合（右単調）: 同じ位相のセルでの鳩の巣 -/

section MonoP
variable {tbl : List Quint} {c : QConf} {T : Nat}

/-- **右単調な実行はヘッドが b + 2p を越えない**（停止するなら）。右の (b, ∞) は周期 p。 -/
theorem QHaltRun.mono_pos_bound_p (hm : RightMono tbl) (hR : QHaltRun tbl c T) {q₀ q₁ : Nat}
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (hst : c.st = q₀ ∨ c.st = q₁) (b : Int)
    (p : Nat) (hp : 1 ≤ p) (hb : c.pos ≤ b)
    (hper : ∀ x, b < x → c.tape (x + p) = c.tape x) :
    ∀ t, t ≤ T → QP tbl c t ≤ b + 2 * (p : Int) := by
  intro t ht
  refine Classical.byContradiction fun hc => ?_
  have hge : b + 2 * (p : Int) + 1 ≤ QP tbl c t := by omega
  -- q に初めて着いた時、q 以上はまだ初期の中身
  have arrive : ∀ q : Int, b < q → q ≤ b + 2 * (p : Int) + 1 →
      ∃ f, 1 ≤ f ∧ f ≤ t ∧ QP tbl c f = q ∧ ∀ x, q ≤ x → (qtr tbl c f).tape x = c.tape x := by
    intro q hq1 hq2
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hR.first_arrival hm q (by omega) t ht (by omega)
    refine ⟨f, hf1, hf2, hf3, fun x hx => ?_⟩
    have := hR.cell_frozen x 0 f (by omega) (fun u _ h2 he => by have := hf4 u (by omega); omega)
    rw [Nat.zero_add] at this
    rw [this]; rfl
  obtain ⟨f₁, _, _, hp₁, hb₁⟩ := arrive (b + 1) (by omega) (by omega)
  obtain ⟨f₂, _, _, hp₂, hb₂⟩ := arrive (b + 1 + p) (by omega) (by omega)
  obtain ⟨f₃, _, _, hp₃, hb₃⟩ := arrive (b + 1 + 2 * p) (by omega) (by omega)
  -- 着く時刻は増える（位置は減らないので）
  have mono_time : ∀ f f' : Nat, f ≤ T → f' ≤ T → QP tbl c f < QP tbl c f' → f < f' := by
    intro f f' hf hf' hlt
    refine Classical.byContradiction fun hn => ?_
    have : QP tbl c f' ≤ QP tbl c f := by
      have key : ∀ n, f' + n ≤ T → QP tbl c f' ≤ QP tbl c (f' + n) := by
        intro n
        induction n with
        | zero => intro _; exact Int.le_refl _
        | succ n ih =>
          intro h
          have := hR.mono_move hm (f' + n) (by omega)
          have := ih (by omega)
          rw [show f' + (n + 1) = f' + n + 1 by omega]; omega
      have := key (f - f') (by omega)
      rwa [show f' + (f - f') = f by omega] at this
    omega
  have h12 := mono_time f₁ f₂ (by omega) (by omega) (by omega)
  have h23 := mono_time f₂ f₃ (by omega) (by omega) (by omega)
  have s₁ := hR.st_mem hstates hst f₁ (by omega)
  have s₂ := hR.st_mem hstates hst f₂ (by omega)
  have s₃ := hR.st_mem hstates hst f₃ (by omega)
  -- 周期: 右の領域では p だけ左の初期の中身と等しい
  have per1 : ∀ x, b + 1 + (p : Int) ≤ x → c.tape x = c.tape (x - p) := by
    intro x hx
    have := hper (x - p) (by omega)
    rw [show x - (p : Int) + p = x by omega] at this; exact this
  -- 同じ状態の 2 つの到着で逃走補題
  have esc : ∀ f f' : Nat, ∀ q q' : Int, f < f' → f' ≤ T → QP tbl c f = q → QP tbl c f' = q' →
      q < q' → (∀ x, q ≤ x → (qtr tbl c f).tape x = c.tape x) →
      (∀ x, q' ≤ x → (qtr tbl c f').tape x = c.tape x) →
      (∀ x, q' ≤ x → c.tape x = c.tape (x - (q' - q))) →
      (qtr tbl c f).st = (qtr tbl c f').st → False := by
    intro f f' q q' hff hf' hq hq' hqq hbf hbf' hpq hs
    have := qescape hm (qtr tbl c f) (qtr tbl c f') (f' - f) (q' - q) (by omega)
      (by have := hR.run_mid f (f' - f) (by omega); rwa [show f + (f' - f) = f' by omega] at this)
      hs.symm (by show QP tbl c f' = QP tbl c f + (q' - q); omega)
      (fun x hx => by
        have hx' : q' ≤ x := by have : QP tbl c f' ≤ x := hx; omega
        rw [hbf' x hx', hbf (x - (q' - q)) (by omega)]
        exact hpq x hx')
    exact this _ (hR.run_from f (by omega))
  by_cases e12 : (qtr tbl c f₁).st = (qtr tbl c f₂).st
  · exact esc f₁ f₂ (b + 1) (b + 1 + p) h12 (by omega) hp₁ hp₂ (by omega) hb₁ hb₂
      (fun x hx => by rw [per1 x hx]; congr 1; omega) e12
  · by_cases e23 : (qtr tbl c f₂).st = (qtr tbl c f₃).st
    · exact esc f₂ f₃ (b + 1 + p) (b + 1 + 2 * p) h23 (by omega) hp₂ hp₃ (by omega) hb₂ hb₃
        (fun x hx => by rw [per1 x (by omega)]; congr 1; omega) e23
    · have e13 : (qtr tbl c f₁).st = (qtr tbl c f₃).st := by
        rcases s₁ with h1 | h1 <;> rcases s₂ with h2 | h2 <;> rcases s₃ with h3 | h3 <;>
          first
          | (rw [h1, h3]; done)
          | (exfalso; apply e12; rw [h1, h2]; done)
          | (exfalso; apply e23; rw [h2, h3]; done)
      exact esc f₁ f₃ (b + 1) (b + 1 + 2 * p) (by omega) (by omega) hp₁ hp₃ (by omega) hb₁ hb₃
        (fun x hx => by
          rw [per1 x (by omega), per1 (x - p) (by omega)]; congr 1; omega) e13

end MonoP

/-- 右単調な表の歩数の上界（窓 [a, b+2p] の配置の数）。 -/
def monoBoundP (nsym : Nat) (a b : Int) (p : Nat) : Nat :=
  csize nsym ((b - a + 1).toNat + 2 * p)

theorem QHaltRun.mono_time_bound_p {tbl : List Quint} {c : QConf} {T : Nat} (hm : RightMono tbl)
    (hR : QHaltRun tbl c T) {q₀ q₁ : Nat} (hne : q₀ ≠ q₁)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (hst : c.st = q₀ ∨ c.st = q₁)
    {nsym : Nat} (hcl : QClosed tbl nsym) (hinit : ∀ x, c.tape x < nsym) (a b : Int) (p : Nat)
    (hp : 1 ≤ p) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hper : ∀ x, b < x → c.tape (x + p) = c.tape x) :
    T < monoBoundP nsym a b p := by
  have hpb := hR.mono_pos_bound_p hm hstates hst b p hp hb hper
  have hge := hR.mono_ge hm
  obtain ⟨W, hW⟩ : ∃ W : Nat, W = (b - a + 1).toNat + 2 * p := ⟨_, rfl⟩
  have hWi : (W : Int) = b - a + 1 + 2 * p := by rw [hW]; omega
  have hinw : ∀ t, t ≤ T → InWinB nsym a W c.tape (qConf2 q₀ (qtr tbl c t)) := by
    intro t ht
    refine ⟨by have := hge t ht; show a ≤ QP tbl c t; omega,
      by have := hpb t ht; show QP tbl c t < a + W; omega, ?_, hR.tape_lt hcl hinit t ht⟩
    intro x hx
    show (qtr tbl c t).tape x = c.tape x
    have := hR.cell_frozen x 0 t (by omega) (fun u _ h2 he => by
      have h1 := hge u (by omega); have h2' := hpb u (by omega)
      rw [he] at h1 h2'; omega)
    rw [Nat.zero_add] at this
    rw [this]; rfl
  unfold monoBoundP
  rw [← hW]
  refine Classical.byContradiction fun hbig => ?_
  obtain ⟨i, j, hij, hjK, hq⟩ := pigeon (csize nsym W)
    (fun t => ccode nsym a W (qConf2 q₀ (qtr tbl c t))) (fun t ht => ccode_ltB (hinw t (by omega)))
  have he := ccode_injB (hinw i (by omega)) (hinw j (by omega)) hq
  apply hR.no_repeat i j hij (by omega)
  have si := hR.st_mem hstates hst i (by omega)
  have sj := hR.st_mem hstates hst j (by omega)
  unfold qConf2 at he
  injection he with h1 h2 h3
  have hst' : (qtr tbl c i).st = (qtr tbl c j).st := by
    rcases si with hi | hi <;> rcases sj with hj | hj
    · rw [hi, hj]
    · exfalso
      rw [hi, hj, if_pos rfl, if_neg (Ne.symm hne)] at h3
      exact absurd h3 (by decide)
    · exfalso
      rw [hi, hj, if_neg (Ne.symm hne), if_pos rfl] at h3
      exact absurd h3 (by decide)
    · rw [hi, hj]
  cases hqi : qtr tbl c i
  cases hqj : qtr tbl c j
  rw [hqi, hqj] at h1 h2 hst'
  simp only at h1 h2 hst'
  rw [h1, h2, hst']

/-- 右単調な表の判定（ちょうど `monoBoundP` 歩回す）。 -/
def decideMonoP (tbl : List Quint) (nsym : Nat) (a b : Int) (p : Nat) (c : QConf) : Bool :=
  (qrun tbl (monoBoundP nsym a b p) c).isNone

theorem decideMonoP_correct {tbl : List Quint} (hm : RightMono tbl) {q₀ q₁ : Nat} (hne : q₀ ≠ q₁)
    (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) {nsym : Nat} (hcl : QClosed tbl nsym)
    (a b : Int) (p : Nat) (hp : 1 ≤ p) (c : QConf) (hst : c.st = q₀ ∨ c.st = q₁)
    (hinit : ∀ x, c.tape x < nsym) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hper : ∀ x, b < x → c.tape (x + p) = c.tape x) :
    decideMonoP tbl nsym a b p c = true ↔ QHalts tbl c := by
  constructor
  · intro h
    unfold decideMonoP at h
    cases hr : qrun tbl (monoBoundP nsym a b p) c with
    | none => exact ⟨_, hr⟩
    | some x => rw [hr] at h; exact absurd h (by simp)
  · intro h
    obtain ⟨T, hR⟩ := qhalts_haltRun h
    have hT := hR.mono_time_bound_p hm hne hstates hst hcl hinit a b p hp ha hb hper
    have := qrun_none_mono tbl c (T + 1) (monoBoundP nsym a b p) hR.dead (by omega)
    unfold decideMonoP; rw [this]; rfl

/-! ## 2. 主定理（Morita の表そのもの、周期の背景） -/

/-- **場合 (iii) の決定可能性（周期の背景）**。 -/
theorem case3_decidable_p {tbl : List Quint} {qL qR : Nat} (h : Case3 tbl qL qR) {nsym : Nat}
    (hcl : QClosed tbl nsym) (a b : Int) (pL pR : Nat) (hpL : 1 ≤ pL) (hpR : 1 ≤ pR)
    (c : QConf) (hst : c.st = qL ∨ c.st = qR) (hinit : ∀ x, c.tape x < nsym)
    (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hperL : ∀ x, x < a → c.tape (x - pL) = c.tape x)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decideHaltP (ruleOf tbl qL qR) nsym a b pL pR (toC2 qL c) = true ↔ QHalts tbl c := by
  rw [QHalts_iff_Halts h c hst]
  exact decideHaltP_correct _ (ruleOf_NoZ tbl qL qR) nsym (ruleOf_Closed hcl qL qR) a b pL pR
    hpL hpR _ hinit ha hb hperL hperR

/-- **決定手続き（Morita の表そのもの、周期の背景）**。 -/
def decide2P (tbl : List Quint) (q₀ q₁ nsym : Nat) (a b : Int) (pL pR : Nat) (c : QConf) :
    Bool :=
  match tbl.find? (fun r => r.d == Dir.L) with
  | some rl =>
    if tbl.any (fun r => r.d == Dir.R) then
      decideHaltP (ruleOf tbl rl.q (if rl.q = q₀ then q₁ else q₀)) nsym a b pL pR (toC2 rl.q c)
    else decideMonoP (mirT tbl) nsym (-b) (-a) pL (mirQ c)
  | none => decideMonoP tbl nsym a b pR c

/-- **主定理（周期の背景）**: 可逆（Morita Def. 5.4）で状態が q₀, q₁ の 2 つだけの五つ組 TM
    について、初期配置 `… wL wL u wR wR …`（窓 [a,b] の外は左が周期 pL・右が周期 pR、
    ヘッドは窓の中）から停止するかを `decide2P` が正しく判定する。停止は「適用できる規則が無い」。 -/
theorem decide2P_correct (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hne : q₀ ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (nsym : Nat)
    (hcl : QClosed tbl nsym) (a b : Int) (pL pR : Nat) (hpL : 1 ≤ pL) (hpR : 1 ≤ pR)
    (c : QConf) (hst : c.st = q₀ ∨ c.st = q₁) (hinit : ∀ x, c.tape x < nsym)
    (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hperL : ∀ x, x < a → c.tape (x - pL) = c.tape x)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decide2P tbl q₀ q₁ nsym a b pL pR c = true ↔ QHalts tbl c := by
  unfold decide2P
  cases hL : tbl.find? (fun r => r.d == Dir.L) with
  | none =>
    -- 左へ動く規則が無い: 右単調
    have hm : RightMono tbl := by
      intro r hr hd
      have := List.find?_eq_none.mp hL r hr
      simp [hd] at this
    exact decideMonoP_correct hm hne hstates hcl a b pR hpR c hst hinit ha hb hperR
  | some rl =>
    have hrl := List.mem_of_find?_eq_some hL
    have hrld : rl.d = Dir.L := by have := List.find?_some hL; simpa using this
    simp only
    by_cases hR : tbl.any (fun r => r.d == Dir.R) = true
    · rw [if_pos hR]
      -- 場合 (iii)
      obtain ⟨rr, hrr, hrrd⟩ := List.any_eq_true.mp hR
      have hrrd' : rr.d = Dir.R := by simpa using hrrd
      let qL := rl.q
      let qR := if rl.q = q₀ then q₁ else q₀
      have hqLmem := hstates rl hrl
      have hneLR : qL ≠ qR := by
        show rl.q ≠ (if rl.q = q₀ then q₁ else q₀)
        by_cases h : rl.q = q₀
        · rw [if_pos h, h]; exact hne
        · rw [if_neg h]; exact h
      have hmemLR : ∀ q, (q = q₀ ∨ q = q₁) → (q = qL ∨ q = qR) := by
        intro q hq
        show q = rl.q ∨ q = (if rl.q = q₀ then q₁ else q₀)
        by_cases h : rl.q = q₀
        · rw [if_pos h]; rcases hq with hq | hq
          · left; rw [hq, h]
          · right; exact hq
        · rw [if_neg h]; rcases hq with hq | hq
          · right; exact hq
          · left; rcases hqLmem with h' | h'
            · exact absurd h' h
            · rw [hq, h']
      have hrrq : rr.q = qR := by
        rcases hmemLR rr.q (hstates rr hrr) with h | h
        · exfalso
          have := same_next_state_same_dir hrev hrr hrl h
          rw [hrrd', hrld] at this; exact Dir.noConfusion this
        · exact h
      have h3 : Case3 tbl qL qR :=
        ⟨hrev, hneLR, fun r hr => hmemLR r.q (hstates r hr), ⟨rl, hrl, rfl, hrld⟩,
          ⟨rr, hrr, hrrq, hrrd'⟩⟩
      exact case3_decidable_p h3 hcl a b pL pR hpL hpR c (hmemLR c.st hst) hinit ha hb
        hperL hperR
    · rw [if_neg hR]
      -- 右へ動く規則が無い: 鏡像で右単調（左の周期 pL が鏡像の右の周期になる）
      have hm : RightMono (mirT tbl) := by
        intro r hr hd
        obtain ⟨r₀, hr₀, rfl⟩ := mem_mirT hr
        have hd0 : r₀.d = Dir.R := by
          unfold mirQuint at hd; simp only at hd
          cases h : r₀.d <;> rw [h] at hd <;> simp [flipD] at hd ⊢
        exact hR (List.any_eq_true.mpr ⟨r₀, hr₀, by simp [hd0]⟩)
      rw [← QHalts_mir]
      exact decideMonoP_correct hm hne
        (fun r hr => by obtain ⟨r₀, hr₀, rfl⟩ := mem_mirT hr; exact hstates r₀ hr₀)
        (fun r hr hs => by
          obtain ⟨r₀, hr₀, rfl⟩ := mem_mirT hr
          exact hcl r₀ hr₀ hs)
        (-b) (-a) pL hpL (mirQ c) hst (fun x => hinit _) (by show -b ≤ -c.pos; omega)
        (by show -c.pos ≤ -a; omega)
        (fun x hx => by
          show c.tape (-(x + pL)) = c.tape (-x)
          have := hperL (-x) (by omega)
          rw [show -x - (pL : Int) = -(x + pL) by omega] at this
          exact this)

/-- **停止用の状態 qf を許した主定理（周期の背景）**: 状態 q₀, q₁ と、出ていく規則の無い
    停止用の状態 qf（Morita の表の「最終状態」）。 -/
theorem decide2P_halt_correct (tbl : List Quint) (hdet : deterministic tbl = true)
    (hrev : reversible tbl = true) (q₀ q₁ qf : Nat) (hne : q₀ ≠ q₁) (hf0 : qf ≠ q₀)
    (hf1 : qf ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁ ∨ r.q = qf)
    (hno : ∀ r ∈ tbl, r.p ≠ qf) (nsym : Nat) (hcl : QClosed tbl nsym) (a b : Int)
    (pL pR : Nat) (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (c : QConf) (hst : c.st = q₀ ∨ c.st = q₁)
    (hinit : ∀ x, c.tape x < nsym) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hperL : ∀ x, x < a → c.tape (x - pL) = c.tape x)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decide2P (dropInto qf tbl) q₀ q₁ nsym a b pL pR c = true ↔ QHalts tbl c := by
  have hc : c.st ≠ qf := by rcases hst with h | h <;> rw [h] <;> exact fun e => by simp_all
  rw [← QHalts_drop_iff hdet hno c hc]
  refine decide2P_correct _ (allPairs_filter _ _ _ hrev) q₀ q₁ hne ?_ nsym ?_ a b pL pR hpL hpR
    c hst hinit ha hb hperL hperR
  · intro r hr
    obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    have : r.q ≠ qf := by simpa using hr2
    rcases hstates r hr1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h this
  · intro r hr hs
    exact hcl r (List.mem_filter.mp hr).1 hs

/-! ## 3. 有限の表示から（`PInput`: 窓の中身 u・周期語 wL, wR・ヘッドの位置、と状態） -/

/-- 表示から五つ組 TM の配置へ（状態 st）。 -/
def PInput.qconf (I : PInput) (st : Nat) : QConf := ⟨st, I.hd, I.tape⟩

/-- **決定手続き（有限の表示から）**。 -/
def decide2Fin (tbl : List Quint) (q₀ q₁ nsym : Nat) (I : PInput) (st : Nat) : Bool :=
  decide2P tbl q₀ q₁ nsym 0 ((I.u.length : Int) - 1) I.wL.length I.wR.length (I.qconf st)

theorem decide2Fin_correct (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hne : q₀ ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (nsym : Nat)
    (hcl : QClosed tbl nsym) (I : PInput) (hV : I.Valid nsym) (st : Nat)
    (hst : st = q₀ ∨ st = q₁) :
    decide2Fin tbl q₀ q₁ nsym I st = true ↔ QHalts tbl (I.qconf st) :=
  decide2P_correct tbl hrev q₀ q₁ hne hstates nsym hcl 0 _ _ _ hV.2.1 hV.2.2.1 (I.qconf st) hst
    (PInput.tape_lt hV) (by show (0 : Int) ≤ (I.hd : Int); omega)
    (by show (I.hd : Int) ≤ (I.u.length : Int) - 1; have := hV.1; omega)
    (fun x hx => I.tape_perL x hx) (fun x hx => I.tape_perR x hx)

theorem decide2Fin_halt_correct (tbl : List Quint) (hdet : deterministic tbl = true)
    (hrev : reversible tbl = true) (q₀ q₁ qf : Nat) (hne : q₀ ≠ q₁) (hf0 : qf ≠ q₀)
    (hf1 : qf ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁ ∨ r.q = qf)
    (hno : ∀ r ∈ tbl, r.p ≠ qf) (nsym : Nat) (hcl : QClosed tbl nsym) (I : PInput)
    (hV : I.Valid nsym) (st : Nat) (hst : st = q₀ ∨ st = q₁) :
    decide2Fin (dropInto qf tbl) q₀ q₁ nsym I st = true ↔ QHalts tbl (I.qconf st) :=
  decide2P_halt_correct tbl hdet hrev q₀ q₁ qf hne hf0 hf1 hstates hno nsym hcl 0 _ _ _
    hV.2.1 hV.2.2.1 (I.qconf st) hst (PInput.tape_lt hV)
    (by show (0 : Int) ≤ (I.hd : Int); omega)
    (by show (I.hd : Int) ≤ (I.u.length : Int) - 1; have := hV.1; omega)
    (fun x hx => I.tape_perL x hx) (fun x hx => I.tape_perR x hx)

/-! ## 4. 片側だけ周期（semi-weak）は特別な場合 -/

/-- **系（semi-weak、左が空白）**: 窓の左が空白（有限）で右だけが周期の配置は、
    左の周期 1 の特別な場合。 -/
theorem decide2P_semiweak (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hne : q₀ ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (nsym : Nat)
    (hcl : QClosed tbl nsym) (a b : Int) (pR : Nat) (hpR : 1 ≤ pR) (c : QConf)
    (hst : c.st = q₀ ∨ c.st = q₁) (hinit : ∀ x, c.tape x < nsym) (ha : a ≤ c.pos)
    (hb : c.pos ≤ b) (hblank : ∀ x, x < a → c.tape x = 0)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decide2P tbl q₀ q₁ nsym a b 1 pR c = true ↔ QHalts tbl c :=
  decide2P_correct tbl hrev q₀ q₁ hne hstates nsym hcl a b 1 pR (Nat.le_refl 1) hpR c hst hinit
    ha hb (fun x hx => by rw [hblank x hx, hblank _ (by omega)]) hperR

/-! ## 5. 空虚でないことの確認（具体的な表と周期の背景）

  判定の値そのものは `haltBoundP`・`monoBoundP` 歩の実行なので評価しない。値は主定理から従う。
  背景はどれも空白でない周期の語（右 `10` の繰り返し等）。 -/

/-- 周期の背景 `… 1 1 [0] 1 0 1 0 …`（窓はセル 0 だけ、左は周期 1 の `1`、右は周期 2 の `10`）。 -/
def nvI1 : PInput := ⟨[0], [1], [1, 0], 0⟩

theorem nvI1_valid : nvI1.Valid 2 := by unfold PInput.Valid; decide

/-! ### 場合 (iii) で停止する例: 状態 0 で 0 を読むと 1 を書いて右へ状態 1。
    セル 1 の 1 を状態 1 で読むと規則が無い。 -/

def hpTbl : List Quint := [⟨0, 0, 1, Dir.R, 1⟩, ⟨1, 0, 0, Dir.L, 0⟩]

theorem hpTbl_rev : reversible hpTbl = true := by decide
theorem hpTbl_det : deterministic hpTbl = true := by decide

theorem hpTbl_states : ∀ r ∈ hpTbl, r.q = 0 ∨ r.q = 1 := by
  intro r hr; simp [hpTbl] at hr; rcases hr with rfl | rfl <;> simp

theorem hpTbl_closed : QClosed hpTbl 2 := by
  intro r hr _; simp [hpTbl] at hr; rcases hr with rfl | rfl <;> simp

theorem hpTbl_halts : QHalts hpTbl (nvI1.qconf 0) := ⟨2, by rfl⟩

theorem hpTbl_decide : decide2Fin hpTbl 0 1 2 nvI1 0 = true :=
  (decide2Fin_correct hpTbl hpTbl_rev 0 1 (by decide) hpTbl_states 2 hpTbl_closed nvI1
    nvI1_valid 0 (Or.inl rfl)).mpr hpTbl_halts

/-! ### 場合 (iii) で停止しない例: 状態 1 は 0 も 1 も読めて右へ状態 1（永久に右へ）。
    背景は左右とも周期 2 の `10`。 -/

def epTbl : List Quint := [⟨1, 0, 1, Dir.R, 1⟩, ⟨1, 1, 0, Dir.R, 1⟩, ⟨0, 0, 0, Dir.L, 0⟩]

def nvI2 : PInput := ⟨[0], [1, 0], [1, 0], 0⟩

theorem nvI2_valid : nvI2.Valid 2 := by unfold PInput.Valid; decide

theorem epTbl_rev : reversible epTbl = true := by decide

theorem epTbl_states : ∀ r ∈ epTbl, r.q = 0 ∨ r.q = 1 := by
  intro r hr; simp [epTbl] at hr; rcases hr with rfl | rfl | rfl <;> simp

theorem epTbl_closed : QClosed epTbl 2 := by
  intro r hr _; simp [epTbl] at hr; rcases hr with rfl | rfl | rfl <;> simp

theorem epTbl_never : ∀ (n : Nat) (p : Int) (t : Int → Nat), (∀ x, t x < 2) →
    qrun epTbl n ⟨1, p, t⟩ ≠ none := by
  intro n
  induction n with
  | zero => intro p t _; simp [qrun]
  | succ n ih =>
    intro p t ht
    have h2 := ht p
    have hcase : t p = 0 ∨ t p = 1 := by omega
    obtain ⟨v, hv, hs⟩ : ∃ v, v < 2 ∧ qstep epTbl ⟨1, p, t⟩ = some ⟨1, p + 1, write t p v⟩ := by
      rcases hcase with h | h
      · refine ⟨1, by omega, ?_⟩
        unfold qstep
        show (match find? epTbl 1 (t p) with
          | none => none
          | some r => some (⟨r.q, move r.d p, write t p r.t⟩ : QConf)) = _
        rw [h]; rfl
      · refine ⟨0, by omega, ?_⟩
        unfold qstep
        show (match find? epTbl 1 (t p) with
          | none => none
          | some r => some (⟨r.q, move r.d p, write t p r.t⟩ : QConf)) = _
        rw [h]; rfl
    rw [qrun_succ_some epTbl n hs]
    apply ih
    intro x
    unfold write
    split
    · exact hv
    · exact ht x

theorem epTbl_not_halts : ¬ QHalts epTbl (nvI2.qconf 1) := by
  rintro ⟨n, hn⟩
  exact epTbl_never n _ _ (PInput.tape_lt nvI2_valid) hn

theorem epTbl_decide : decide2Fin epTbl 0 1 2 nvI2 1 = false := by
  have h := decide2Fin_correct epTbl epTbl_rev 0 1 (by decide) epTbl_states 2 epTbl_closed nvI2
    nvI2_valid 1 (Or.inr rfl)
  cases hd : decide2Fin epTbl 0 1 2 nvI2 1 with
  | false => rfl
  | true => exact absurd (h.mp hd) epTbl_not_halts

/-! ### 単調な場合（右単調）で停止する例: 状態 0 で 0 → 右へ状態 1、状態 1 で 1 → 右へ状態 0。
    背景は左が周期 1 の `1`、右が周期 2 の `01`。セル 0 = 0（窓）、セル 1 = 0（右の語 `01` の先頭）で
    状態 1 が 0 を読み、規則が無く停止。 -/

def mpTbl : List Quint := [⟨0, 0, 0, Dir.R, 1⟩, ⟨1, 1, 1, Dir.R, 0⟩]

def nvI3 : PInput := ⟨[0], [1], [0, 1], 0⟩

theorem nvI3_valid : nvI3.Valid 2 := by unfold PInput.Valid; decide

theorem mpTbl_rev : reversible mpTbl = true := by decide

theorem mpTbl_states : ∀ r ∈ mpTbl, r.q = 0 ∨ r.q = 1 := by
  intro r hr; simp [mpTbl] at hr; rcases hr with rfl | rfl <;> simp

theorem mpTbl_closed : QClosed mpTbl 2 := by
  intro r hr _; simp [mpTbl] at hr; rcases hr with rfl | rfl <;> simp

theorem mpTbl_halts : QHalts mpTbl (nvI3.qconf 0) := ⟨2, by rfl⟩

theorem mpTbl_decide : decide2Fin mpTbl 0 1 2 nvI3 0 = true :=
  (decide2Fin_correct mpTbl mpTbl_rev 0 1 (by decide) mpTbl_states 2 mpTbl_closed nvI3
    nvI3_valid 0 (Or.inl rfl)).mpr mpTbl_halts

/-! ### 停止用の状態 qf を持つ表: 状態 0 で 0 を読むと 1 を書いて右へ qf = 2。 -/

def qfTbl : List Quint := [⟨0, 0, 1, Dir.R, 2⟩, ⟨0, 1, 1, Dir.L, 0⟩, ⟨1, 1, 0, Dir.R, 1⟩]

theorem qfTbl_rev : reversible qfTbl = true := by decide
theorem qfTbl_det : deterministic qfTbl = true := by decide

theorem qfTbl_halts : QHalts qfTbl (nvI1.qconf 0) := ⟨2, by rfl⟩

theorem qfTbl_decide : decide2Fin (dropInto 2 qfTbl) 0 1 2 nvI1 0 = true :=
  (decide2Fin_halt_correct qfTbl qfTbl_det qfTbl_rev 0 1 2 (by decide) (by decide) (by decide)
    (by intro r hr; simp [qfTbl] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    (by intro r hr; simp [qfTbl] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    2 (by intro r hr _; simp [qfTbl] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    nvI1 nvI1_valid 0 (Or.inl rfl)).mpr qfTbl_halts

/-! ### 表示 `PInput` の向きを固定する（2026-10-25、検査 gate-u3 の変異 M14 への対処）
    主定理は周期性しか使わないので、左の語をどちら向きに読んでも成り立つ。論文の
    `⋯ wL wL u wR wR ⋯`（左の語は末尾がセル −1、右の語は先頭がセル |u|）との一致を、
    左右非対称の語でセルごとに固定する。 -/

def Iasym : PInput := ⟨[7, 8], [1, 2, 3], [4, 5], 1⟩

example : Iasym.tape (-1) = 3 := by decide
example : Iasym.tape (-2) = 2 := by decide
example : Iasym.tape (-3) = 1 := by decide
example : Iasym.tape (-4) = 3 := by decide
example : Iasym.tape (-5) = 2 := by decide
example : Iasym.tape (-6) = 1 := by decide
example : Iasym.tape 0 = 7 := by decide
example : Iasym.tape 1 = 8 := by decide
example : Iasym.tape 2 = 4 := by decide
example : Iasym.tape 3 = 5 := by decide
example : Iasym.tape 4 = 4 := by decide
example : Iasym.tape 5 = 5 := by decide
example : (Iasym.qconf 0).pos = 1 := rfl

/-! ### 左単調で停止する例（`decide2P` の鏡像の枝）: 状態 0 で 0 → 左へ状態 1、状態 1 で 1 → 左へ状態 0。
    背景は左が周期 2 の `10`（セル −1 = 0）、右が周期 1 の `1`。セル 0 = 0 から左へ 1 歩、
    セル −1 で状態 1 が 0 を読み、規則が無く停止。左の語の向きが逆なら停止しない。 -/

def mpTblL : List Quint := [⟨0, 0, 0, Dir.L, 1⟩, ⟨1, 1, 1, Dir.L, 0⟩]

def nvI3m : PInput := ⟨[0], [1, 0], [1], 0⟩

theorem mpTblL_states : ∀ r ∈ mpTblL, r.q = 0 ∨ r.q = 1 := by
  intro r hr; simp [mpTblL] at hr; rcases hr with rfl | rfl <;> simp

theorem mpTblL_closed : QClosed mpTblL 2 := by
  intro r hr _; simp [mpTblL] at hr; rcases hr with rfl | rfl <;> simp

theorem mpTblL_halts : QHalts mpTblL (nvI3m.qconf 0) := ⟨2, by rfl⟩

theorem mpTblL_decide : decide2Fin mpTblL 0 1 2 nvI3m 0 = true :=
  (decide2Fin_correct mpTblL (by decide) 0 1 (by decide) mpTblL_states 2 mpTblL_closed nvI3m
    (by unfold PInput.Valid; decide) 0 (Or.inl rfl)).mpr mpTblL_halts

end URTM.TwoState
