/-
  **論文（legacy/small-urtm/paper）の系 13（cor:weak）**: 停止で計算の終わりを定める弱万能性
  （周期の背景）を持つ 2 状態 RTM は無い。

  論文の紙の証明は 2 行（「符号化 c(i, α) を計算して U を H 歩回せば停止問題が決まる」）。
  ここではそれを `Morita.lean` の有限配置の版（`no_two_state_URTM_Morita`）と同じ道筋で示す:
    * §1 `decide2P_true_bound`・`bounded_halting_fin` : 周期の背景の配置 `PInput` から止まるなら、
      計算できる歩数 `bndP … + 1` 以内に止まっている（本体 `decide2Fin_halt_correct` の場合分けを
      `Bounded.lean` と同じく「その歩数回して止まっているか」の 1 つの形に揃える）。
    * §2 `qrun_none_local` : n 歩の実行が止まるかは、ヘッドの周り [pos - n, pos + n] のテープだけで決まる。
    * §3 `zwin`・`qrun_qconf_zwin` : 周期の背景の配置を、ヘッドの周りの有限の窓（zipper `ZID`）に
      切り出しても、n 歩の停止は変わらない（テープの関数 Int → Nat を有限のリストで置き換える）。
    * §4 `decideFin_primrec`・`halting_computable_fin` : その判定（窓を切り出して `zrun` で上界まで回す）は
      `PInput × ℕ`（表示と状態）上で原始再帰的。`PInput` は (List ℕ)³ × ℕ との同型で `Primcodable`。
    * §5 主定理 `no_two_state_weakly_universal_halting`（列挙 Tₙ 全体）と
      `no_two_state_weakly_universal_halting_single`（停止が決定不能な 1 台の TM）、
      `no_two_state_semiweakly_universal_halting`（左が空白の semi-weak）。
    * §6 仮定が満たせること: 有限 ID は周期語 [0] の表示へ計算可能に埋め込め、停止を保つ（`ofZID_spec`）。
      2 状態 RTM `haltTbl` と停止が決定可能な TM・定数列挙では主定理の条件を満たす符号化がある
      （`weakly_universal_halting_satisfiable`・`weakly_universal_halting_const`）。同値の両辺は
      どちらの真偽値も取る（`ofZID_examples`）。

  符号化 c は入力 (i, α) ごとに周期語 wL・wR と窓 u・ヘッドの位置・状態を自由に選んでよい
  （Neary–Woods の弱万能性は周期語を固定するので、それより広い。広い定義の否定は狭い定義の否定を含む）。
  要求は α ∈ ID(Tᵢ)（`IDOf`）のときだけ: c(i, α) が周期の背景の表示として整っていること（`Shape`）と、
  U が c(i, α) から止まる ⟺ Tᵢ が α から止まる。状態は q₀, q₁ に限らない（それ以外なら 1 歩目で止まる）。
  mathlib の `Computable` を使う。未証明の穴・公理の宣言・kernel 外のネイティブ評価は使わない（依存する公理は propext・Classical.choice・Quot.sound だけ）。
-/
import URTMMeta.Morita
import URTM.TSDPeriodicFinal

namespace URTM.Meta
open URTM URTM.TwoState

/-! ## 1. 有界停止（周期の背景） -/

/-- 3 つの場合の上界の和（周期の背景）。 -/
def bndP (nsym : Nat) (a b : Int) (pL pR : Nat) : Nat :=
  haltBoundP nsym a b pL pR + monoBoundP nsym a b pR + monoBoundP nsym (-b) (-a) pL

/-- `decide2P` が true なら、実際に `bndP` 歩で止まっている（`decide2P_correct` と同じ場合分け）。 -/
theorem decide2P_true_bound (tbl : List Quint) (hrev : reversible tbl = true) (q₀ q₁ : Nat)
    (hne : q₀ ≠ q₁) (hstates : ∀ r ∈ tbl, r.q = q₀ ∨ r.q = q₁) (nsym : Nat)
    (a b : Int) (pL pR : Nat) (c : QConf) (hst : c.st = q₀ ∨ c.st = q₁)
    (h : decide2P tbl q₀ q₁ nsym a b pL pR c = true) :
    qrun tbl (bndP nsym a b pL pR) c = none := by
  unfold decide2P at h
  cases hL : tbl.find? (fun r => r.d == Dir.L) with
  | none =>
    rw [hL] at h
    unfold decideMonoP at h
    have h0 : qrun tbl (monoBoundP nsym a b pR) c = none := by
      cases hr : qrun tbl (monoBoundP nsym a b pR) c with
      | none => rfl
      | some _ => rw [hr] at h; simp at h
    exact qrun_none_mono tbl c _ _ h0 (by unfold bndP; omega)
  | some rl =>
    rw [hL] at h
    have hrl := List.mem_of_find?_eq_some hL
    have hrld : rl.d = Dir.L := by have := List.find?_some hL; simpa using this
    simp only at h
    by_cases hR : tbl.any (fun r => r.d == Dir.R) = true
    · rw [if_pos hR] at h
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
      unfold decideHaltP at h
      have h0 : run2 (ruleOf tbl qL qR) (haltBoundP nsym a b pL pR) (toC2 qL c) = none := by
        cases hr : run2 (ruleOf tbl qL qR) (haltBoundP nsym a b pL pR) (toC2 qL c) with
        | none => rfl
        | some _ => rw [hr] at h; simp at h
      have h1 := (qrun_iff_run2 h3 (haltBoundP nsym a b pL pR) c (hmemLR c.st hst)).mpr h0
      exact qrun_none_mono tbl c _ _ h1 (by unfold bndP; omega)
    · rw [if_neg hR] at h
      unfold decideMonoP at h
      have h0 : qrun (mirT tbl) (monoBoundP nsym (-b) (-a) pL) (mirQ c) = none := by
        cases hr : qrun (mirT tbl) (monoBoundP nsym (-b) (-a) pL) (mirQ c) with
        | none => rfl
        | some _ => rw [hr] at h; simp at h
      rw [qrun_mir] at h0
      have h1 : qrun tbl (monoBoundP nsym (-b) (-a) pL) c = none := by
        cases hr : qrun tbl (monoBoundP nsym (-b) (-a) pL) c with
        | none => rfl
        | some _ => rw [hr] at h0; simp at h0
      exact qrun_none_mono tbl c _ _ h1 (by unfold bndP; omega)

/-- **有界停止（周期の背景、有限の表示から）**: 2 状態 RTM が表示 I・状態 st の配置から止まるなら、
    `bndP … + 1` 歩で止まっている。**始状態は任意**（q₀, q₁ 以外なら 1 歩目で止まる）。 -/
theorem bounded_halting_fin {tbl : List Quint} {q₀ q₁ qf : Nat} (hT : TwoStateRTM tbl q₀ q₁ qf)
    (nsym : Nat) (hcl : QClosed tbl nsym) (I : PInput) (hV : I.Valid nsym) (st : Nat) :
    QHalts tbl (I.qconf st) ↔
      qrun tbl (bndP nsym 0 ((I.u.length : Int) - 1) I.wL.length I.wR.length + 1) (I.qconf st)
        = none := by
  constructor
  · intro hH
    have hno : ∀ r ∈ tbl, r.p ≠ qf := by
      intro r hr e
      rcases hT.src r hr with h | h
      · exact hT.f0 (e ▸ h)
      · exact hT.f1 (e ▸ h)
    by_cases hst : st = q₀ ∨ st = q₁
    · have hd := (decide2Fin_halt_correct tbl hT.det hT.rev q₀ q₁ qf hT.ne hT.f0 hT.f1 hT.dst hno
        nsym hcl I hV st hst).mpr hH
      have hdst : ∀ r ∈ dropInto qf tbl, r.q = q₀ ∨ r.q = q₁ := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
        have : r.q ≠ qf := by simpa using hr2
        rcases hT.dst r hr1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h this
      unfold decide2Fin at hd
      have h0 := decide2P_true_bound (dropInto qf tbl) (allPairs_filter _ _ _ hT.rev) q₀ q₁ hT.ne
        hdst nsym _ _ _ _ (I.qconf st) hst hd
      have hc : (I.qconf st).st ≠ qf := by
        show st ≠ qf
        rcases hst with h | h <;> rw [h]
        · exact fun e => hT.f0 e.symm
        · exact fun e => hT.f1 e.symm
      exact qrun_drop_succ hT.det hno _ (I.qconf st) hc h0
    · -- 始状態から出る規則が無いので 1 歩目で止まる
      have hs : qstep tbl (I.qconf st) = none := by
        unfold qstep
        cases h : find? tbl (I.qconf st).st ((I.qconf st).tape (I.qconf st).pos) with
        | none => rfl
        | some r =>
          obtain ⟨hr, hrp, _⟩ := find?_spec h
          have := hT.src r hr
          rw [hrp] at this
          exact absurd this hst
      exact qrun_succ_none tbl _ hs
  · intro h; exact ⟨_, h⟩

/-! ## 2. 実行の局所性 -/

/-- **n 歩の実行が止まるかは、ヘッドの周り [pos - n, pos + n] のテープだけで決まる。** -/
theorem qrun_none_local (tbl : List Quint) :
    ∀ (n : Nat) (c c' : QConf), c.st = c'.st → c.pos = c'.pos →
      (∀ x, c.pos - (n : Int) ≤ x → x ≤ c.pos + (n : Int) → c.tape x = c'.tape x) →
      (qrun tbl n c = none ↔ qrun tbl n c' = none) := by
  intro n
  induction n with
  | zero => intro c c' _ _ _; simp [qrun]
  | succ n ih =>
    intro c c' hs hp ht
    have hread : c'.tape c'.pos = c.tape c.pos := by
      rw [← hp]; exact (ht c.pos (by omega) (by omega)).symm
    cases hf : find? tbl c.st (c.tape c.pos) with
    | none =>
      have h1 : qstep tbl c = none := by unfold qstep; rw [hf]
      have h2 : qstep tbl c' = none := by unfold qstep; rw [hread, ← hs, hf]
      rw [qrun_succ_none tbl n h1, qrun_succ_none tbl n h2]
    | some r =>
      have h1 : qstep tbl c = some ⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ := by
        unfold qstep; rw [hf]
      have h2 : qstep tbl c' = some ⟨r.q, move r.d c'.pos, write c'.tape c'.pos r.t⟩ := by
        unfold qstep; rw [hread, ← hs, hf]
      rw [qrun_succ_some tbl n h1, qrun_succ_some tbl n h2]
      have hm : c.pos - 1 ≤ move r.d c.pos ∧ move r.d c.pos ≤ c.pos + 1 := by
        unfold move; cases r.d <;> simp <;> omega
      apply ih
      · rfl
      · show move r.d c.pos = move r.d c'.pos; rw [hp]
      · intro x hx1 hx2
        have hx1' : move r.d c.pos - (n : Int) ≤ x := hx1
        have hx2' : x ≤ move r.d c.pos + (n : Int) := hx2
        show write c.tape c.pos r.t x = write c'.tape c'.pos r.t x
        unfold write
        rw [← hp]
        by_cases hx : x = c.pos
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx]; exact ht x (by omega) (by omega)

/-! ## 3. 有限の窓への切り出し -/

theorem lget_eq : ∀ (l : List Nat) (i : Nat), lget l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => by rw [List.getD_cons_succ]; exact lget_eq xs n

/-- セル x ≥ 0 の中身（窓の中は u、窓の右は wR の繰り返し）。 -/
def cellR (I : PInput) (x : Nat) : Nat :=
  if x < I.u.length then I.u.getD x 0
  else I.wR.getD ((x - I.u.length) % I.wR.length) 0

/-- ヘッドから k + 1 個左のセル（位置 hd - 1 - k）の中身。 -/
def cellL (I : PInput) (k : Nat) : Nat :=
  if k < I.hd then cellR I (I.hd - 1 - k)
  else I.wL.getD (I.wL.length - 1 - (k - I.hd) % I.wL.length) 0

theorem tape_nat (I : PInput) (x : Nat) : I.tape (x : Int) = cellR I x := by
  unfold PInput.tape cellR
  rw [if_neg (by omega)]
  by_cases h : x < I.u.length
  · rw [if_pos (by exact_mod_cast h), if_pos h, lget_eq]
    congr 1
  · rw [if_neg (by exact_mod_cast h), if_neg h, lget_eq]
    have e : ((x : Int) - (I.u.length : Int)).toNat = x - I.u.length := by omega
    rw [e]

theorem tape_left (I : PInput) (k : Nat) : I.tape ((I.hd : Int) - 1 - k) = cellL I k := by
  unfold cellL
  by_cases hk : k < I.hd
  · rw [if_pos hk, ← tape_nat]
    congr 1
    omega
  · rw [if_neg hk]
    unfold PInput.tape
    rw [if_pos (by omega), lget_eq]
    have e : (-((I.hd : Int) - 1 - (k : Int)) - 1).toNat = k - I.hd := by omega
    rw [e]

theorem getD_map_range (f : Nat → Nat) (M k : Nat) (h : k < M) :
    ((List.range M).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- **窓の zipper**: 状態 st、ヘッドの左 M セル（近い順）、ヘッドから右 M + 1 セル。 -/
def zwin (I : PInput) (st M : Nat) : ZID :=
  (st, (List.range M).map (cellL I), (List.range (M + 1)).map (fun k => cellR I (I.hd + k)))

/-- 窓の zipper をヘッドの位置に置くと、[hd - M, hd + M] で元のテープと一致する。 -/
theorem realize_zwin (I : PInput) (st M : Nat) (x : Int) (h1 : (I.hd : Int) - M ≤ x)
    (h2 : x ≤ (I.hd : Int) + M) : (realize I.hd (zwin I st M)).tape x = I.tape x := by
  show tapeOf I.hd ((List.range M).map (cellL I))
    ((List.range (M + 1)).map (fun k => cellR I (I.hd + k))) x = I.tape x
  unfold tapeOf
  by_cases hx : (I.hd : Int) ≤ x
  · rw [if_pos hx, getD_map_range _ _ _ (by omega), ← tape_nat]
    congr 1
    omega
  · rw [if_neg hx, getD_map_range _ _ _ (by omega), ← tape_left]
    congr 1
    omega

/-- **n 歩の停止は、幅 n の窓に切り出した zipper の n 歩の停止と同じ。** -/
theorem qrun_qconf_zwin (tbl : List Quint) (I : PInput) (st n : Nat) :
    qrun tbl n (I.qconf st) = none ↔ zrun tbl n (zwin I st n) = none := by
  rw [← qrun_realize tbl n I.hd (zwin I st n)]
  apply qrun_none_local tbl n
  · rfl
  · rfl
  · intro x h1 h2
    exact (realize_zwin I st n x h1 h2).symm

/-! ## 4. 判定関数とその原始再帰性 -/

/-- 表示が周期の背景の配置として整っている: ヘッドは窓の中、周期語は空でない。
    （`PInput.Valid` から記号の上界を除いたもの。記号の上界は `nsymP` で表示から計算する。） -/
def _root_.URTM.TwoState.PInput.Shape (I : PInput) : Prop := I.hd < I.u.length ∧ 1 ≤ I.wL.length ∧ 1 ≤ I.wR.length

/-- 記号数の上界: 表の書く記号と表示の記号のどちらよりも大きい。 -/
def nsymP (tbl : List Quint) (I : PInput) : Nat :=
  max (tmax tbl + 1) (lmax (I.u ++ I.wL ++ I.wR) + 1)

theorem le_lmax_of_mem : ∀ {l : List Nat} {s : Nat}, s ∈ l → s ≤ lmax l
  | a :: l, s, h => by
    simp only [lmax, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · have := le_lmax_of_mem h; unfold lmax at this; omega

theorem _root_.URTM.TwoState.PInput.Shape.valid {I : PInput} (h : I.Shape) (tbl : List Quint) :
    I.Valid (nsymP tbl I) := by
  refine ⟨h.1, h.2.1, h.2.2, fun s hs => ?_⟩
  have := le_lmax_of_mem hs
  unfold nsymP; omega

theorem qclosed_nsymP (tbl : List Quint) (I : PInput) : QClosed tbl (nsymP tbl I) := by
  intro r hr _
  have := t_le_tmax hr
  unfold nsymP; omega

/-- `bndP nsym 0 (|u| - 1) |wL| |wR|` を自然数だけで書いたもの。 -/
def bndPN (nsym lu lL lR : Nat) : Nat :=
  csize nsym (lu + lL + lR + (csize nsym (lu + lL + lR) * (2 * nsym + 3) + 1) * (lL + lR))
    + csize nsym (lu + 2 * lR) + csize nsym (lu + 2 * lL)

theorem bndP_eq (nsym lu lL lR : Nat) :
    bndP nsym 0 ((lu : Int) - 1) lL lR = bndPN nsym lu lL lR := by
  unfold bndP bndPN haltBoundP entBoundP wmaxP winW monoBoundP
  have h1 : ((lu : Int) - 1 - 0 + 1).toNat = lu := by omega
  have h2 : (-(0 : Int) - -((lu : Int) - 1) + 1).toNat = lu := by omega
  rw [h1, h2]

/-- 判定に回す歩数（表と表示から計算できる）。 -/
def boundFin (tbl : List Quint) (I : PInput) : Nat :=
  bndPN (nsymP tbl I) I.u.length I.wL.length I.wR.length + 1

/-- **判定関数**: 幅 `boundFin` の窓に切り出し、zipper で `boundFin` 歩回して止まっているか。 -/
def decideFin (tbl : List Quint) (p : PInput × Nat) : Bool :=
  (zrun tbl (boundFin tbl p.1) (zwin p.1 p.2 (boundFin tbl p.1))).isNone

theorem decideFin_correct {tbl : List Quint} {q₀ q₁ qf : Nat} (hT : TwoStateRTM tbl q₀ q₁ qf)
    (I : PInput) (hS : I.Shape) (st : Nat) :
    QHalts tbl (I.qconf st) ↔ decideFin tbl (I, st) = true := by
  rw [bounded_halting_fin hT (nsymP tbl I) (qclosed_nsymP tbl I) I (hS.valid tbl) st, bndP_eq]
  rw [qrun_qconf_zwin]
  unfold decideFin boundFin
  simp only
  cases zrun tbl (bndPN (nsymP tbl I) I.u.length I.wL.length I.wR.length + 1)
    (zwin I st (bndPN (nsymP tbl I) I.u.length I.wL.length I.wR.length + 1)) <;> simp

/-- `PInput` を (u, wL, wR, hd) と同一視する。 -/
def PInput.equiv : PInput ≃ List ℕ × List ℕ × List ℕ × ℕ where
  toFun I := (I.u, I.wL, I.wR, I.hd)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PInput := Primcodable.ofEquiv _ PInput.equiv

theorem PInput.equiv_primrec : Primrec PInput.equiv := Primrec.of_equiv

theorem PInput.u_primrec : Primrec PInput.u :=
  (Primrec.fst.comp PInput.equiv_primrec).of_eq fun _ => rfl

theorem PInput.wL_primrec : Primrec PInput.wL :=
  (Primrec.fst.comp (Primrec.snd.comp PInput.equiv_primrec)).of_eq fun _ => rfl

theorem PInput.wR_primrec : Primrec PInput.wR :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp PInput.equiv_primrec))).of_eq fun _ => rfl

theorem PInput.hd_primrec : Primrec PInput.hd :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp PInput.equiv_primrec))).of_eq fun _ => rfl

theorem cellR_primrec : Primrec₂ cellR := by
  have I := (Primrec.fst : Primrec fun p : PInput × ℕ => p.1)
  have x := (Primrec.snd : Primrec fun p : PInput × ℕ => p.2)
  have u := PInput.u_primrec.comp I
  have wR := PInput.wR_primrec.comp I
  have lu := Primrec.list_length.comp u
  have h := Primrec.ite (Primrec.nat_lt.comp x lu) ((Primrec.list_getD 0).comp u x)
    ((Primrec.list_getD 0).comp wR
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp x lu) (Primrec.list_length.comp wR)))
  exact h.of_eq fun p => rfl

theorem cellL_primrec : Primrec₂ cellL := by
  have I := (Primrec.fst : Primrec fun p : PInput × ℕ => p.1)
  have k := (Primrec.snd : Primrec fun p : PInput × ℕ => p.2)
  have hd := PInput.hd_primrec.comp I
  have wL := PInput.wL_primrec.comp I
  have lL := Primrec.list_length.comp wL
  have h := Primrec.ite (Primrec.nat_lt.comp k hd)
    (cellR_primrec.comp I (Primrec.nat_sub.comp (Primrec.nat_sub.comp hd (Primrec.const 1)) k))
    ((Primrec.list_getD 0).comp wL
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp lL (Primrec.const 1))
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp k hd) lL)))
  exact h.of_eq fun p => rfl

theorem bndPN_primrec {α : Type*} [Primcodable α] {n u l r : α → ℕ} (hn : Primrec n)
    (hu : Primrec u) (hl : Primrec l) (hr : Primrec r) :
    Primrec fun a => bndPN (n a) (u a) (l a) (r a) := by
  have add := Primrec.nat_add
  have mul := Primrec.nat_mul
  have c := fun {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) => csize_primrec.comp hf hg
  have W := add.comp (add.comp hu hl) hr
  have E := add.comp (mul.comp (c hn W) (add.comp (mul.comp (Primrec.const 2) hn) (Primrec.const 3)))
    (Primrec.const 1)
  have h := add.comp (add.comp (c hn (add.comp W (mul.comp E (add.comp hl hr))))
    (c hn (add.comp hu (mul.comp (Primrec.const 2) hr))))
    (c hn (add.comp hu (mul.comp (Primrec.const 2) hl)))
  exact h.of_eq fun a => rfl

theorem boundFin_primrec (tbl : List Quint) : Primrec (boundFin tbl) := by
  have u := PInput.u_primrec
  have wL := PInput.wL_primrec
  have wR := PInput.wR_primrec
  have hn : Primrec (nsymP tbl) :=
    Primrec.nat_max.comp (Primrec.const _)
      (Primrec.nat_add.comp (lmax_primrec.comp (Primrec.list_append.comp
        (Primrec.list_append.comp u wL) wR)) (Primrec.const 1))
  exact Primrec.nat_add.comp (bndPN_primrec hn (Primrec.list_length.comp u)
    (Primrec.list_length.comp wL) (Primrec.list_length.comp wR)) (Primrec.const 1)

theorem zwin_primrec {α : Type*} [Primcodable α] {I : α → PInput} {st M : α → ℕ}
    (hI : Primrec I) (hst : Primrec st) (hM : Primrec M) :
    Primrec fun a => zwin (I a) (st a) (M a) := by
  have hL : Primrec fun a => (List.range (M a)).map (cellL (I a)) :=
    Primrec.list_map (Primrec.list_range.comp hM) (cellL_primrec.comp (hI.comp Primrec.fst) Primrec.snd)
  have hR : Primrec fun a => (List.range (M a + 1)).map (fun k => cellR (I a) ((I a).hd + k)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp hM (Primrec.const 1)))
      (cellR_primrec.comp (hI.comp Primrec.fst)
        (Primrec.nat_add.comp (PInput.hd_primrec.comp (hI.comp Primrec.fst)) Primrec.snd))
  exact (Primrec.pair hst (Primrec.pair hL hR)).of_eq fun a => rfl

theorem decideFin_primrec (tbl : List Quint) : Primrec (decideFin tbl) := by
  have hB := (boundFin_primrec tbl).comp (Primrec.fst : Primrec fun p : PInput × ℕ => p.1)
  have hz := zwin_primrec Primrec.fst Primrec.snd hB
  have hr : Primrec fun p : PInput × ℕ => zrun tbl (boundFin tbl p.1) (zwin p.1 p.2 (boundFin tbl p.1)) := by
    have := Primrec.nat_iterate hB (Primrec.option_some.comp hz)
      ((Primrec.option_bind Primrec.snd ((zstep_primrec tbl).comp Primrec.snd).to₂).to₂ :
        Primrec₂ fun (_ : PInput × ℕ) (o : Option ZID) => o.bind (zstep tbl))
    exact this.of_eq fun p => (zrun_eq_iter tbl _ _).symm
  exact (Primrec.not.comp (Primrec.option_isSome.comp hr)).of_eq fun p => by
    unfold decideFin; cases zrun tbl (boundFin tbl p.1) (zwin p.1 p.2 (boundFin tbl p.1)) <;> rfl

/-- **2 状態 RTM の停止は、周期の背景の配置の有限の表示（と状態）の上で計算可能に判定できる。** -/
theorem halting_computable_fin {tbl : List Quint} {q₀ q₁ qf : Nat}
    (hT : TwoStateRTM tbl q₀ q₁ qf) :
    ∃ f : PInput × ℕ → Bool, Computable f ∧
      ∀ (I : PInput) (st : ℕ), I.Shape → (QHalts tbl (I.qconf st) ↔ f (I, st) = true) :=
  ⟨decideFin tbl, (decideFin_primrec tbl).to_comp, fun I st hS => decideFin_correct hT I hS st⟩

/-! ## 5. 主定理（論文の系 13） -/

/-- **系 13（cor:weak）: 停止で計算の終わりを定めるとき、弱万能（周期の背景）な 2 状態 RTM は無い。**
    2 状態 RTM U と、対 (i, α) を周期の背景の配置の有限の表示（`PInput`）と状態へ写す全域の計算可能な
    符号化 c であって、α ∈ ID(Tᵢ) のとき c(i, α) が整った表示で
    「U が c(i, α) から止まる ⟺ i 番目の TM Tᵢ が α から止まる」となるものは無い。
    周期語は入力ごとに選んでよい（Neary–Woods の固定された周期語より広い）。 -/
theorem no_two_state_weakly_universal_halting (U : List Quint) (q₀ q₁ qf : ℕ)
    (hT : TwoStateRTM U q₀ q₁ qf) :
    ¬ ∃ c : ℕ × ZID → PInput × ℕ, Computable c ∧
      ∀ (i : ℕ) (α : ZID), IDOf (tmOf i) α →
        (c (i, α)).1.Shape ∧
          (QHalts U ((c (i, α)).1.qconf (c (i, α)).2) ↔ ZHalts (tmOf i) α) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨f, hf, hfe⟩ := halting_computable_fin hT
  apply tm_halting_undecidable
  refine ⟨fun p => f (c p), hf.comp hc, fun p hp => ?_⟩
  obtain ⟨i, α⟩ := p
  obtain ⟨hS, hiff⟩ := h i α hp
  rw [← hiff]
  exact hfe (c (i, α)).1 (c (i, α)).2 hS

/-- **系 13 の後半（1 台の TM）**: 停止が決定不能なある TM（列挙の番号 n の `tmOf n`）について、
    どの 2 状態 RTM もその停止を周期の背景の上で（計算可能な符号化で）写し取れない。 -/
theorem no_two_state_weakly_universal_halting_single :
    ∃ n : ℕ, ∀ (U : List Quint) (q₀ q₁ qf : ℕ), TwoStateRTM U q₀ q₁ qf →
      ¬ ∃ c : ZID → PInput × ℕ, Computable c ∧
        ∀ α : ZID, IDOf (tmOf n) α →
          (c α).1.Shape ∧ (QHalts U ((c α).1.qconf (c α).2) ↔ ZHalts (tmOf n) α) := by
  refine ⟨tmIndex tblU, fun U q₀ q₁ qf hT => ?_⟩
  rintro ⟨c, hc, h⟩
  rw [tmOf_index] at h
  obtain ⟨f, hf, hfe⟩ := halting_computable_fin hT
  apply tblU_undecidable
  refine ComputablePred.computable_iff.mpr
    ⟨fun x => f (c (zidU x)), hf.comp (hc.comp zidU_primrec.to_comp), ?_⟩
  funext x
  obtain ⟨hS, hiff⟩ := h (zidU x) (IDOf_tblU_zidU x)
  exact propext (hiff.symm.trans (hfe (c (zidU x)).1 (c (zidU x)).2 hS))

/-- **系 13（semi-weak）**: 窓の左が空白（左の周期語が [0]）で右だけが周期の符号化も無い
    （主定理の特別な場合）。 -/
theorem no_two_state_semiweakly_universal_halting (U : List Quint) (q₀ q₁ qf : ℕ)
    (hT : TwoStateRTM U q₀ q₁ qf) :
    ¬ ∃ c : ℕ × ZID → PInput × ℕ, Computable c ∧
      ∀ (i : ℕ) (α : ZID), IDOf (tmOf i) α →
        (c (i, α)).1.wL = [0] ∧ (c (i, α)).1.Shape ∧
          (QHalts U ((c (i, α)).1.qconf (c (i, α)).2) ↔ ZHalts (tmOf i) α) :=
  fun ⟨c, hc, h⟩ => no_two_state_weakly_universal_halting U q₀ q₁ qf hT
    ⟨c, hc, fun i α hα => (h i α hα).2⟩

/-! ## 6. 仮定が満たせること（空虚でないこと） -/

/-- 有限 ID の、左端から k 番目のセル（ヘッドは |L| 番目）。 -/
def cellZ (z : ZID) (k : Nat) : Nat :=
  if z.2.1.length ≤ k then z.2.2.getD (k - z.2.1.length) 0
  else z.2.1.getD (z.2.1.length - 1 - k) 0

/-- **有限 ID を周期の背景の表示へ**: 窓は ID の中身に空白 1 つを足したもの、周期語は両側とも [0]。 -/
def ofZID (z : ZID) : PInput × ℕ :=
  (⟨(List.range (z.2.1.length + z.2.2.length + 1)).map (cellZ z), [0], [0], z.2.1.length⟩, z.1)

theorem lget_zero_list (i : Nat) : lget [0] i = 0 := by cases i <;> rfl

theorem ofZID_shape (z : ZID) : (ofZID z).1.Shape := by
  refine ⟨?_, by simp [ofZID], by simp [ofZID]⟩
  show z.2.1.length < ((List.range (z.2.1.length + z.2.2.length + 1)).map (cellZ z)).length
  rw [List.length_map, List.length_range]; omega

theorem ofZID_tape (z : ZID) (x : Int) :
    (ofZID z).1.tape x = tapeOf (z.2.1.length : Int) z.2.1 z.2.2 x := by
  obtain ⟨st, L, R⟩ := z
  show PInput.tape ⟨(List.range (L.length + R.length + 1)).map (cellZ (st, L, R)), [0], [0],
    L.length⟩ x = tapeOf (L.length : Int) L R x
  unfold PInput.tape tapeOf
  simp only [List.length_map, List.length_range]
  by_cases h0 : x < 0
  · rw [if_pos h0, if_neg (by omega), lget_zero_list]
    exact (getD_len L _ (by omega)).symm
  · rw [if_neg h0]
    by_cases h1 : x < ((L.length + R.length + 1 : Nat) : Int)
    · rw [if_pos h1, lget_eq, getD_map_range _ _ _ (by omega)]
      unfold cellZ
      simp only
      by_cases h2 : (L.length : Int) ≤ x
      · rw [if_pos h2, if_pos (by omega)]
        congr 1
        omega
      · rw [if_neg h2, if_neg (by omega)]
        congr 1
        omega
    · rw [if_neg h1, if_pos (by omega), lget_zero_list]
      exact (getD_len R _ (by omega)).symm

theorem ofZID_halts (U : List Quint) (z : ZID) :
    QHalts U ((ofZID z).1.qconf (ofZID z).2) ↔ ZHalts U z := by
  have key : ∀ n, qrun U n ((ofZID z).1.qconf (ofZID z).2) = none ↔ zrun U n z = none := by
    intro n
    rw [← qrun_realize U n (z.2.1.length : Int) z]
    apply qrun_none_local U n
    · rfl
    · rfl
    · intro x _ _; exact ofZID_tape z x
  exact ⟨fun ⟨n, h⟩ => ⟨n, (key n).mp h⟩, fun ⟨n, h⟩ => ⟨n, (key n).mpr h⟩⟩

theorem cellZ_primrec : Primrec₂ cellZ := by
  have z := (Primrec.fst : Primrec fun p : ZID × ℕ => p.1)
  have k := (Primrec.snd : Primrec fun p : ZID × ℕ => p.2)
  have L := Primrec.fst.comp (Primrec.snd.comp z)
  have R := Primrec.snd.comp (Primrec.snd.comp z)
  have lL := Primrec.list_length.comp L
  have h := Primrec.ite (Primrec.nat_le.comp lL k)
    ((Primrec.list_getD 0).comp R (Primrec.nat_sub.comp k lL))
    ((Primrec.list_getD 0).comp L
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp lL (Primrec.const 1)) k))
  exact h.of_eq fun p => rfl

theorem ofZID_primrec : Primrec ofZID := by
  have L := (Primrec.fst.comp Primrec.snd : Primrec fun z : ZID => z.2.1)
  have R := (Primrec.snd.comp Primrec.snd : Primrec fun z : ZID => z.2.2)
  have hu : Primrec fun z : ZID => (List.range (z.2.1.length + z.2.2.length + 1)).map (cellZ z) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp L) (Primrec.list_length.comp R)) (Primrec.const 1))) cellZ_primrec
  have hI : Primrec fun z : ZID =>
      PInput.equiv.symm ((List.range (z.2.1.length + z.2.2.length + 1)).map (cellZ z),
        [0], [0], z.2.1.length) :=
    (Primrec.of_equiv_symm (e := PInput.equiv)).comp (Primrec.pair hu (Primrec.pair
      (Primrec.const [0]) (Primrec.pair (Primrec.const [0]) (Primrec.list_length.comp L))))
  exact (Primrec.pair hI Primrec.fst).of_eq fun z => rfl

/-- **有限配置は周期の背景（周期語 [0]）の特別な場合**: 有限 ID から表示への計算可能な埋め込みで、
    どの表 U でも停止を保つ。 -/
theorem ofZID_spec (U : List Quint) :
    Computable ofZID ∧ ∀ z, (ofZID z).1.Shape ∧
      (QHalts U ((ofZID z).1.qconf (ofZID z).2) ↔ ZHalts U z) :=
  ⟨ofZID_primrec.to_comp, fun z => ⟨ofZID_shape z, ofZID_halts U z⟩⟩

/-- **仮定が満たせること（1 台）**: 2 状態 RTM `haltTbl` と、停止が決定可能な TM（`haltTbl` 自身）では、
    主定理の中身の条件を満たす計算可能な符号化がある。 -/
theorem weakly_universal_halting_satisfiable :
    TwoStateRTM haltTbl 0 1 2 ∧ ∃ c : ZID → PInput × ℕ, Computable c ∧
      ∀ α : ZID, IDOf haltTbl α →
        (c α).1.Shape ∧ (QHalts haltTbl ((c α).1.qconf (c α).2) ↔ ZHalts haltTbl α) :=
  ⟨haltTbl_two, ofZID, ofZID_primrec.to_comp, fun α _ => ⟨ofZID_shape α, ofZID_halts haltTbl α⟩⟩

/-- **仮定が満たせること（列挙）**: 列挙を停止が決定可能な定数列挙（`haltTbl` だけ）に替えると、
    主定理の条件を満たす符号化がある。非存在は「2 状態」だけでなく列挙 Tₙ の停止の決定不能性から来る。 -/
theorem weakly_universal_halting_const :
    ∃ c : ℕ × ZID → PInput × ℕ, Computable c ∧
      ∀ (i : ℕ) (α : ZID), IDOf ((fun _ => haltTbl) i) α →
        (c (i, α)).1.Shape ∧
          (QHalts haltTbl ((c (i, α)).1.qconf (c (i, α)).2) ↔ ZHalts ((fun _ => haltTbl) i) α) :=
  ⟨fun p => ofZID p.2, ofZID_primrec.to_comp.comp Computable.snd,
    fun _ α _ => ⟨ofZID_shape α, ofZID_halts haltTbl α⟩⟩

/-- 停止する例と停止しない例（2 状態 RTM `haltTbl`・`escTbl`、`ofZID` で周期の背景の表示に写して）。
    主定理の同値の両辺は、どちらの真偽値も取りうる。 -/
theorem ofZID_examples : QHalts haltTbl ((ofZID (0, [], [1])).1.qconf (ofZID (0, [], [1])).2) ∧
    ¬ QHalts escTbl ((ofZID (1, [], [])).1.qconf (ofZID (1, [], [])).2) := by
  refine ⟨(ofZID_halts haltTbl _).mpr ⟨1, by decide⟩, fun ⟨n, hn⟩ => ?_⟩
  refine escTbl_never n 0 (ofZID (1, [], [])).1.tape (fun x _ => ?_) hn
  rw [ofZID_tape]
  unfold tapeOf
  split <;> simp

end URTM.Meta
