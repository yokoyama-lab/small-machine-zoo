/-
  **ライブラリ L6: Mathlib のテープと状態遷移の枠組みとの橋**（`docs/LIBRARY_ROADMAP.md` の L6）。

  zoo の配置（`Spec.ID`。ヘッドの位置と両側無限のテープ `ℤ → ℕ`）と、Mathlib の `Turing.Tape ℕ`（ヘッドの記号と
  左右の `ListBlank`、記号 0 が空白）を結ぶ。対応は**有限な配置**に限る（Mathlib のテープは有限の列を空白で延ばした
  模型で、ヘッドの絶対位置を持たない）。

  * `toID_tape`: 符号 `(q, l, r)` の配置 `toID p (q, l, r)` のテープは、`Tape.mk' (ListBlank.mk l) (ListBlank.mk r)` の
    `nth (x - p)`。
  * `Corr c s`: 配置 `c` と `(状態, テープ)` の対応（状態が等しく、テープはヘッドの位置を 0 にずらして等しい）。
  * `stepFn T`: 表 `T` の 1 歩を `ℕ × Turing.Tape ℕ → Option (ℕ × Turing.Tape ℕ)` の関数として書いたもの
    （最初に当たる五つ組を使う）。`specStep T` は同じ関数を zoo の配置の上で書いたもの。
  * `respects`: `StateTransition.Respects (specStep T) (stepFn T) Corr`（1 歩ずつ並走する）。
  * 決定的な表では `Step T c c' ↔ specStep T c = some c'`（`step_iff_specStep`）なので、
    **`halts_toID_iff`**: `Halts T (toID p (q, l, r)) ↔ (StateTransition.eval (stepFn T) (q, tapeOf l r)).Dom`。
    停止配置も対応する（`haltsAt_corr`）。

  得るもの: (i) zoo の停止の定義が、独立に書かれた Mathlib のテープの模型と一致することの確認、
  (ii) 今後の模倣の証明で Mathlib の `StateTransition.Respects`・`tr_eval` を使えること。
  末尾の `Examples` で、止まる例（`halts_toID_iff` の両辺が真）と止まらない例（両辺が偽）を示す。
-/
import LeanUniv.Lib.Semantics
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Computability.StateTransition

namespace URTM.Lib.MathlibTape
open URTM URTM.Spec URTM.Lib Relation StateTransition

/-! ### テープ -/

/-- 符号の左右の列から作る Mathlib のテープ（ヘッドは右の列の先頭）。 -/
def tapeOf (l r : List ℕ) : Turing.Tape ℕ := Turing.Tape.mk' (Turing.ListBlank.mk l) (Turing.ListBlank.mk r)

theorem tapeOf_nth (l r : List ℕ) (i : ℤ) :
    (tapeOf l r).nth i = if 0 ≤ i then r.getD i.toNat 0 else l.getD (-i - 1).toNat 0 := by
  cases i with
  | ofNat n =>
    simp [tapeOf, Turing.ListBlank.nth_mk, ← List.getD_default_eq_getI]
  | negSucc n =>
    have h1 : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    have h2 : (-Int.negSucc n - 1).toNat = n := by omega
    rw [if_neg h1, h2]
    show (Turing.Tape.mk' (Turing.ListBlank.mk l) (Turing.ListBlank.mk r)).left.nth n = _
    rw [Turing.Tape.mk'_left, Turing.ListBlank.nth_mk, ← List.getD_default_eq_getI]
    rfl

/-- **zoo の符号の配置のテープは、Mathlib のテープをヘッドの位置だけずらしたもの**。 -/
theorem toID_tape (p : ℤ) (z : Code) (x : ℤ) :
    (toID p z).tape x = (tapeOf z.2.1 z.2.2).nth (x - p) := by
  rw [tapeOf_nth]
  simp only [toID]
  by_cases h : p ≤ x
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    congr 2
    omega

/-! ### 対応と 1 歩 -/

/-- 配置 `c` と `(状態, テープ)` の対応。位置 `c.pos` は Mathlib の側では忘れる。 -/
def Corr (c : ID) (s : ℕ × Turing.Tape ℕ) : Prop :=
  c.st = s.1 ∧ ∀ x, c.tape x = s.2.nth (x - c.pos)

theorem corr_toID (p : ℤ) (q : ℕ) (l r : List ℕ) : Corr (toID p (q, l, r)) (q, tapeOf l r) :=
  ⟨rfl, toID_tape p (q, l, r)⟩

/-- 向きを Mathlib のテープの動きに（`Z` は動かない）。 -/
def moveD : Dir → Turing.Tape ℕ → Turing.Tape ℕ
  | .L => Turing.Tape.move .left
  | .Z => id
  | .R => Turing.Tape.move .right

theorem moveD_nth (d : Dir) (τ : Turing.Tape ℕ) (i : ℤ) : (moveD d τ).nth i = τ.nth (i + shift d) := by
  cases d
  · simp [moveD, shift, sub_eq_add_neg]
  · simp [moveD, shift]
  · simp [moveD, shift]

/-- 表の検索（状態 `q` で記号 `s` を読む最初の五つ組）。 -/
def lookup (T : List Quint) (q s : ℕ) : Option Quint := T.find? fun r => r.p == q && r.s == s

theorem lookup_some {T : List Quint} {q s : ℕ} {r : Quint} (h : lookup T q s = some r) :
    r ∈ T ∧ r.p = q ∧ r.s = s := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp⟩

theorem lookup_none {T : List Quint} {q s : ℕ} (h : lookup T q s = none) :
    ∀ r ∈ T, ¬ (r.p = q ∧ r.s = s) := by
  intro r hr hrs
  have := List.find?_eq_none.1 h r hr
  simp [hrs.1, hrs.2] at this

/-- 1 歩の関数（Mathlib のテープの上）。 -/
def stepFn (T : List Quint) (s : ℕ × Turing.Tape ℕ) : Option (ℕ × Turing.Tape ℕ) :=
  (lookup T s.1 s.2.head).map fun r => (r.q, moveD r.d (s.2.write r.t))

/-- 1 歩の関数（zoo の配置の上）。 -/
def specStep (T : List Quint) (c : ID) : Option ID :=
  (lookup T c.st (c.tape c.pos)).map fun r => apply r c

/-- 決定的な表では、1 歩の関係と 1 歩の関数は一致する。 -/
theorem step_iff_specStep {T : List Quint} (hdet : Deterministic T) {c c' : ID} :
    Step T c c' ↔ specStep T c = some c' := by
  constructor
  · rintro ⟨r, hr, ⟨hp, hs⟩, rfl⟩
    cases hl : lookup T c.st (c.tape c.pos) with
    | none => exact absurd ⟨hp, hs⟩ (lookup_none hl r hr)
    | some r' =>
      obtain ⟨hr', hp', hs'⟩ := lookup_some hl
      have : r' = r := hdet r' hr' r hr (hp'.trans hp.symm) (hs'.trans hs.symm)
      simp [specStep, hl, this]
  · intro h
    cases hl : lookup T c.st (c.tape c.pos) with
    | none => simp [specStep, hl] at h
    | some r =>
      obtain ⟨hr, hp, hs⟩ := lookup_some hl
      simp only [specStep, hl, Option.map_some, Option.some.injEq] at h
      exact ⟨r, hr, ⟨hp, hs⟩, h.symm⟩

/-- 停止配置は 1 歩の関数が `none` を返す配置（決定性は要らない）。 -/
theorem halted_iff_specStep {T : List Quint} {c : ID} : Halted T c ↔ specStep T c = none := by
  constructor
  · intro h
    cases hl : lookup T c.st (c.tape c.pos) with
    | none => simp [specStep, hl]
    | some r =>
      obtain ⟨hr, hp, hs⟩ := lookup_some hl
      exact absurd ⟨hp, hs⟩ (h r hr)
  · intro h r hr ha
    cases hl : lookup T c.st (c.tape c.pos) with
    | none => exact lookup_none hl r hr ⟨ha.1, ha.2⟩
    | some r' => simp [specStep, hl] at h

/-- **1 歩ずつの並走**: `Corr` は zoo の 1 歩の関数と Mathlib のテープの 1 歩の関数の間の `Respects`。 -/
theorem respects (T : List Quint) : Respects (specStep T) (stepFn T) Corr := by
  rintro c s ⟨hst, htape⟩
  have hhead : s.2.head = c.tape c.pos := by
    have := htape c.pos
    rw [sub_self] at this
    exact this.symm
  have hs : stepFn T s = (lookup T c.st (c.tape c.pos)).map fun r => (r.q, moveD r.d (s.2.write r.t)) := by
    simp only [stepFn, hst, hhead]
  cases hl : lookup T c.st (c.tape c.pos) with
  | none => simp [specStep, hl, hs]
  | some r =>
    simp only [specStep, hl, Option.map_some]
    refine ⟨(r.q, moveD r.d (s.2.write r.t)), ⟨rfl, fun x => ?_⟩, TransGen.single (by simp [hs, hl])⟩
    simp only [apply, moveD_nth, Turing.Tape.write_nth]
    have hx : x - (c.pos + shift r.d) + shift r.d = x - c.pos := by omega
    rw [hx]
    by_cases h : x = c.pos
    · subst h; simp
    · rw [Function.update_of_ne h, if_neg (sub_ne_zero.2 h), htape x]

/-- 決定的な表では、zoo の停止は 1 歩の関数 `specStep` の `StateTransition.eval` の定義域。 -/
theorem halts_iff_specEval {T : List Quint} (hdet : Deterministic T) (c : ID) :
    Halts T c ↔ (eval (specStep T) c).Dom := by
  have hrel : (fun a b => b ∈ specStep T a) = Step T := by
    funext a b
    exact propext (step_iff_specStep hdet).symm
  rw [Part.dom_iff_mem]
  simp only [mem_eval, Reaches, hrel]
  constructor
  · rintro ⟨b, h, hh⟩
    exact ⟨b, h, halted_iff_specStep.1 hh⟩
  · rintro ⟨b, h, hh⟩
    exact ⟨b, h, halted_iff_specStep.2 hh⟩

/-- **zoo の停止 ⇔ Mathlib のテープの上の 1 歩の関数の `StateTransition.eval` が定義される**（決定的な表）。 -/
theorem halts_toID_iff {T : List Quint} (hdet : Deterministic T) (p : ℤ) (q : ℕ) (l r : List ℕ) :
    Halts T (toID p (q, l, r)) ↔ (eval (stepFn T) (q, tapeOf l r)).Dom :=
  (halts_iff_specEval hdet _).trans (tr_eval_dom (respects T) (corr_toID p q l r)).symm

/-- 停止配置の対応: zoo の停止配置 `γ` には、Mathlib の側の `eval` の値で `Corr γ` を満たすものがある。 -/
theorem haltsAt_corr {T : List Quint} (hdet : Deterministic T) {c γ : ID} {s : ℕ × Turing.Tape ℕ}
    (hc : Corr c s) (h : HaltsAt T c γ) : ∃ s', Corr γ s' ∧ s' ∈ eval (stepFn T) s := by
  have hrel : (fun a b => b ∈ specStep T a) = Step T := by
    funext a b
    exact propext (step_iff_specStep hdet).symm
  have hγ : γ ∈ eval (specStep T) c := by
    rw [mem_eval]
    refine ⟨?_, halted_iff_specStep.1 h.2⟩
    simpa only [Reaches, hrel] using h.1
  exact tr_eval (respects T) hc hγ

/-! ### 具体例（止まる例と止まらない例） -/

namespace Examples

/-- 状態 0 で空白を読むと 1 を書いて右へ動き、状態 1 に入る。状態 1 からの五つ組は無いので、そこで止まる。 -/
def once : List Quint := [⟨0, 0, 1, .R, 1⟩]

theorem once_det : Deterministic once := by unfold Deterministic; decide

/-- `once` は空白のテープから止まる。したがって Mathlib の側の `eval` も定義される。 -/
theorem once_halts : Halts once (toID 0 (0, [], [])) := by
  refine ⟨apply ⟨0, 0, 1, .R, 1⟩ (toID 0 (0, [], [])), ReflTransGen.single
    (step_of_mem (by simp [once]) ⟨rfl, by simp [toID]⟩), fun r hr ha => ?_⟩
  simp only [once, List.mem_singleton] at hr
  subst hr
  exact absurd ha.1 (by simp [apply])

theorem once_eval_dom : (eval (stepFn once) (0, tapeOf [] [])).Dom :=
  (halts_toID_iff once_det 0 0 [] []).1 once_halts

/-- `flip`（L1 の例。0 と 1 を入れ替えながら右へ進む）は空白のテープから止まらない。
    不変量は「状態 0 で、ヘッドから右は空白」。 -/
theorem flip_not_halts : ¬ Halts URTM.Lib.Examples.flip (toID 0 (0, [], [])) := by
  let Inv : ID → Prop := fun c => c.st = 0 ∧ ∀ x, c.pos ≤ x → c.tape x = 0
  have hstep : ∀ c c', Inv c → Step URTM.Lib.Examples.flip c c' → Inv c' := by
    rintro c c' ⟨hst, hr⟩ ⟨r, hr', ⟨hp, hs⟩, rfl⟩
    simp only [URTM.Lib.Examples.flip, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · refine ⟨rfl, fun x hx => ?_⟩
      have hx' : x ≠ c.pos := by simp [apply, shift] at hx; omega
      simp only [apply, Function.update_of_ne hx']
      exact hr x (by simp [apply, shift] at hx; omega)
    · exact absurd (hs.trans (hr c.pos le_rfl)) (by decide)
  have hnot : ∀ c, Inv c → ¬ Halted URTM.Lib.Examples.flip c := fun c ⟨hst, hr⟩ hh =>
    hh ⟨0, 0, 1, .R, 0⟩ (by simp [URTM.Lib.Examples.flip]) ⟨hst.symm, (hr c.pos le_rfl).symm⟩
  rintro ⟨γ, hγ, hh⟩
  have hinv : Inv γ := by
    have h0 : Inv (toID 0 (0, [], [])) := ⟨rfl, fun x _ => by simp [toID]⟩
    clear hh
    induction hγ with
    | refl => exact h0
    | tail _ hs ih => exact hstep _ _ ih hs
  exact hnot γ hinv hh

theorem flip_eval_not_dom : ¬ (eval (stepFn URTM.Lib.Examples.flip) (0, tapeOf [] [])).Dom :=
  fun h => flip_not_halts ((halts_toID_iff URTM.Lib.Examples.flip_det 0 0 [] []).2 h)

end Examples

end URTM.Lib.MathlibTape
