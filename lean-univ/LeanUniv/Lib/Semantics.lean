/-
  **ライブラリ L1: 実行の意味論**（`docs/LIBRARY_ROADMAP.md` の L1）。

  `LeanUniv/Spec.lean` の定義（Morita 2017 の Def. 5.4・5.5）だけを使い、どの表にも当てはまる一般の補題を集める。

  * Def. 5.4 の決定性と可逆性は五つ組の対についての構文上の条件である。これが配置の上の 1 歩についての
    性質と同値であることを示す。決定性は 1 歩が関数的であること（`deterministic_iff_step_functional`）、
    可逆性は 1 歩が単射であること（`reversible_iff_step_injective`）。可逆性の側は決定性を仮定しない。
  * 可逆な表では `n` 歩の関係も単射で（`nrel_injective`）、前の配置を持たない配置から出発すると、
    同じ配置に異なる歩数で着くことは無い（`no_revisit`）。
  * 1 歩で有限性と `IsIDOf T` が保たれる。有限な配置はヘッドの位置に符号を持ち（`exists_code_of_finite`）、
    有限な配置から着いた停止配置も符号を持つ（`haltsAt_exists_code`）。
  * 末尾の `Examples` で、決定的かつ可逆な表、決定的で可逆でない表（同じ配置に入る二つの配置を明示する）、
    決定的でない表を示し、定義が空虚でないことを確かめる。

  既存の定義は変えない。1 歩の関数性は `Agree.step_det`、`n` 歩の関係は `ExactSim.lean` の `NRel` を使う。
-/
import LeanUniv.Strict
import LeanUniv.ExactSim
import LeanUniv.Agree
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.GetD

namespace URTM.Lib
open URTM URTM.Spec Relation
open URTM.Univ (NRel)

/-! ### 基本 -/

/-- 配置の等しさは 3 つの成分の等しさ。 -/
theorem id_ext {c d : ID} (h₁ : c.st = d.st) (h₂ : c.pos = d.pos) (h₃ : c.tape = d.tape) : c = d := by
  cases c; cases d; cases h₁; cases h₂; cases h₃; rfl

/-- 向きの変位は単射。 -/
theorem shift_injective : Function.Injective shift := by
  intro d e h
  cases d <;> cases e <;> first | rfl | (exfalso; simp [shift] at h)

/-- 表の五つ組を当てると 1 歩になる。 -/
theorem step_of_mem {T : List Quint} {r : Quint} {c : ID} (hr : r ∈ T) (ha : Applicable r c) :
    Step T c (apply r c) :=
  ⟨r, hr, ha, rfl⟩

/-- 停止配置は 1 歩も進めない配置。 -/
theorem halted_iff_not_step {T : List Quint} {c : ID} : Halted T c ↔ ∀ c', ¬ Step T c c' := by
  constructor
  · exact fun h _ => URTM.Univ.Agree.not_step_of_halted h
  · intro h r hr ha
    exact h _ ⟨r, hr, ha, rfl⟩

theorem mem_states_p {T : List Quint} {r : Quint} (hr : r ∈ T) : r.p ∈ states T :=
  List.mem_flatMap.2 ⟨r, hr, by simp⟩

theorem mem_states_q {T : List Quint} {r : Quint} (hr : r ∈ T) : r.q ∈ states T :=
  List.mem_flatMap.2 ⟨r, hr, by simp⟩

theorem mem_symbols_s {T : List Quint} {r : Quint} (hr : r ∈ T) : r.s ∈ symbols T :=
  List.mem_flatMap.2 ⟨r, hr, by simp⟩

theorem mem_symbols_t {T : List Quint} {r : Quint} (hr : r ∈ T) : r.t ∈ symbols T :=
  List.mem_flatMap.2 ⟨r, hr, by simp⟩

/-! ### 決定性 = 1 歩が関数的 -/

/-- **決定性の意味論的な特徴づけ**: Def. 5.4 の決定性は、どの配置からの 1 歩も高々 1 通りであることと同値。 -/
theorem deterministic_iff_step_functional {T : List Quint} :
    Deterministic T ↔ ∀ c c₁ c₂, Step T c c₁ → Step T c c₂ → c₁ = c₂ := by
  constructor
  · intro hdet c c₁ c₂ h₁ h₂
    exact URTM.Univ.Agree.step_det hdet h₁ h₂
  · intro hf r₁ hr₁ r₂ hr₂ hp hs
    let c : ID := ⟨r₁.p, 0, fun _ => r₁.s⟩
    have h := hf c _ _ (step_of_mem hr₁ ⟨rfl, rfl⟩) (step_of_mem hr₂ ⟨hp.symm, hs.symm⟩)
    have hq : r₁.q = r₂.q := congrArg ID.st h
    have hd : r₁.d = r₂.d := shift_injective (by simpa [apply, c] using congrArg ID.pos h)
    have ht : r₁.t = r₂.t := by simpa [apply, c] using congrFun (congrArg ID.tape h) 0
    cases r₁; cases r₂
    simp only [Quint.mk.injEq]
    exact ⟨hp, hs, ht, hd, hq⟩

/-! ### 可逆性 = 1 歩が単射 -/

/-- 可逆な表では、同じ配置に 1 歩で入る配置は一つしかない。決定性は要らない。 -/
theorem step_injective_of_reversible {T : List Quint} (hrev : Reversible T) {c₁ c₂ c' : ID}
    (h₁ : Step T c₁ c') (h₂ : Step T c₂ c') : c₁ = c₂ := by
  obtain ⟨r₁, hr₁, ⟨hp₁, hs₁⟩, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, ⟨hp₂, hs₂⟩, h⟩ := h₂
  have hq : r₁.q = r₂.q := congrArg ID.st h
  have hpos : c₁.pos + shift r₁.d = c₂.pos + shift r₂.d := congrArg ID.pos h
  have htape : Function.update c₁.tape c₁.pos r₁.t = Function.update c₂.tape c₂.pos r₂.t :=
    congrArg ID.tape h
  by_cases hr : r₁ = r₂
  · subst hr
    have hp : c₁.pos = c₂.pos := by simpa using hpos
    refine id_ext (hp₁.symm.trans hp₂) hp (funext fun x => ?_)
    by_cases hx : x = c₁.pos
    · subst hx
      rw [← hs₁, hp, ← hs₂]
    · have hx₂ : x ≠ c₂.pos := hp ▸ hx
      have := congrFun htape x
      rwa [Function.update_of_ne hx, Function.update_of_ne hx₂] at this
  · obtain ⟨hd, ht⟩ := hrev r₁ hr₁ r₂ hr₂ hr hq
    have hp : c₁.pos = c₂.pos := by rw [hd] at hpos; simpa using hpos
    have := congrFun htape c₁.pos
    rw [Function.update_self, hp, Function.update_self] at this
    exact absurd this ht

/-- 1 歩が単射なら、表は可逆。条件を破る二つの五つ組から、同じ配置に入る二つの異なる配置を作る。 -/
theorem reversible_of_step_injective {T : List Quint}
    (hinj : ∀ c₁ c₂ c', Step T c₁ c' → Step T c₂ c' → c₁ = c₂) : Reversible T := by
  intro r₁ hr₁ r₂ hr₂ hne hq
  by_contra hcon
  have key : r₁.d = r₂.d → r₁.t = r₂.t := fun hd => by
    by_contra ht; exact hcon ⟨hd, ht⟩
  -- 二つ目の配置のヘッドの位置。二つの配置は同じ位置 `shift r₁.d` へ動く。
  set x₂ : ℤ := shift r₁.d - shift r₂.d with hx₂def
  have hx₂ : x₂ = 0 → r₁.d = r₂.d := fun h0 => shift_injective (by omega)
  -- 行き先の配置のテープ: 位置 0 に r₁.t、位置 x₂ に r₂.t（x₂ = 0 のときは r₁.t = r₂.t）。
  let h : ℤ → ℕ := Function.update (Function.update (fun _ => 0) x₂ r₂.t) 0 r₁.t
  have h0 : h 0 = r₁.t := by simp [h]
  have hx : h x₂ = r₂.t := by
    by_cases hz : x₂ = 0
    · rw [hz, h0]; exact key (hx₂ hz)
    · simp [h, hz]
  let c' : ID := ⟨r₁.q, shift r₁.d, h⟩
  let c₁ : ID := ⟨r₁.p, 0, Function.update h 0 r₁.s⟩
  let c₂ : ID := ⟨r₂.p, x₂, Function.update h x₂ r₂.s⟩
  have e₁ : apply r₁ c₁ = c' := by
    refine id_ext rfl (by simp [apply, c₁, c']) ?_
    simp only [apply, c₁, c', Function.update_idem]
    exact Function.update_eq_self_iff.2 h0.symm
  have e₂ : apply r₂ c₂ = c' := by
    refine id_ext hq.symm (by simp [apply, c₂, c', x₂]) ?_
    simp only [apply, c₂, c', Function.update_idem]
    exact Function.update_eq_self_iff.2 hx.symm
  have s₁ : Step T c₁ c' := e₁ ▸ step_of_mem hr₁ ⟨rfl, by simp [c₁]⟩
  have s₂ : Step T c₂ c' := e₂ ▸ step_of_mem hr₂ ⟨rfl, by simp [c₂]⟩
  have heq := hinj c₁ c₂ c' s₁ s₂
  have hpos : (0 : ℤ) = x₂ := congrArg ID.pos heq
  have hd := hx₂ hpos.symm
  have ht := key hd
  have hp : r₁.p = r₂.p := congrArg ID.st heq
  have hs : r₁.s = r₂.s := by
    have := congrFun (congrArg ID.tape heq) 0
    simpa [c₁, c₂, ← hpos] using this
  apply hne
  cases r₁; cases r₂
  simp only [Quint.mk.injEq]
  exact ⟨hp, hs, ht, hd, hq⟩

/-- **可逆性の意味論的な特徴づけ**: Def. 5.4 の可逆性は、1 歩が単射であること（どの配置にも 1 歩で入る
    配置は高々一つ）と同値。決定性は仮定しない。 -/
theorem reversible_iff_step_injective {T : List Quint} :
    Reversible T ↔ ∀ c₁ c₂ c', Step T c₁ c' → Step T c₂ c' → c₁ = c₂ :=
  ⟨fun h _ _ _ h₁ h₂ => step_injective_of_reversible h h₁ h₂, reversible_of_step_injective⟩

/-! ### `n` 歩 -/

/-- `a + b` 歩は `a` 歩と `b` 歩に分かれる。 -/
theorem nrel_add {X : Type*} {r : X → X → Prop} :
    ∀ (a b : ℕ) {u v : X}, NRel r (a + b) u v ↔ ∃ w, NRel r a u w ∧ NRel r b w v
  | 0, b, u, v => by
    rw [Nat.zero_add]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨w, hw, h⟩ => hw ▸ h⟩
  | a + 1, b, u, v => by
    rw [Nat.add_right_comm]
    constructor
    · rintro ⟨c, hc, h⟩
      obtain ⟨w, hw, hwv⟩ := (nrel_add a b).1 h
      exact ⟨w, ⟨c, hc, hw⟩, hwv⟩
    · rintro ⟨w, ⟨c, hc, hw⟩, hwv⟩
      exact ⟨c, hc, (nrel_add a b).2 ⟨w, hw, hwv⟩⟩

/-- `n` 歩の関係は到達の関係に含まれる。 -/
theorem nrel_to_reflTransGen {X : Type*} {r : X → X → Prop} :
    ∀ {n : ℕ} {a b : X}, NRel r n a b → ReflTransGen r a b
  | 0, _, _, h => h ▸ ReflTransGen.refl
  | _ + 1, _, _, ⟨_, hc, h⟩ => ReflTransGen.head hc (nrel_to_reflTransGen h)

/-- 到達の関係は、ある歩数の `n` 歩の関係。 -/
theorem reflTransGen_iff_exists_nrel {X : Type*} {r : X → X → Prop} {a b : X} :
    ReflTransGen r a b ↔ ∃ n, NRel r n a b :=
  ⟨URTM.Univ.NRel.of_reflTransGen, fun ⟨_, h⟩ => nrel_to_reflTransGen h⟩

/-- 決定的な表では `n` 歩の行き先は一つ。 -/
theorem nrel_functional {T : List Quint} (hdet : Deterministic T) :
    ∀ {n : ℕ} {c c₁ c₂ : ID}, NRel (Step T) n c c₁ → NRel (Step T) n c c₂ → c₁ = c₂
  | 0, _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | _ + 1, _, _, _, ⟨_, s₁, h₁⟩, ⟨_, s₂, h₂⟩ => by
    have := URTM.Univ.Agree.step_det hdet s₁ s₂
    subst this
    exact nrel_functional hdet h₁ h₂

/-- 可逆な表では `n` 歩の関係も単射。 -/
theorem nrel_injective {T : List Quint} (hrev : Reversible T) :
    ∀ {n : ℕ} {c₁ c₂ c' : ID}, NRel (Step T) n c₁ c' → NRel (Step T) n c₂ c' → c₁ = c₂
  | 0, _, _, _, h₁, h₂ => h₁.trans h₂.symm
  | _ + 1, _, _, _, ⟨_, s₁, h₁⟩, ⟨_, s₂, h₂⟩ => by
    have := nrel_injective hrev h₁ h₂
    subst this
    exact step_injective_of_reversible hrev s₁ s₂

/-- **再訪の不在**: 可逆な表で、前の配置を持たない配置 `c₀` から出発すると、同じ配置 `x` に異なる歩数で
    着くことは無い。特に、走行は同じ配置を二度通らない。決定性は要らない。 -/
theorem no_revisit {T : List Quint} (hrev : Reversible T) {c₀ : ID} (hc₀ : ∀ c, ¬ Step T c c₀)
    {i j : ℕ} {x : ID} (hi : NRel (Step T) i c₀ x) (hj : NRel (Step T) j c₀ x) : i = j := by
  -- `i < j` なら、`j` 歩の走行の先頭 `j - i` 歩で `c₀` に戻ることになり、`c₀` に前の配置ができる。
  have key : ∀ {i j : ℕ}, i < j → NRel (Step T) i c₀ x → NRel (Step T) j c₀ x → False := by
    intro i j hij hi hj
    obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    obtain ⟨y, hy, hyx⟩ := (nrel_add (k + 1) i).1 hj
    have hyc : y = c₀ := nrel_injective hrev hyx hi
    subst hyc
    obtain ⟨z, -, ⟨w, hw, hwc⟩⟩ := (nrel_add k 1).1 hy
    exact hc₀ z (hwc ▸ hw)
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

/-! ### 不変量: 有限性と `IsIDOf` -/

/-- 1 歩で有限性は保たれる。 -/
theorem step_finite {T : List Quint} {c c' : ID} (h : Step T c c') (hc : c.Finite) : c'.Finite := by
  obtain ⟨r, -, -, rfl⟩ := h
  refine (hc.union (Set.finite_singleton c.pos)).subset fun x hx => ?_
  by_cases hxp : x = c.pos
  · exact Or.inr hxp
  · left
    simpa [apply, Function.update_of_ne hxp] using hx

theorem reflTransGen_finite {T : List Quint} {c c' : ID} (h : ReflTransGen (Step T) c c')
    (hc : c.Finite) : c'.Finite := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact step_finite hs ih

/-- 1 歩で `IsIDOf T` は保たれる（状態は表の状態、テープの記号は空白か表の記号のまま）。 -/
theorem isIDOf_step {T : List Quint} {c c' : ID} (hc : IsIDOf T c) (h : Step T c c') :
    IsIDOf T c' := by
  obtain ⟨hfin, -, hsym⟩ := hc
  have hfin' := step_finite h hfin
  obtain ⟨r, hr, -, rfl⟩ := h
  refine ⟨hfin', mem_states_q hr, fun x => ?_⟩
  by_cases hx : x = c.pos
  · subst hx
    right
    simpa [apply] using mem_symbols_t hr
  · simpa [apply, Function.update_of_ne hx] using hsym x

theorem isIDOf_reflTransGen {T : List Quint} {c c' : ID} (hc : IsIDOf T c)
    (h : ReflTransGen (Step T) c c') : IsIDOf T c' := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact isIDOf_step ih hs

/-! ### 符号 -/

/-- 符号から作った配置は有限。`KToSpec.toID_finite` と同じ文だが、`KToSpec` は記録点の証明の重い依存を
    引くので、軽い層に置くためここで証明し直す。 -/
theorem toID_finite (p : ℤ) (z : Code) : (toID p z).Finite := by
  refine (Set.finite_Icc (p - z.2.1.length) (p + z.2.2.length)).subset fun x hx => ?_
  simp only [Set.mem_setOf_eq, toID] at hx
  simp only [Set.mem_Icc]
  split_ifs at hx with hpx
  · have hlt : (x - p).toNat < z.2.2.length := by
      by_contra hge
      exact hx (List.getD_eq_default _ _ (by omega))
    omega
  · have hlt : (p - 1 - x).toNat < z.2.1.length := by
      by_contra hge
      exact hx (List.getD_eq_default _ _ (by omega))
    omega

/-- **有限な配置は、ヘッドの位置に符号を持つ**。 -/
theorem exists_code_of_finite {c : ID} (hc : c.Finite) : ∃ z, toID c.pos z = c := by
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove hc
  obtain ⟨A, hA⟩ := Set.Finite.bddBelow hc
  -- 右の列はヘッドから `B` まで、左の列はヘッドの 1 つ左から `A` まで。
  let R := (B - c.pos + 1).toNat
  let L := (c.pos - A).toNat
  let right := (List.range R).map fun i : ℕ => c.tape (c.pos + i)
  let left := (List.range L).map fun i : ℕ => c.tape (c.pos - 1 - i)
  refine ⟨(c.st, left, right), id_ext rfl rfl (funext fun x => ?_)⟩
  simp only [toID]
  split_ifs with hpx
  · by_cases hi : (x - c.pos).toNat < R
    · simp [right, List.getD_eq_getElem?_getD, hi]
      congr 1
      omega
    · rw [List.getD_eq_default _ _ (by simpa [right] using Nat.le_of_not_lt hi)]
      by_contra hne
      have := hB (show x ∈ {x | c.tape x ≠ 0} from Ne.symm hne)
      omega
  · by_cases hi : (c.pos - 1 - x).toNat < L
    · simp [left, List.getD_eq_getElem?_getD, hi]
      congr 1
      omega
    · rw [List.getD_eq_default _ _ (by simpa [left] using Nat.le_of_not_lt hi)]
      by_contra hne
      have := hA (show x ∈ {x | c.tape x ≠ 0} from Ne.symm hne)
      omega

/-- 有限な配置から着いた停止配置は、その位置に符号を持つ。 -/
theorem haltsAt_exists_code {T : List Quint} {p : ℤ} {z : Code} {γ : ID}
    (h : HaltsAt T (toID p z) γ) : ∃ g, toID γ.pos g = γ :=
  exists_code_of_finite (reflTransGen_finite h.1 (toID_finite p z))

/-! ### 具体例（定義が空虚でないことの確認） -/

namespace Examples

/-- 決定的かつ可逆: 0 と 1 を入れ替えながら右へ進む 1 状態の表。 -/
def flip : List Quint := [⟨0, 0, 1, .R, 0⟩, ⟨0, 1, 0, .R, 0⟩]

theorem flip_det : Deterministic flip := by unfold Deterministic; decide
theorem flip_rev : Reversible flip := by unfold Reversible; decide

/-- 決定的だが可逆でない: 0 を読んでも 1 を読んでも 1 を書いて右へ進む。 -/
def erase : List Quint := [⟨0, 0, 1, .R, 0⟩, ⟨0, 1, 1, .R, 0⟩]

theorem erase_det : Deterministic erase := by unfold Deterministic; decide
theorem erase_not_rev : ¬ Reversible erase := by unfold Reversible; decide

/-- `erase` では、テープの位置 0 だけが違う二つの配置が、1 歩で同じ配置に入る。 -/
theorem erase_collision :
    ∃ c₁ c₂ c', c₁ ≠ c₂ ∧ Step erase c₁ c' ∧ Step erase c₂ c' := by
  let c₁ : ID := ⟨0, 0, fun _ => 0⟩
  let c₂ : ID := ⟨0, 0, Function.update (fun _ => 0) 0 1⟩
  refine ⟨c₁, c₂, apply ⟨0, 0, 1, .R, 0⟩ c₁, fun h => ?_, step_of_mem (by simp [erase]) ⟨rfl, rfl⟩, ?_⟩
  · have := congrFun (congrArg ID.tape h) 0
    simp [c₁, c₂] at this
  · have e : apply ⟨0, 1, 1, .R, 0⟩ c₂ = apply ⟨0, 0, 1, .R, 0⟩ c₁ := by
      refine id_ext rfl rfl ?_
      simp [apply, c₁, c₂]
    exact e ▸ step_of_mem (by simp [erase]) ⟨rfl, by simp [c₂]⟩

/-- 決定的でない: 状態 0 で 0 を読む五つ組が 2 本ある。 -/
def fork : List Quint := [⟨0, 0, 1, .R, 0⟩, ⟨0, 0, 0, .L, 0⟩]

theorem fork_not_det : ¬ Deterministic fork := by unfold Deterministic; decide

/-- 特徴づけの確認: `erase` の 1 歩は単射でない（`reversible_iff_step_injective` の右辺が偽になる例）。 -/
theorem erase_not_injective :
    ¬ ∀ c₁ c₂ c', Step erase c₁ c' → Step erase c₂ c' → c₁ = c₂ :=
  fun h => erase_not_rev (reversible_iff_step_injective.2 h)

end Examples

end URTM.Lib
