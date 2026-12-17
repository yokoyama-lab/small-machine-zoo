/-
  T31（2026-11-09）: 4 状態 2 記号の下界の地図（docs/LOWER_BOUND_4_2_MAP.md）のつなぎと、部分クラスの系。**手書き**。

  地図は、表 U から「行き先が出発状態でない規則（停止用の疑似状態への出口）」を除いた表 `staySrc U` の字面で
  部分クラスを分ける。ここでは、その分け方で述べた主張が U そのものの主張になるための補題を置く。

    * G_ν  `halts_iff_staySrc` : 決定的な表では `Halts U c ↔ Halts (staySrc U) c`（2 状態の版 `halts_iff_stay` の一般化）
    * G_bin `not_isUTMStrict_of_halting_decidable_on` : `IsIDOf U` の配置の上でだけ停止を判定する計算可能な関数があれば
      `¬ IsUTMStrict U`（`IsUTMStrict` の符号化した入力は `IsIDOf U` を満たす）
    * G_tot `not_halts_of_total`・`no_URTMStrict_total` : 規則がそろい行き先がどれも出発状態の表は、
      出発状態の配置からは止まらない。よって `IsUTMStrict` でない（地図の D）
    * 地図の A `no_UTMStrict_staySrc_one_symbol`、E `no_URTMStrict_staySrc_oneL`・`oneR`

  3 状態の判定器を使う地図の B は `Lower42Three.lean`（重い依存を既定のライブラリに入れないため別のファイル）。
  既存の定理の文は変えない（追加だけ）。
-/
import URTMMeta.Corners
import URTMMeta.Pav73
import URTMMeta.Uniform
import URTMMeta.GeneralTwo

namespace URTM.Spec
open URTM URTM.Meta

/-! ### G_ν: 疑似状態への出口を除いても停止は変わらない -/

theorem mem_staySrc {T : List Quint} {r : Quint} :
    r ∈ staySrc T ↔ r ∈ T ∧ r.q ∈ T.map Quint.p := by
  simp [staySrc]

theorem staySrc_det {T : List Quint} (h : Deterministic T) : Deterministic (staySrc T) := by
  intro r₁ h₁ r₂ h₂ hp hs
  exact h r₁ (mem_staySrc.mp h₁).1 r₂ (mem_staySrc.mp h₂).1 hp hs

theorem staySrc_rev {T : List Quint} (h : Reversible T) : Reversible (staySrc T) := by
  intro r₁ h₁ r₂ h₂ hne hq
  exact h r₁ (mem_staySrc.mp h₁).1 r₂ (mem_staySrc.mp h₂).1 hne hq

theorem staySrc_step {T : List Quint} {c c' : ID} (h : Step (staySrc T) c c') : Step T c c' := by
  obtain ⟨r, hr, ha, he⟩ := h
  exact ⟨r, (mem_staySrc.mp hr).1, ha, he⟩

theorem staySrc_halted_of_halted {T : List Quint} {c : ID} (h : Halted T c) :
    Halted (staySrc T) c := fun r hr => h r (mem_staySrc.mp hr).1

theorem staySrc_step_of_not_halted {T : List Quint} {c c' : ID}
    (hdet : Deterministic T) (hs : Step T c c') (hh : ¬ Halted (staySrc T) c) :
    Step (staySrc T) c c' := by
  classical
  obtain ⟨r, hr, ha, he⟩ := hs
  unfold Halted at hh
  push Not at hh
  obtain ⟨r', hr', ha'⟩ := hh
  change r'.p = c.st ∧ r'.s = c.tape c.pos at ha'
  change r.p = c.st ∧ r.s = c.tape c.pos at ha
  have heq := hdet r' (mem_staySrc.mp hr').1 r hr (ha'.1.trans ha.1.symm) (ha'.2.trans ha.2.symm)
  subst r'
  exact ⟨r, hr', ha, he⟩

/-- `staySrc T` で止まった配置から `T` で 1 歩進むと、その先は `T` でも止まっている
    （当てた規則の行き先は出発状態でないので、そこから出る規則が無い）。 -/
theorem staySrc_terminal_step_halted {T : List Quint} {c c' : ID}
    (hh : Halted (staySrc T) c) (hs : Step T c c') : Halted T c' := by
  obtain ⟨r, hr, ha, rfl⟩ := hs
  have hq : r.q ∉ T.map Quint.p := fun hq => hh r (mem_staySrc.mpr ⟨hr, hq⟩) ha
  intro r' hr' ha'
  simp only [Applicable, apply] at ha'
  exact hq (List.mem_map.mpr ⟨r', hr', ha'.1⟩)

/-- **G_ν**: 決定的な表では、行き先が出発状態でない規則を除いても、どの配置からの停止も変わらない。 -/
theorem halts_iff_staySrc {T : List Quint} (hdet : Deterministic T) (c : ID) :
    Halts T c ↔ Halts (staySrc T) c := by
  classical
  constructor
  · rintro ⟨c', hr, hh⟩
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨c', Relation.ReflTransGen.refl, staySrc_halted_of_halted hh⟩
    | @head a b hs _ ih =>
      by_cases hc : Halted (staySrc T) a
      · exact ⟨a, Relation.ReflTransGen.refl, hc⟩
      · obtain ⟨d, hd, hh'⟩ := ih
        exact ⟨d, Relation.ReflTransGen.head (staySrc_step_of_not_halted hdet hs hc) hd, hh'⟩
  · rintro ⟨c', hr, hh⟩
    have hreach : Relation.ReflTransGen (Step T) c c' := by
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hs _ ih => exact Relation.ReflTransGen.head (staySrc_step hs) ih
    by_cases hhalt : Halted T c'
    · exact ⟨c', hreach, hhalt⟩
    · unfold Halted at hhalt
      push Not at hhalt
      obtain ⟨r, hr', ha⟩ := hhalt
      have hs : Step T c' (apply r c') := ⟨r, hr', ha, rfl⟩
      exact ⟨apply r c', Relation.ReflTransGen.tail hreach hs, staySrc_terminal_step_halted hh hs⟩

/-- 停止の判定可能性は `staySrc` から元の表へ移る。 -/
theorem halting_decidable_of_staySrc {T : List Quint} (hdet : Deterministic T)
    (h : ComputablePred fun x : ℤ × Code => Halts (staySrc T) (toID x.1 x.2)) :
    ComputablePred fun x : ℤ × Code => Halts T (toID x.1 x.2) := by
  have heq : (fun x : ℤ × Code => Halts T (toID x.1 x.2)) =
      (fun x : ℤ × Code => Halts (staySrc T) (toID x.1 x.2)) := by
    funext x
    exact propext (halts_iff_staySrc hdet _)
  rw [heq]
  exact h

/-! ### G_bin: `IsIDOf U` の配置の上だけの判定器 -/

/-- **G_bin**: `IsIDOf U` を満たす配置の上でだけ停止を正しく判定する計算可能な関数があれば、`U` は
    `IsUTMStrict` でない。`IsUTMStrict` は符号化した入力が `IsIDOf U` を満たすことを要求するので、
    停止問題が決定不能な TM `tblU` の停止がその関数で判定できてしまう。 -/
theorem not_isUTMStrict_of_halting_decidable_on {U : List Quint}
    (h : ∃ f : Code → Bool, Computable f ∧
      ∀ z, IsIDOf U (toID 0 z) → (Halts U (toID 0 z) ↔ f z = true)) :
    ¬ IsUTMStrict U := by
  rintro ⟨c, d, hc, -, hU⟩
  obtain ⟨f, hf, hfe⟩ := h
  apply tblU_undecidable
  refine ComputablePred.computable_iff.mpr
    ⟨fun x => f (c (tmIndex tblU, zidU x)), ?_, ?_⟩
  · exact hf.comp (hc.comp (Computable.pair (Computable.const _) zidU_primrec.to_comp))
  · funext x
    apply propext
    have ha : IsIDOf (tm (tmIndex tblU)) (toID 0 (zidU x)) := by
      rw [tm_tmIndex_tblU]; exact isIDOf_of_IDOf (IDOf_tblU_zidU x) 0
    obtain ⟨hid, hh, hn⟩ := hU (tmIndex tblU) (zidU x) ha
    have hiff : Halts tblU (toID 0 (zidU x)) ↔ Halts U (toID 0 (c (tmIndex tblU, zidU x))) := by
      rw [tm_tmIndex_tblU] at hh hn
      constructor
      · rintro ⟨β, hβ⟩
        obtain ⟨γ, hγ, -⟩ := hh β hβ
        exact ⟨γ, hγ⟩
      · intro hU'; by_contra hno; exact hn hno hU'
    rw [← halts_toID_iff tblU_det 0, hiff]
    exact hfe _ hid

/-! ### G_tot と地図の D: 規則がそろった表 -/

section Total
variable {U : List Quint}

/-- 出発状態にいて、テープの記号が空白か表の記号である配置。規則がそろった表の 1 歩で保たれる。 -/
private def TotInv (U : List Quint) (c : ID) : Prop :=
  c.st ∈ U.map Quint.p ∧ ∀ x, c.tape x = 0 ∨ c.tape x ∈ symbols U

private theorem totInv_not_halted
    (htot : ∀ p ∈ U.map Quint.p, ∀ s ∈ 0 :: symbols U, ∃ r ∈ U, r.p = p ∧ r.s = s)
    {c : ID} (hc : TotInv U c) : ¬ Halted U c := by
  intro hh
  have hmem : c.tape c.pos ∈ 0 :: symbols U := by
    rcases hc.2 c.pos with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons_of_mem _ h
  obtain ⟨r, hr, hp, hs⟩ := htot c.st hc.1 (c.tape c.pos) hmem
  exact hh r hr ⟨hp, hs⟩

private theorem totInv_step (hdst : ∀ r ∈ U, r.q ∈ U.map Quint.p)
    {c c' : ID} (hc : TotInv U c) (hs : Step U c c') : TotInv U c' := by
  obtain ⟨r, hr, -, rfl⟩ := hs
  refine ⟨hdst r hr, fun x => ?_⟩
  simp only [apply]
  by_cases hx : x = c.pos
  · subst hx
    rw [Function.update_self]
    exact Or.inr (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)
  · rw [Function.update_of_ne hx]
    exact hc.2 x

/-- **G_tot**: どの出発状態と、空白か表の記号（`0 :: symbols U`）のどの組にも規則があり、どの規則の行き先も出発状態なら、
    出発状態にいてテープの記号が空白か表の記号である配置からは止まらない。決定性も可逆性も使わない。 -/
theorem not_halts_of_total
    (htot : ∀ p ∈ U.map Quint.p, ∀ s ∈ 0 :: symbols U, ∃ r ∈ U, r.p = p ∧ r.s = s)
    (hdst : ∀ r ∈ U, r.q ∈ U.map Quint.p)
    {c : ID} (hst : c.st ∈ U.map Quint.p) (htape : ∀ x, c.tape x = 0 ∨ c.tape x ∈ symbols U) :
    ¬ Halts U c := by
  rintro ⟨c', hr, hh⟩
  have key : ∀ c'', Relation.ReflTransGen (Step U) c c'' → TotInv U c'' := by
    intro c'' h
    induction h with
    | refl => exact ⟨hst, htape⟩
    | tail _ hs ih => exact totInv_step hdst ih hs
  exact totInv_not_halted htot (key c' hr) hh

/-- 表の出発状態の一覧に入っていない状態からは、すぐに止まっている。 -/
theorem halted_of_not_source {c : ID} (h : c.st ∉ U.map Quint.p) : Halted U c := by
  intro r hr ha
  exact h (List.mem_map.mpr ⟨r, hr, ha.1⟩)

/-- 固定した有限の列への所属は計算可能に判定できる（下の判定器の部品）。 -/
private theorem computable_not_mem (L : List ℕ) :
    Computable fun z : Code => !decide (z.1 ∈ L) := by
  have hrel : PrimrecRel fun (l : List ℕ) (b : ℕ) => ∃ a ∈ l, a = b :=
    PrimrecRel.exists_mem_list (Primrec.eq (α := ℕ))
  have hp : PrimrecPred fun z : Code => ∃ a ∈ L, a = z.1 :=
    hrel.comp (Primrec.const L) Primrec.fst
  have hb : Primrec fun z : Code => decide (∃ a ∈ L, a = z.1) := hp.decide
  have hb' : Primrec fun z : Code => !decide (∃ a ∈ L, a = z.1) := Primrec.not.comp hb
  exact hb'.to_comp.of_eq fun z => by simp

/-- **地図の D**: 規則がそろい、行き先がどれも出発状態の表は、`IsUTMStrict` でない。
    `IsIDOf U` の配置は、出発状態にいれば止まらず（`not_halts_of_total`）、そうでなければすぐ止まる。 -/
theorem no_URTMStrict_total
    (htot : ∀ p ∈ U.map Quint.p, ∀ s ∈ 0 :: symbols U, ∃ r ∈ U, r.p = p ∧ r.s = s)
    (hdst : ∀ r ∈ U, r.q ∈ U.map Quint.p) : ¬ IsUTMStrict U := by
  apply not_isUTMStrict_of_halting_decidable_on
  refine ⟨fun z => !decide (z.1 ∈ U.map Quint.p), computable_not_mem _, fun z hz => ?_⟩
  by_cases hs : (toID 0 z).st ∈ U.map Quint.p
  · have hs' : z.1 ∈ U.map Quint.p := hs
    simp only [hs', decide_true, Bool.not_true, Bool.false_eq_true, iff_false]
    exact not_halts_of_total htot hdst hs hz.2.2
  · have hs' : z.1 ∉ U.map Quint.p := hs
    simp only [hs', decide_false, Bool.not_false, iff_true]
    exact ⟨toID 0 z, Relation.ReflTransGen.refl, halted_of_not_source hs⟩

end Total

/-! ### 地図の A と E（`staySrc U` の字面の条件） -/

/-- **地図の A**: 決定的な表で、`staySrc U` が空白しか読み書きしなければ、`U` は万能でない。
    U そのものは σ を疑似状態への出口でだけ使ってよい。 -/
theorem no_UTM_staySrc_one_symbol {U : List Quint} (hdet : Deterministic U)
    (hsym : NSyms (staySrc U) ≤ 1) : ¬ IsUTM U :=
  not_isUTM_of_halting_decidable
    (halting_decidable_of_staySrc hdet (halting_decidable_one_symbol (staySrc_det hdet) hsym))

theorem no_UTMStrict_staySrc_one_symbol {U : List Quint} (hdet : Deterministic U)
    (hsym : NSyms (staySrc U) ≤ 1) : ¬ IsUTMStrict U :=
  fun h => no_UTM_staySrc_one_symbol hdet hsym h.isUTM

/-- **地図の E（左）**: 決定的かつ可逆で、`staySrc U` の左へ動く規則が高々 1 本 ℓ、`staySrc U` の 0 シフトの規則で
    ℓ.p に入るものが無ければ、`U` は万能でない（Pav73 の `halting_decidable_oneL` を `staySrc U` に当てる）。
    U そのものは、疑似状態への出口として左へ動く規則を何本持ってもよい。 -/
theorem no_URTM_staySrc_oneL {U : List Quint} (hdet : Deterministic U) (hrev : Reversible U)
    (hL : ∀ r₁ ∈ staySrc U, ∀ r₂ ∈ staySrc U, r₁.d = .L → r₂.d = .L → r₁ = r₂)
    (hZ : ∀ ℓ ∈ staySrc U, ℓ.d = .L → ∀ r ∈ staySrc U, r.d = .Z → r.q ≠ ℓ.p) : ¬ IsUTM U :=
  not_isUTM_of_halting_decidable (halting_decidable_of_staySrc hdet
    (halting_decidable_oneL (staySrc_det hdet) (staySrc_rev hrev) hL hZ))

/-- **地図の E（右）**。 -/
theorem no_URTM_staySrc_oneR {U : List Quint} (hdet : Deterministic U) (hrev : Reversible U)
    (hR : ∀ r₁ ∈ staySrc U, ∀ r₂ ∈ staySrc U, r₁.d = .R → r₂.d = .R → r₁ = r₂)
    (hZ : ∀ ρ ∈ staySrc U, ρ.d = .R → ∀ r ∈ staySrc U, r.d = .Z → r.q ≠ ρ.p) : ¬ IsUTM U :=
  not_isUTM_of_halting_decidable (halting_decidable_of_staySrc hdet
    (halting_decidable_oneR (staySrc_det hdet) (staySrc_rev hrev) hR hZ))

theorem no_URTMStrict_staySrc_oneL {U : List Quint} (hdet : Deterministic U) (hrev : Reversible U)
    (hL : ∀ r₁ ∈ staySrc U, ∀ r₂ ∈ staySrc U, r₁.d = .L → r₂.d = .L → r₁ = r₂)
    (hZ : ∀ ℓ ∈ staySrc U, ℓ.d = .L → ∀ r ∈ staySrc U, r.d = .Z → r.q ≠ ℓ.p) : ¬ IsUTMStrict U :=
  fun h => no_URTM_staySrc_oneL hdet hrev hL hZ h.isUTM

theorem no_URTMStrict_staySrc_oneR {U : List Quint} (hdet : Deterministic U) (hrev : Reversible U)
    (hR : ∀ r₁ ∈ staySrc U, ∀ r₂ ∈ staySrc U, r₁.d = .R → r₂.d = .R → r₁ = r₂)
    (hZ : ∀ ρ ∈ staySrc U, ρ.d = .R → ∀ r ∈ staySrc U, r.d = .Z → r.q ≠ ρ.p) : ¬ IsUTMStrict U :=
  fun h => no_URTM_staySrc_oneR hdet hrev hR hZ h.isUTM

/-! ### 仮定が空虚でないこと、と既存の定理が直接は当たらないこと

どの例の表 U も、出発状態が 4 つ（`NStates U = 4`）、記号が 2 つ（`NSyms U = 2`）、左へ動く規則と右へ動く規則が
どちらも 2 本以上ある。よって U そのものには、既存の `no_le_two_state_URTMStrict`（出発状態 2 以下）・
`no_one_symbol_UTMStrict`（記号 1 以下）・`no_three_two_URTMStrict_spec`（出発状態 3 以下）・`no_URTM_oneL`・`oneR`
（左か右が高々 1 本）のどれも直接は当たらない。それぞれの数は `decide` で確かめる。 -/

section Examples

/-- 左へ動く規則の本数と右へ動く規則の本数。 -/
private def nDir (U : List Quint) (d : Dir) : ℕ := (U.filter fun r => r.d == d).length

/-- A の例: 内側の規則は空白だけを読み書きし、σ = 1 は疑似状態 10〜13 への出口でだけ使う。 -/
private def exA : List Quint :=
  [⟨0, 0, 0, .R, 1⟩, ⟨1, 0, 0, .R, 2⟩, ⟨2, 0, 0, .R, 3⟩, ⟨3, 0, 0, .R, 0⟩,
   ⟨0, 1, 1, .L, 10⟩, ⟨1, 1, 1, .L, 11⟩, ⟨2, 1, 1, .R, 12⟩, ⟨3, 1, 1, .R, 13⟩]

example : NStates exA = 4 ∧ NSyms exA = 2 ∧ 2 ≤ nDir exA .L ∧ 2 ≤ nDir exA .R := by decide

example : ¬ IsUTMStrict exA := by
  apply no_UTMStrict_staySrc_one_symbol
  · simp [exA, Deterministic]
  · decide

/-- E の例: 内側の左の規則は (3,0) の 1 本だけで、0 シフトの規則は無い。左右の出口が 2 本ずつある。 -/
private def exE : List Quint :=
  [⟨0, 0, 1, .R, 1⟩, ⟨1, 0, 1, .R, 2⟩, ⟨2, 0, 1, .R, 3⟩, ⟨3, 0, 1, .L, 0⟩,
   ⟨0, 1, 0, .L, 9⟩, ⟨1, 1, 0, .L, 10⟩, ⟨2, 1, 0, .R, 11⟩, ⟨3, 1, 0, .R, 12⟩]

example : NStates exE = 4 ∧ NSyms exE = 2 ∧ 2 ≤ nDir exE .L ∧ 2 ≤ nDir exE .R := by decide

example : ¬ IsUTMStrict exE := by
  apply no_URTMStrict_staySrc_oneL
  · simp [exE, Deterministic]
  · simp [exE, Reversible]
  · decide
  · decide

/-- D の例: 4 状態の巡回で、どの状態・記号にも規則があり、行き先はどれも出発状態。状態 1・2 へは右、3・0 へは左に入る。 -/
private def exD : List Quint :=
  [⟨0, 0, 0, .R, 1⟩, ⟨0, 1, 1, .R, 1⟩, ⟨1, 0, 0, .R, 2⟩, ⟨1, 1, 1, .R, 2⟩,
   ⟨2, 0, 0, .L, 3⟩, ⟨2, 1, 1, .L, 3⟩, ⟨3, 0, 0, .L, 0⟩, ⟨3, 1, 1, .L, 0⟩]

example : NStates exD = 4 ∧ NSyms exD = 2 ∧ 2 ≤ nDir exD .L ∧ 2 ≤ nDir exD .R := by decide

example : Deterministic exD ∧ Reversible exD := by
  constructor
  · simp [exD, Deterministic]
  · simp [exD, Reversible]

example : ¬ IsUTMStrict exD := no_URTMStrict_total (by decide) (by decide)

end Examples

end URTM.Spec
