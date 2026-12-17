/-
  **ライブラリ L3: 表の保守的な拡張**（`docs/LIBRARY_ROADMAP.md` の L3）。

  `U'` が `U` の**保守的な拡張**（`ConservativeExt U U'`）とは、`U'` が `U` の五つ組をすべて含み、`U'` に足した
  五つ組は `U` の ID（`IsIDOf U`）には当てられないこと。このとき `U` の ID から出発する実行は `U` と `U'` で
  同じで（1 歩・停止配置・到達・`HaltsAt`・`Halts`）、`U'` は `U` を恒等の符号化で厳密に模倣する
  （`simulatesStrict_of_conservativeExt`）。L2 の継承定理と合わせて、`IsUTMStrict U → IsUTMStrict U'`。

  足した五つ組が当たらないことの十分条件を二つ用意する。出発状態が `U` の状態でない（`dead_of_state`）か、
  読む記号が空白でも `U` の記号でもない（`dead_of_symbol`）。L4 はこの二つで点を右と上へ動かす。
-/
import LeanUniv.Lib.Simulation

namespace URTM.Lib
open URTM URTM.Spec Relation

/-! ### 定義 -/

/-- `U'` は `U` の保守的な拡張: `U` の五つ組をすべて含み、足した五つ組は `U` の ID に当てられない。 -/
structure ConservativeExt (U U' : List Quint) : Prop where
  sub : ∀ r ∈ U, r ∈ U'
  dead : ∀ r ∈ U', r ∉ U → ∀ c, IsIDOf U c → ¬ Applicable r c

theorem ConservativeExt.refl (U : List Quint) : ConservativeExt U U :=
  ⟨fun _ h => h, fun _ h hn => absurd h hn⟩

/-! ### 状態と記号の単調性 -/

theorem states_mono {U U' : List Quint} (h : ∀ r ∈ U, r ∈ U') {x : ℕ} (hx : x ∈ states U) :
    x ∈ states U' := by
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨r, h r hr, hx⟩

theorem symbols_mono {U U' : List Quint} (h : ∀ r ∈ U, r ∈ U') {x : ℕ} (hx : x ∈ symbols U) :
    x ∈ symbols U' := by
  obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
  exact List.mem_flatMap.2 ⟨r, h r hr, hx⟩

theorem isIDOf_mono {U U' : List Quint} (h : ∀ r ∈ U, r ∈ U') {c : ID} (hc : IsIDOf U c) :
    IsIDOf U' c :=
  ⟨hc.1, states_mono h hc.2.1, fun x => (hc.2.2 x).imp id (symbols_mono h)⟩

/-! ### 実行は `U` の ID の上で一致する -/

section
variable {U U' : List Quint}

theorem ConservativeExt.step_iff (E : ConservativeExt U U') {c c' : ID} (hc : IsIDOf U c) :
    Step U' c c' ↔ Step U c c' := by
  constructor
  · rintro ⟨r, hr, ha, rfl⟩
    by_cases hrU : r ∈ U
    · exact ⟨r, hrU, ha, rfl⟩
    · exact absurd ha (E.dead r hr hrU c hc)
  · rintro ⟨r, hr, ha, rfl⟩
    exact ⟨r, E.sub r hr, ha, rfl⟩

theorem ConservativeExt.halted_iff (E : ConservativeExt U U') {c : ID} (hc : IsIDOf U c) :
    Halted U' c ↔ Halted U c := by
  rw [halted_iff_not_step, halted_iff_not_step]
  exact forall_congr' fun _ => not_congr (E.step_iff hc)

theorem ConservativeExt.reflTransGen_iff (E : ConservativeExt U U') {c c' : ID} (hc : IsIDOf U c) :
    ReflTransGen (Step U') c c' ↔ ReflTransGen (Step U) c c' := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ReflTransGen.refl
    | head hs _ ih =>
      have hs' := (E.step_iff hc).1 hs
      exact ReflTransGen.head hs' (ih (isIDOf_step hc hs'))
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hab hs ih => exact ih.tail ((E.step_iff (isIDOf_reflTransGen hc hab)).2 hs)

theorem ConservativeExt.haltsAt_iff (E : ConservativeExt U U') {c γ : ID} (hc : IsIDOf U c) :
    HaltsAt U' c γ ↔ HaltsAt U c γ := by
  constructor
  · rintro ⟨h, hh⟩
    have h' := (E.reflTransGen_iff hc).1 h
    exact ⟨h', (E.halted_iff (isIDOf_reflTransGen hc h')).1 hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨(E.reflTransGen_iff hc).2 h, (E.halted_iff (isIDOf_reflTransGen hc h)).2 hh⟩

theorem ConservativeExt.halts_iff (E : ConservativeExt U U') {c : ID} (hc : IsIDOf U c) :
    Halts U' c ↔ Halts U c :=
  exists_congr fun _ => E.haltsAt_iff hc

/-! ### 模倣と万能性 -/

/-- 保守的な拡張は、元の表を恒等の符号化で厳密に模倣する。 -/
theorem simulatesStrict_of_conservativeExt (E : ConservativeExt U U') : SimulatesStrict U' U := by
  refine ⟨id, some, Computable.id, Computable.option_some, fun a ha => ?_⟩
  refine ⟨isIDOf_mono E.sub ha, fun β hβ => ⟨β, (E.haltsAt_iff ha).2 hβ, haltsAt_exists_code hβ,
    fun g hg => ⟨g, rfl, hg⟩⟩, fun hn h' => hn ((E.halts_iff ha).1 h')⟩

/-- 保守的な拡張で `IsUTMStrict` は保たれる（L2 の継承定理から）。 -/
theorem IsUTMStrict.of_conservativeExt (E : ConservativeExt U U') (hU : IsUTMStrict U) :
    IsUTMStrict U' :=
  IsUTMStrict.of_simulatesStrict (simulatesStrict_of_conservativeExt E) hU

end

/-! ### 足した五つ組が当たらないことの十分条件 -/

/-- 出発状態が `U` の状態でない五つ組は、`U` の ID に当たらない。 -/
theorem dead_of_state {U : List Quint} {r : Quint} (hr : r.p ∉ states U) (c : ID)
    (hc : IsIDOf U c) : ¬ Applicable r c := fun ha => hr (ha.1 ▸ hc.2.1)

/-- 読む記号が空白でも `U` の記号でもない五つ組は、`U` の ID に当たらない。 -/
theorem dead_of_symbol {U : List Quint} {r : Quint} (hr : r.s ∉ 0 :: symbols U) (c : ID)
    (hc : IsIDOf U c) : ¬ Applicable r c := fun ha => by
  rcases hc.2.2 c.pos with h | h
  · exact hr (List.mem_cons.2 (Or.inl (ha.2.trans h)))
  · exact hr (List.mem_cons.2 (Or.inr (ha.2 ▸ h)))

/-- 末尾に当たらない五つ組を足すのは保守的な拡張。 -/
theorem conservativeExt_append (U V : List Quint)
    (hV : ∀ r ∈ V, ∀ c, IsIDOf U c → ¬ Applicable r c) : ConservativeExt U (U ++ V) := by
  refine ⟨fun r hr => List.mem_append_left _ hr, fun r hr hrU c hc => ?_⟩
  rcases List.mem_append.1 hr with h | h
  · exact absurd h hrU
  · exact hV r h c hc

/-! ### 具体例 -/

namespace Examples

/-- `loop` に、使われない状態 1 から出る五つ組を足した表。 -/
def loopExt : List Quint := loop ++ [⟨1, 0, 0, .R, 1⟩]

theorem loopExt_cons : ConservativeExt loop loopExt :=
  conservativeExt_append _ _ fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact dead_of_state (by decide)

/-- 異なる表のあいだの厳密な模倣の例（`loopExt` は `loop` を模倣する）。 -/
theorem loopExt_simulates_loop : SimulatesStrict loopExt loop :=
  simulatesStrict_of_conservativeExt loopExt_cons

/-- 保守的でない拡張の例: 状態 0 で空白を読む五つ組を足すと、`loop` の ID（空白だけのテープ）に当たるので
    `ConservativeExt` でない（`ConservativeExt` がどの拡張でも成り立つ述語でないことの確認）。 -/
theorem not_conservativeExt_fork : ¬ ConservativeExt loop (loop ++ [⟨0, 0, 1, .L, 0⟩]) := by
  intro E
  refine E.dead ⟨0, 0, 1, .L, 0⟩ (by simp) (by decide) _ loop_isIDOf ⟨rfl, ?_⟩
  simp [toID]

end Examples

end URTM.Lib
