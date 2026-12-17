/-
  **ライブラリ L2: 表どうしの厳密な模倣と万能性の継承**（`docs/LIBRARY_ROADMAP.md` の L2）。

  `Spec.Simulates`（Morita Def. 5.8 の写し）は、出力を停止 ID の**ある一つ**の符号で読み、`c a ∈ ID(U)` を
  要求しない弱い形である。弱い形では、二つの模倣の証人（符号化と復号）を合成しても模倣になる保証が無い。
  外側の復号器が中間の機械の停止 ID のどの符号を出すかが決まらず、内側の復号器はある一つの符号でしか正しくないし、
  中間の機械への符号化 `c a` がその機械の ID である保証も無い。（関係そのものが推移的でないことは、`c a ∈ ID(U)` の
  欠落と `StrictToy.weak_out_vacuous` の型の復号器を使う反例の筋道があるが、Lean では形式化していない。）
  ここでは `IsUTMStrict`（`Strict.lean`）と同じ強さの、表どうしの模倣 `SimulatesStrict` を定義する。

  * `SimBody U T c d` は、`IsUTMStrict` の本体から列挙の番号 `n` を外したもの。`isUTMStrict_iff_simBody` と
    `strictBody_iff_simBody` は定義の展開（`Iff.rfl`）。
  * `SimulatesStrict` は反射的・推移的で（`SimulatesStrict.refl`・`trans`）、`Spec.Simulates` を含意する。
  * **万能性の継承**（`IsUTMStrict.of_simulatesStrict`）: `U` が URTM `V` を厳密に模倣すれば、`U` も `IsUTMStrict`。
    決定性も可逆性も仮定しない。新しい候補が既知の URTM を模倣することを示せば、万能性はこの定理で受け継がれる。
  * 逆向き（`IsUTMStrict.simulatesStrict_tm`）: URTM は列挙の各 TM を厳密に模倣する。
  * 具体例: 空の表は、右へ動き続ける 1 本の表 `loop` を模倣せず、`IsUTMStrict` を満たさない。したがって
    `IsUTMStrict` を満たす表は空でない（`IsUTMStrict.ne_nil`）。満たす側の例は反射律と、記録点の存在定理
    （`Lib/Records.lean`）。
-/
import LeanUniv.Lib.Semantics

namespace URTM.Lib
open URTM URTM.Spec Relation

/-! ### 定義 -/

/-- **厳密な模倣の本体**: 符号化 `c` と復号 `d` の下で、`T` の各有限 ID `toID 0 a ∈ ID(T)` について
    * 符号化した ID は `U` の ID（`c a ∈ ID(U)`）、
    * `T` が `β` で止まれば `U` は `γ` で止まり、`γ` は符号を持ち、`γ` の**どの**符号 `g` も `d` で `β` の符号に戻る、
    * `T` が止まらなければ `U` も止まらない。 -/
def SimBody (U T : List Quint) (c : Code → Code) (d : Code → Option Code) : Prop :=
  ∀ a, IsIDOf T (toID 0 a) →
    IsIDOf U (toID 0 (c a)) ∧
    (∀ β, HaltsAt T (toID 0 a) β →
      ∃ γ, HaltsAt U (toID 0 (c a)) γ ∧ (∃ g, toID γ.pos g = γ) ∧
        ∀ g, toID γ.pos g = γ → ∃ b, d g = some b ∧ toID β.pos b = β) ∧
    (¬ Halts T (toID 0 a) → ¬ Halts U (toID 0 (c a)))

/-- **厳密な模倣**: 計算可能な符号化と復号で `SimBody` が成り立つ。 -/
def SimulatesStrict (U T : List Quint) : Prop :=
  ∃ (c : Code → Code) (d : Code → Option Code), Computable c ∧ Computable d ∧ SimBody U T c d

/-- `IsUTMStrict` は「列挙の各 TM を、番号ごとの符号化と共通の復号で厳密に模倣する」ことそのもの。 -/
theorem isUTMStrict_iff_simBody {U : List Quint} :
    IsUTMStrict U ↔ ∃ (c : ℕ × Code → Code) (d : Code → Option Code), Computable c ∧ Computable d ∧
      ∀ n, SimBody U (tm n) (fun a => c (n, a)) d :=
  Iff.rfl

/-- 既存の `DropGen.StrictBody` との対応（定義の展開）。 -/
theorem strictBody_iff_simBody {U : List Quint} {c : ℕ × Code → Code} {d : Code → Option Code} :
    URTM.Univ.DropGen.StrictBody U c d ↔ ∀ n, SimBody U (tm n) (fun a => c (n, a)) d :=
  Iff.rfl

/-! ### 反射律・推移律・弱い形への含意 -/

/-- 反射律（本体）: 恒等の符号化と `some` の復号。停止 ID が符号を持つことは `haltsAt_exists_code`。 -/
theorem SimBody.refl (T : List Quint) : SimBody T T id some := fun _ ha =>
  ⟨ha, fun _ hβ => ⟨_, hβ, haltsAt_exists_code hβ, fun g hg => ⟨g, rfl, hg⟩⟩, id⟩

theorem SimulatesStrict.refl (T : List Quint) : SimulatesStrict T T :=
  ⟨id, some, Computable.id, Computable.option_some, SimBody.refl T⟩

/-- 推移律（本体）: 符号化は合成、復号は `Option.bind` で合成する。外側の模倣は、内側の模倣が与えた
    停止 ID `γV` に当てる。内側の「`γV` のどの符号でも復号できる」が、外側の復号の出力を受ける。 -/
theorem SimBody.trans {U V T : List Quint} {c₁ c₂ : Code → Code} {d₁ d₂ : Code → Option Code}
    (h₁ : SimBody U V c₁ d₁) (h₂ : SimBody V T c₂ d₂) :
    SimBody U T (c₁ ∘ c₂) (fun g => (d₁ g).bind d₂) := by
  intro a ha
  obtain ⟨hV, hhalt₂, hdiv₂⟩ := h₂ a ha
  obtain ⟨hU, hhalt₁, hdiv₁⟩ := h₁ (c₂ a) hV
  refine ⟨hU, fun β hβ => ?_, fun hn => hdiv₁ (hdiv₂ hn)⟩
  obtain ⟨γV, hγV, -, hdecV⟩ := hhalt₂ β hβ
  obtain ⟨γU, hγU, hcode, hdecU⟩ := hhalt₁ γV hγV
  refine ⟨γU, hγU, hcode, fun g hg => ?_⟩
  obtain ⟨b', hb', hb'γ⟩ := hdecU g hg
  obtain ⟨b, hb, hbβ⟩ := hdecV b' hb'γ
  exact ⟨b, by simp [hb', hb], hbβ⟩

theorem SimulatesStrict.trans {U V T : List Quint} (h₁ : SimulatesStrict U V)
    (h₂ : SimulatesStrict V T) : SimulatesStrict U T := by
  obtain ⟨c₁, d₁, hc₁, hd₁, h₁⟩ := h₁
  obtain ⟨c₂, d₂, hc₂, hd₂, h₂⟩ := h₂
  exact ⟨c₁ ∘ c₂, fun g => (d₁ g).bind d₂, hc₁.comp hc₂,
    URTM.Univ.ExactSim.trans_dec_computable hd₂ hd₁, h₁.trans h₂⟩

/-- 厳密な模倣は `Spec.Simulates`（Def. 5.8 の写し、弱い形）を含意する。 -/
theorem SimulatesStrict.simulates {U T : List Quint} (h : SimulatesStrict U T) : Simulates U T := by
  obtain ⟨c, d, hc, hd, h⟩ := h
  refine ⟨c, d, hc, hd, fun a ha => ⟨fun β hβ => ?_, (h a ha).2.2⟩⟩
  obtain ⟨γ, hγ, ⟨g, hg⟩, hall⟩ := (h a ha).2.1 β hβ
  obtain ⟨b, hb, hbβ⟩ := hall g hg
  exact ⟨γ, hγ, g, b, hg, hb, hbβ⟩

/-! ### 万能性の継承 -/

/-- **万能性の継承**: `U` が `IsUTMStrict` を満たす表 `V` を厳密に模倣すれば、`U` も `IsUTMStrict` を満たす。
    決定性も可逆性も仮定しない。符号化は `c₁ ∘ c`、復号は `fun g => (d₁ g).bind d`。 -/
theorem IsUTMStrict.of_simulatesStrict {U V : List Quint} (hUV : SimulatesStrict U V)
    (hV : IsUTMStrict V) : IsUTMStrict U := by
  obtain ⟨c₁, d₁, hc₁, hd₁, h₁⟩ := hUV
  obtain ⟨c, d, hc, hd, h⟩ := isUTMStrict_iff_simBody.1 hV
  exact isUTMStrict_iff_simBody.2 ⟨c₁ ∘ c, fun g => (d₁ g).bind d, hc₁.comp hc,
    URTM.Univ.ExactSim.trans_dec_computable hd hd₁, fun n => h₁.trans (h n)⟩

/-- URTM は列挙の各 TM を厳密に模倣する（番号を固定した符号化）。 -/
theorem IsUTMStrict.simulatesStrict_tm {U : List Quint} (hU : IsUTMStrict U) (n : ℕ) :
    SimulatesStrict U (tm n) := by
  obtain ⟨c, d, hc, hd, h⟩ := isUTMStrict_iff_simBody.1 hU
  exact ⟨fun a => c (n, a), d, hc.comp ((Computable.const n).pair Computable.id), hd, h n⟩

/-! ### 具体例（定義が空虚でないことの確認） -/

namespace Examples

/-- 状態 0 で空白を読むと、空白を書いて右へ動き、状態 0 のまま。空白だけのテープでは止まらない。 -/
def loop : List Quint := [⟨0, 0, 0, .R, 0⟩]

theorem loop_det : Deterministic loop := by unfold Deterministic; decide
theorem loop_rev : Reversible loop := by unfold Reversible; decide

/-- 空白だけのテープの、状態 0 の ID は `loop` の ID。 -/
theorem loop_isIDOf : IsIDOf loop (toID 0 (0, [], [])) :=
  ⟨toID_finite 0 _, by simp [toID, loop, states], fun x => Or.inl (by simp [toID])⟩

/-- 空の表には ID が無い（状態の集合が空）。 -/
theorem not_isIDOf_nil (c : ID) : ¬ IsIDOf [] c := fun h => by simpa [states] using h.2.1

/-- 空の表は `loop` を厳密に模倣しない（符号化した ID が空の表の ID になれない）。 -/
theorem not_simulatesStrict_nil_loop : ¬ SimulatesStrict [] loop := by
  rintro ⟨c, d, -, -, h⟩
  exact not_isIDOf_nil _ (h _ loop_isIDOf).1

/-- 列挙 `tm` の具体的な番号: 自然数の 5 つ組の列 `[(0, 0, 0, 2, 0)]` の番号は `loop` を指す。 -/
theorem tm_loop :
    tm (Encodable.encode ([(0, 0, 0, 2, 0)] : List (ℕ × ℕ × ℕ × ℕ × ℕ))) = loop := by
  have h : (Denumerable.ofNat (List (ℕ × ℕ × ℕ × ℕ × ℕ))
      (Encodable.encode ([(0, 0, 0, 2, 0)] : List (ℕ × ℕ × ℕ × ℕ × ℕ)))).map quintOfNat = loop := by
    rw [Denumerable.ofNat_encode]; rfl
  unfold tm
  dsimp only
  rw [if_pos (by rw [h]; exact loop_det), h]

/-- **空の表は URTM でない**（`IsUTMStrict` が「どの表でも満たす」述語でないことの確認）。 -/
theorem not_isUTMStrict_nil : ¬ IsUTMStrict [] := fun h =>
  not_simulatesStrict_nil_loop (tm_loop ▸ IsUTMStrict.simulatesStrict_tm h _)

end Examples

/-- `IsUTMStrict` を満たす表は空でない。 -/
theorem IsUTMStrict.ne_nil {U : List Quint} (hU : IsUTMStrict U) : U ≠ [] := by
  rintro rfl
  exact Examples.not_isUTMStrict_nil hU

end URTM.Lib
