/-
  読み戻し（Q06）: URTM(4,48)（ε 逆向きの 4 状態化 `econv` ∘ URTM(10,8)、CTSH4_48Main.lean）。

  符号化は定理 A と同じ形の `enc T (ecanonOff T qsE)`（KState.lean）で、停止配置は
  `E (finCfg C vf mf rm)`。停止配置の状態は疑似状態なので、`enc` はテープの各セルを `.pl s` にするだけ。
  したがって読み戻しは (4,88)（CTSHReadoutMain.lean の `readOut4_88`）と同じく、記号を `KSym.base` で
  戻してから (10,8) の読み方（`readCore10`）で読む。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH4_48Main

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.KStateEps URTM.CTSH

section U4_48
open URTM.Gen.K10_8
open URTM.Gen.KE10_8 (qsE)
open URTM.CTSH.U4_48 (urtm4_48_simulates_ctsh)

/-- (4,48) の読み戻し: 記号を `KSym.base` で戻して (10,8) と同じく読む。 -/
noncomputable def readOut4_48 : Cfg KSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base readCore10)

theorem readOut4_48_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    readOut4_48 (enc T (ecanonOff T qsE) (U10_8.finCfg C vf mf rm)) = some vf := by
  rw [← readOut10_fin C vf mf rm]
  cases vf <;> exact readVia_lift (fun _ => rfl)

/-- **読み戻し（URTM(4,48)）**。 -/
theorem urtm4_48_readout (C : CTSH) (w : List Ch) :
    let T' := econv T qsE ss
    let E := enc T (ecanonOff T qsE)
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (U10_8.encC C w)) e ∧ readOut4_48 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (U10_8.encC C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut4_48 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, -, hF, hB, -⟩ := urtm4_48_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (U10_8.finCfg C vf mf rm)) readOut4_48
    (fun vf mf rm _ => readOut4_48_fin C vf mf rm) hF hB

end U4_48

end URTM.CTSH.Readout
