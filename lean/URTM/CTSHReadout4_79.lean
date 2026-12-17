/-
  読み戻し（Q06）: URTM(4,79)（定理 A の疎版 `sconv` ∘ URTM(13,7)、CTSH4_79Main.lean）。

  符号化は密な版と同じ `enc T (canonOff T qsS)`（KState.lean）で、停止配置は
  `E (finCfg13 C vf mf rm)`。停止配置の状態は疑似状態なので、`enc` はテープの各セルを
  `.pl s` にするだけ。したがって読み戻しは (4,88)（CTSHReadoutMain.lean の `readOut4_88`）と
  同じく、記号を `KSym.base` で戻してから (13,7) の読み方（`readCore nm13.null nm13.halt dec13`）で
  読む。見るのは停止配置の疑似状態・ヘッド位置・テープだけで、finCfg13 の引数 C・vf・rm は見ない。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH4_79Main

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.KStateSparse URTM.CTSH

section U4_79
open URTM.Gen.K13_7
open URTM.Gen.KS13_7 (qsS)
open URTM.CTSH.U13_7 (nm13 encC13 finCfg13)
open URTM.CTSH.U4_79 (urtm4_79_simulates_ctsh)

/-- (4,79) の読み戻し: 定理 A の疎版の記号を `KSym.base` で戻して (13,7) と同じく読む。 -/
noncomputable def readOut4_79 : Cfg KSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base (readCore nm13.null nm13.halt dec13))

theorem readOut4_79_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) :
    readOut4_79 (enc T (canonOff T qsS) (finCfg13 C vf mf rm)) = some vf := by
  rw [← readOut13_fin C vf mf rm h]
  cases vf <;> exact readVia_lift (St := St) (fun _ => rfl)

/-- **読み戻し（URTM(4,79)）**。 -/
theorem urtm4_79_readout (C : CTSH) (w : List Ch) :
    let T' := sconv T qsS ss
    let E := enc T (canonOff T qsS)
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (encC13 C w)) e ∧ readOut4_79 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (encC13 C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut4_79 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, -, hF, hB, -⟩ := urtm4_79_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (finCfg13 C vf mf rm)) readOut4_79
    (readOut4_79_fin C) hF hB

end U4_79

end URTM.CTSH.Readout
