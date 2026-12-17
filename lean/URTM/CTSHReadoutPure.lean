/-
  読み戻し（Q06）: URTM(6,45)・URTM(9,37)（1 ブロック 3 状態の変換の疎版 `spconv T LP qs ss`
  ∘ URTM(10,8)・URTM(15,6)、CTSH6_45Main.lean・CTSH9_37Main.lean）。

  符号化は `penc T LP`（KStatePure.lean）で、停止配置は `penc T LP (U10_8.finCfg C vf mf rm)` /
  `penc T LP (finCfg15 C vf mf rm)`。停止配置の状態は疑似状態なので、`penc` は `.halt h` の枝で
  テープの各セルを `.pl s` にするだけ（計数記号 `.ctr` は残らない）。したがって読み戻しは
  (4,88)・(4,79) と同じく、記号を `KSym.base` で戻してから元機械の読み方（`readCore10`、
  `readCore nm15.null nm15.halt dec15`）で読む。見るのは停止配置の疑似状態・ヘッド位置・テープだけで、
  finCfg の引数 C・vf・mf・rm は見ない。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH6_45Main
import URTM.CTSH9_37Main

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.KStateSparse URTM.KStatePure URTM.CTSH

/-! ## 1. URTM(6,45)（疎版 ∘ URTM(10,8)） -/

section U6_45
open URTM.Gen.K10_8
open URTM.Gen.PS10_8 (LP)
open URTM.CTSH.U6_45 (urtm6_45_simulates_ctsh)

/-- (6,45) の読み戻し: 疎版の記号を `KSym.base` で戻して (10,8) と同じく読む。 -/
noncomputable def readOut6_45 : Cfg PSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base readCore10)

theorem readOut6_45_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    readOut6_45 (penc T LP (U10_8.finCfg C vf mf rm)) = some vf := by
  rw [← readOut10_fin C vf mf rm]
  cases vf <;> exact readVia_lift (St := St) (fun _ => rfl)

/-- **読み戻し（URTM(6,45)）**。 -/
theorem urtm6_45_readout (C : CTSH) (w : List Ch) :
    let T' := spconv T LP qs ss
    let E := penc T LP
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (U10_8.encC C w)) e ∧ readOut6_45 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (U10_8.encC C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut6_45 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hF, hB, -⟩ := urtm6_45_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (U10_8.finCfg C vf mf rm)) readOut6_45
    (fun vf mf rm _ => readOut6_45_fin C vf mf rm) hF hB

end U6_45

/-! ## 2. URTM(9,37)（疎版 ∘ URTM(15,6)） -/

section U9_37
open URTM.Gen.K15_6
open URTM.Gen.PS15_6 (LP)
open URTM.CTSH.U15_6 (encC15 finCfg15 nm15)
open URTM.CTSH.U9_37 (urtm9_37_simulates_ctsh)

/-- (9,37) の読み戻し: 疎版の記号を `KSym.base` で戻して (15,6) と同じく読む。 -/
noncomputable def readOut9_37 : Cfg PSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base (readCore nm15.null nm15.halt dec15))

theorem readOut9_37_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) :
    readOut9_37 (penc T LP (finCfg15 C vf mf rm)) = some vf := by
  rw [← readOut15_fin C vf mf rm h]
  cases vf <;> exact readVia_lift (St := St) (fun _ => rfl)

/-- **読み戻し（URTM(9,37)）**。 -/
theorem urtm9_37_readout (C : CTSH) (w : List Ch) :
    let T' := spconv T LP qs ss
    let E := penc T LP
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (encC15 C w)) e ∧ readOut9_37 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (encC15 C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut9_37 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hF, hB, -⟩ := urtm9_37_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (finCfg15 C vf mf rm)) readOut9_37
    (readOut9_37_fin C) hF hB

end U9_37

end URTM.CTSH.Readout
