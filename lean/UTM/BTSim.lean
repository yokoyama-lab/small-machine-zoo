/-
  bi-tag 系を模倣する機械に共通の枠組み（機械に依らない部分）。

  * 整形語 `WF1`: 原典（Neary–Woods 2009, Def. 2.2）の配置 A*(AE ∪ EA)A* そのもの
    （記号が範囲内、E の記号がちょうど 1 個、A の記号が 1 個以上）。U_{9,3} の `WF`（A が 2 個以上）
    より弱い条件。1 ステップで保たれ、停止していなければ 1 ステップ進める。
  * 模倣の枠組み `simulates_rel`: 語 w を表す配置の関係 `Rep w c` が
    (i) bi-tag 系の 1 ステップを 1 ステップ以上で模倣し、(ii) 停止語から 1 ステップ以上で
    停止配置に達し（そこで出力の関係 `Out` が成り立つ）、機械が決定的なら、
    停止の順方向・逆方向・非停止の同値の 3 項が成り立つ（`Tape.simulates` を bi-tag 系に特化）。

  bi-tag 系の定義（`BTS`・`BStep`・`BHalt`・`BHaltsIn`）は `NW93.lean` のものを使う。
  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW93

namespace UTM.BTSim

open URTM URTM.KState URTM.CTSH.Sim
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok)

/-! ## 1. 整形語（A の記号 1 個以上） -/

/-- 整形語: 記号が範囲内、E の記号がちょうど 1 個、A の記号が 1 個以上（原典 Def. 2.2 の配置）。 -/
def WF1 (B : BTS) (w : List BSym) : Prop :=
  (∀ x ∈ w, symOk B x) ∧ w.countP BSym.isE = 1 ∧ 1 ≤ w.countP (fun x => !x.isE)

theorem WF1_step {B : BTS} (hB : B.Valid) {w w' : List BSym} (hs : BStep B w w') (hw : WF1 B w) :
    WF1 B w' := UTM.NW93.WFk_step hB hs hw

/-- 整形語で停止していなければ 1 ステップ進める。 -/
theorem progress1 {B : BTS} {w : List BSym} (hw : WF1 B w) (hh : ¬ BHalt B w) :
    ∃ w', BStep B w w' := UTM.NW93.progress hw.2.1 hw.2.2 hh

/-! ## 2. 模倣の枠組み -/

section Frame
variable {St Sy : Type} {M : Machine St Empty Sy} {B : BTS}
  (I : List BSym → Prop) (Rep : List BSym → Cfg St Empty Sy → Prop)
  (Out : List BSym → Cfg St Empty Sy → Prop)

/-- **模倣の枠組み**。不変量 I が保たれ（停止していなければ進める）、表現 Rep が
    1 ステップを 1 ステップ以上で模倣し、停止語の表現から 1 ステップ以上で停止配置に達して
    そこで Out が成り立つなら、決定的な機械 M は Rep w c₀ の c₀ から 3 項を満たす。 -/
theorem simulates_rel (hD : Deterministic M)
    (hI : ∀ w w', BStep B w w' → I w → I w')
    (hprog : ∀ w, I w → ¬ BHalt B w → ∃ w', BStep B w w')
    (hstep : ∀ w w' c, I w → BStep B w w' → Rep w c → ∃ c', Reach1 M c c' ∧ Rep w' c')
    (hhalt : ∀ w c, I w → BHalt B w → Rep w c →
      ∃ c', Reach1 M c c' ∧ Halted M c' ∧ Out w c')
    {w : List BSym} {c₀ : Cfg St Empty Sy} (hw : I w) (h0 : Rep w c₀) :
    (∀ n wf, BHaltsIn B n w wf → ∃ N e, n ≤ N ∧ HaltsIn M N c₀ e ∧ Out wf e) ∧
    (∀ N e, HaltsIn M N c₀ e → ∃ n wf, BHaltsIn B n w wf ∧ Out wf e) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn M N c₀ e)) :=
  Tape.simulates (S := BStep B) (SN := BStepN B) (H := BHalt B) I Rep Out
    (fun _ _ => UTM.NW93.BStepN_zero) (fun _ _ _ => UTM.NW93.BStepN_succ) hD hI hprog hstep hhalt hw h0

end Frame

end UTM.BTSim
