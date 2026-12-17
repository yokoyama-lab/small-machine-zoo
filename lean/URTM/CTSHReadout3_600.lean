/-
  読み戻し（Q06）: URTM(3,600)（改良版の 3 状態化の反転版 ∘ (32,3)、CTSH3_600Main.lean）。

  停止配置 `fin600 C w vf mf rm N` では、T† は状態 R0 でヘッドのマスを読んでいる。ヘッドのマスだけが計数記号
  [x, k] で、k は 1WU 機械の状態の番号（`idx`）。`numf k` が c s（T の状態は Q₋）なら x = [p, u]（Q₋ の印）、
  g p v（Q₊）なら x = u（素の記号）で、p は停止規則を適用するはずだった U32_3 の状態、u は U32_3 のヘッドの記号、
  s・v は運んでいる記号（U32_3 のヘッドの 1 つ右のマス）。ヘッドより右（反転しているので T† では左）は 1 マスずれ、
  左は ずれていない（`rel600`）。読み戻し `readOut600` は N も C も w も rm も受け取らず、この約束で U32_3 のテープを
  ヘッドを原点に復元して (32,3) の約束（`readCore`）で読む。

  正しさには停止配置の窓の外が空白であることが要り、これは 1WU 化の実行の不変量（`Conv1W.run_sim`）から示す。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH3_600Main

set_option maxRecDepth 100000

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.CTSH URTM.SimLemmas URTM.Conv3Base URTM.Gen.K32_3 URTM.Gen.T3_600
open URTM.CTSH.U3_600
open URTM.Conv1W (VSt VSym isPlus)
open URTM.Conv3P (CSym)
open URTM.Conv510 (TSt)
open URTM.Conv55 (upd_eq upd_ne)
open URTM.Conv59 (mix mix_lt mix_ge)
open URTM.CTSH.U32_3 (encC32 finCfg32 nm32 finList RA lo)

/-! ## 1. 読み戻しの定義 -/

/-- 素の記号（W の素の記号）なら U32_3 の記号、それ以外（空白など）は空白。 -/
def base600 : CSym (VSym St Sy) → Sy
  | .pl (.pl s) => s
  | _ => .s0

/-- ヘッドの位置 P を原点に U32_3 のテープを復元する（u はヘッドの記号、s は運んでいる記号 = ヘッドの 1 つ右）。 -/
def rel600 (tape : Int → CSym (VSym St Sy)) (P : Int) (u s : Sy) (d : Int) : Sy :=
  if d = 0 then u else if d = 1 then s else if 2 ≤ d then base600 (tape (P + d - 1)) else base600 (tape (P + d))

/-- 停止規則を適用するはずだった U32_3 の状態から疑似状態（begin → null、case_y_2 → halt）。 -/
def psOf600 : St → Option Ps
  | .q0 => some .h0
  | .q2 => some .h1
  | _ => none

noncomputable def core600 (p : St) (t : Int → Sy) : Option (List Ch) :=
  match psOf600 p with
  | some h => readCore nm32.null nm32.halt dec32 h 0 t
  | none => none

/-- (3,600) の読み戻し: ヘッドの計数記号の番号から 1WU 機械の状態を戻し、(32,3) の約束で読む。 -/
noncomputable def readOut600 (e : Cfg TSt Ps (CSym (VSym St Sy))) : Option (List Ch) :=
  match e.st, e.tape e.pos with
  | .go .R0, .ct x k =>
    match numf k, x with
    | .c s, .mk p u => core600 p (rel600 e.tape e.pos u s)
    | .g p v, .pl u => core600 p (rel600 e.tape e.pos u v)
    | _, _ => none
  | _, _ => none

/-! ## 2. 読み戻しの正しさ -/

theorem numf_idx (q : VSt St Sy) : numf (idx q) = q := dec_idx q (allVSt_all q)

theorem q2_plus : isPlus TR St.q2 = true := by decide +kernel

/-- halt の場合の読み取り（(32,3) のテープで）: ヘッドの 2 つ右から先が `finList` どおりなら Y v。 -/
theorem readHalt600 (C : CTSH) (v rm : List Ch) (t : Int → Sy)
    (ht : ∀ k : Nat, t (0 + 2 + k) =
      URTM.CTSH.Sim.tp nm32.b (finList nm32 C (.Y :: v) 0 rm) ((RA nm32 C 0).length + 2 + k)) :
    readHalt dec32 t 0 = some (.Y :: v) := by
  rw [readHalt_shift ht]
  exact readHalt_of_list (bk := nm32.b) (f := lo nm32) (fun _ => rfl) (by intro c; cases c <;> rfl) rfl
    (nm32.b :: RA nm32 C 0 ++ [nm32.b]) rm nm32.b rfl v (by simp [finList]) (by simp; omega)

/-- 停止配置の形: 符号化を開くと、(折り返した) W の停止配置 `haltV` の R0 による符号化。 -/
theorem fin600_eq (C : CTSH) (w : List Ch) (vf : List Ch) (mf : Nat) (rm : List Ch) (N : Nat) {p : St}
    (hp : (unhalt f32 (finCfg32 C vf mf rm)).st = .go p) :
    let e := unhalt f32 (finCfg32 C vf mf rm)
    let a := a0 C w - N
    let n := n0 C w + 2 * N
    let xR := -e.pos
    let gR := fun i => e.tape (-i)
    let q : VSt St Sy := if isPlus TR p then .g p (gR (xR - 1)) else .c (gR (xR - 1))
    let W := mix (xR - a + 1) (Conv1W.packV TR (a - 1) n p xR gR) (Conv1W.packV TR a n p xR gR)
    fin600 C w vf mf rm N =
      flipC { st := .go .R0, pos := xR - a + 1,
              tape := upd (fun i => .pl (W i)) (xR - a + 1) (.ct (W (xR - a + 1)) (idx q)) } := by
  intro e a n xR gR q W
  simp only [fin600, Conv3S.finM, Conv3S.fin, Conv1W.Ev, flipC, hp, Conv1W.haltV, Conv3P.enc]
  rw [if_neg (by split <;> nofun)]
  rfl

theorem readOut600_fin (C : CTSH) (w : List Ch) {vf : List Ch} {mf : Nat} {rm : List Ch} {N : Nat}
    (hc : Halting C (vf, mf))
    (hN : HaltsIn T' N (encC32 C w) (unhalt f32 (finCfg32 C vf mf rm))) :
    readOut600 (fin600 C w vf mf rm N) = some vf := by
  -- 反転した T' の実行の不変量
  obtain ⟨⟨p, hp, hI⟩, -⟩ := Conv1W.run_sim (Conv3S.hyp1W hyp) (c0 := flipC (encC32 C w)) (p0 := .q0) rfl
    (inv0 C w) N (stepN_mirror hN.1)
  have hp' : (unhalt f32 (finCfg32 C vf mf rm)).st = .go p := hp
  have hlo := hI.lo; have hhi := hI.hi
  have hfe := fin600_eq C w vf mf rm N hp'
  simp only at hfe
  rw [hfe]
  obtain ⟨-, ⟨v, rfl, rfl⟩ | rfl⟩ := hc
  · -- (Y v, 0): case_y_2（q2、反転した T' では Q₊）で halt
    have hp2 : p = .q2 := by simp [unhalt, finCfg32, URTM.CTSH.U32_3.finCfg, f32] at hp'; exact hp'.symm
    subst hp2
    try simp only [flipC] at hI hlo hhi
    unfold readOut600
    simp only [flipC, Int.neg_neg, upd_eq, q2_plus, if_true, numf_idx]
    rw [mix_ge (Int.le_refl _), Conv1W.packV_pl (by omega) (by omega)
      (by rw [Conv1W.mpos_plus q2_plus]; omega)]
    simp only
    unfold core600
    simp only [psOf600]
    show readCore nm32.null nm32.halt dec32 nm32.halt 0 _ = _
    rw [readCore_halt (by decide)]
    refine readHalt600 C v rm _ (fun k => ?_)
    simp only [rel600]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [upd_ne _ _ (by omega)]
    try simp only
    rw [mix_lt (by omega)]
    have key : ∀ j : Int, j ≤ -(unhalt f32 (finCfg32 C (.Y :: v) 0 rm)).pos - (a0 C w - ↑N) →
        base600 (.pl (Conv1W.packV TR (a0 C w - ↑N - 1) (n0 C w + 2 * N) St.q2
          (-(unhalt f32 (finCfg32 C (.Y :: v) 0 rm)).pos) (fun i => (unhalt f32 (finCfg32 C (.Y :: v) 0 rm)).tape (-i)) j)) =
        (unhalt f32 (finCfg32 C (.Y :: v) 0 rm)).tape (-(a0 C w - ↑N + j - 2)) := by
      intro j hj
      by_cases h1 : 1 ≤ j
      · rw [Conv1W.packV_pl h1 (by omega) (by rw [Conv1W.mpos_plus q2_plus]; omega)]
        simp only [base600]
        rw [show a0 C w - ↑N - 1 + j - 1 = a0 C w - ↑N + j - 2 by omega]
      · rw [Conv1W.packV_out (by omega)]
        simp only [base600]
        exact (hI.out _ (.inl (by omega))).symm
    rw [key _ (by omega)]
    show URTM.CTSH.Sim.tp nm32.b (finList nm32 C (.Y :: v) 0 rm) _ = _
    congr 1
    show _ = ((RA nm32 C 0).length : Int) + 2 + k
    have hpos : (unhalt f32 (finCfg32 C (.Y :: v) 0 rm)).pos = ((RA nm32 C 0).length : Int) := rfl
    rw [hpos]; omega
  · -- (λ, mf): begin（q0、Q₋）で null
    have hp0 : p = .q0 := by simp [unhalt, finCfg32, URTM.CTSH.U32_3.finCfg, f32] at hp'; exact hp'.symm
    subst hp0
    try simp only [flipC] at hI hlo hhi
    unfold readOut600
    simp only [flipC, Int.neg_neg, upd_eq, q0_minus, Bool.false_eq_true, if_false, numf_idx]
    rw [mix_ge (Int.le_refl _), Conv1W.packV_mk (by omega) (by omega)
      (by rw [Conv1W.mpos_minus q0_minus]; omega), Conv1W.mark_minus q0_minus]
    simp only
    unfold core600
    simp only [psOf600]
    exact readCore_null _ _

/-- **読み戻し（URTM(3,600)）**。任意の CTSH C と初期語 w について、C が vf で停止すれば U3_600 はある配置 e で
    停止して `readOut600 e = some vf`、逆に U3_600 が e で停止すれば C は `readOut600 e` の文字列で停止する。
    `readOut600` は N・C・w・rm を受け取らない。 -/
theorem urtm3_600_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ M e, HaltsIn T3py M (E600 C w) e ∧ readOut600 e = some vf) ∧
    (∀ M e, HaltsIn T3py M (E600 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut600 e = some vf) := by
  obtain ⟨-, -, -, -, -, -, -, -, hF, hB, -⟩ := urtm3_600_simulates_ctsh C w
  refine ⟨fun n vf mf hc => ?_, fun M e he => ?_⟩
  · obtain ⟨N, M, rm, -, hN, hM⟩ := hF n vf mf hc
    exact ⟨M, _, hM, readOut600_fin C w hc.2 hN⟩
  · obtain ⟨n, vf, mf, rm, N, hc, hN, rfl⟩ := hB M e he
    exact ⟨n, vf, mf, hc, readOut600_fin C w hc.2 hN⟩

end URTM.CTSH.Readout
