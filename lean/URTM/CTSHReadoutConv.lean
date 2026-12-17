/-
  読み戻し（Q06）: Morita の変換で得た URTM(4,168)（Theorem 5.5 ∘ (10,8)）と
  URTM(138,2)（Theorem 5.4 の 2 ビット版 ∘ (24,4)）。

  どちらも停止規則を除いてから変換しているので、停止配置の状態は疑似状態ではなく、
  停止規則を適用するはずだった元の状態（null ← begin、halt ← case_y_1 / case_y_2）を表す。
  読み戻しはテープ（と状態）から次のように行い、finCfg の引数 C・rm・ステップ数は見ない:
    * (4,168): ヘッドのセルは [s, i↑] で、i は元の状態の番号（begin = 0、case_y_1 = 1）。
      i から疑似状態を決め、各セルを元の記号に戻した（`FSym.base`）テープを (10,8) と同じく読む。
    * (138,2): 状態 [q^r]・[q^r1, x] から元の状態 q を取り、ヘッド位置 ⌊pos/2⌋、
      セル j をビット対 (2j, 2j+1) から戻した（`dtape`）テープを (24,4) と同じく読む
      （停止直前の 1 ステップでヘッドのセルの 1 ビットが書き換わることがあるが、読むのはヘッドより右だけ）。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH4_168Main
import URTM.CTSH138_2Main

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.CTSH URTM.SimLemmas

/-! ## 1. URTM(4,168) -/

section U4
open URTM.Conv55 URTM.CTSH.U4_168 URTM.Gen.K10_8
open URTM.CTSH.U10_8 (finCfg encC)

/-- Theorem 5.5 の記号を元の記号に戻す。 -/
def FSym.base {S : Type} : FSym S → S
  | .pl s => s
  | .up s _ => s
  | .dn s _ => s

/-- ヘッドのセルの番号から、停止規則を適用するはずだった疑似状態（begin = 0 → null、case_y_1 = 1 → halt）。 -/
def psOf10 : Nat → Option Ps
  | 0 => some .h0
  | 1 => some .h1
  | _ => none

/-- (4,168) の読み戻し。 -/
noncomputable def readOut4_168 (e : Cfg FSt Ps (FSym Sy)) : Option (List Ch) :=
  match e.tape e.pos with
  | .up _ i =>
    match psOf10 i with
    | some h => readCore10 h e.pos (fun j => FSym.base (e.tape j))
    | none => none
  | _ => none

theorem readOut4_168_E (h : Ps) (x : Int) (g : Int → Sy) (hh : psOf10 (idx10 (f10 h)) = some h) :
    readOut4_168 (E ⟨.go (f10 h), x, g⟩) = readCore10 h x g := by
  simp only [readOut4_168, E, Conv55.enc, upd_eq, hh]
  congr 1
  funext j
  by_cases hj : j = x
  · subst hj; rw [upd_eq]; rfl
  · rw [upd_ne _ _ hj]; rfl

theorem readOut4_168_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    readOut4_168 (fin4 C vf mf rm) = some vf := by
  rw [← readOut10_fin C vf mf rm]
  cases vf with
  | nil => exact readOut4_168_E .h0 _ _ rfl
  | cons c v => exact readOut4_168_E .h1 _ _ rfl

/-- **読み戻し（URTM(4,168)）**。 -/
theorem urtm4_168_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 1 ∧ HaltsIn Gen.F4_168.T4 N (E (encC C w)) e ∧ readOut4_168 e = some vf) ∧
    (∀ N e, HaltsIn Gen.F4_168.T4 N (E (encC C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut4_168 e = some vf) := by
  obtain ⟨-, -, -, -, hF, hB, -⟩ := urtm4_168_simulates_ctsh C w
  exact readout_of_sim C w _ (fin4 C) readOut4_168 (fun vf mf rm _ => readOut4_168_fin C vf mf rm)
    hF hB

end U4

/-! ## 2. URTM(138,2) -/

section U138
open URTM.Conv54 URTM.CTSH.U138_2 URTM.Gen.K24_4
open URTM.CTSH.U24_4 (encC24 finCfg24 nm24 finCfg finList RA lo)
open URTM.Conv55 (upd_ne)

/-- ビット対から記号へ（`code24` の逆）。 -/
def uncode24 : Bool → Bool → Sy
  | false, false => .s0
  | false, true => .s1
  | true, false => .s2
  | true, true => .s3

/-- セル j をビット対 (2j, 2j+1) から戻したテープ。 -/
def dtape (tape : Int → Bool) (j : Int) : Sy := uncode24 (tape (2 * j)) (tape (2 * j + 1))

/-- 停止規則を適用するはずだった元の状態から疑似状態（begin → null、case_y_2 → halt）。 -/
def psOf24 : St → Option Ps
  | .q0 => some .h0
  | .q2 => some .h1
  | _ => none

noncomputable def core138 (p : St) (x : Int) (t : Int → Sy) : Option (List Ch) :=
  match psOf24 p with
  | some h => readCore nm24.null nm24.halt dec24 h x t
  | none => none

/-- (138,2) の読み戻し。 -/
noncomputable def readOut138 (e : Cfg (BSt St) Ps Bool) : Option (List Ch) :=
  match e.st with
  | .go (.r p) => core138 p (e.pos / 2) (dtape e.tape)
  | .go (.r1 p _) => core138 p (e.pos / 2) (dtape e.tape)
  | _ => none

theorem dtape_bits (g : Int → Sy) (j : Int) : dtape (bits code24 g) j = g j := by
  simp only [dtape, bits]
  rw [if_pos (by omega), if_neg (by omega), show 2 * j / 2 = j by omega,
    show (2 * j + 1) / 2 = j by omega]
  cases g j <;> rfl

/-- 停止直前の配置 `pre` から読むと、ヘッド以外のマスは元のテープのまま。 -/
theorem readOut138_pre (p : St) (x : Int) (g : Int → Sy) :
    ∃ t', (∀ j, j ≠ x → t' j = g j) ∧
      readOut138 (pre T24' code24 ⟨.go p, x, g⟩) = core138 p x t' := by
  unfold pre
  dsimp only
  split
  · refine ⟨dtape (upd (bits code24 g) (2 * x) false), fun j hj => ?_, ?_⟩
    · simp only [dtape]
      rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]
      exact dtape_bits g j
    · simp only [readOut138]
      rw [show (2 * x + 1) / 2 = x by omega]
  · refine ⟨dtape (bits code24 g), fun j _ => dtape_bits g j, ?_⟩
    simp only [readOut138, Conv54.enc]
    rw [show 2 * x / 2 = x by omega]

theorem readOut138_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) (h : Halting C (vf, mf)) :
    readOut138 (fin138 C vf mf rm) = some vf := by
  obtain ⟨-, ⟨v, rfl, rfl⟩ | rfl⟩ := h
  · obtain ⟨t', ht', he⟩ := readOut138_pre .q2 ((RA nm24 C 0).length : Int)
      (URTM.CTSH.Sim.tp nm24.b (finList nm24 C (.Y :: v) 0 rm))
    refine he.trans ?_
    simp only [core138, psOf24]
    show readCore nm24.null nm24.halt dec24 nm24.halt _ t' = _
    rw [readCore_halt (by decide)]
    rw [readHalt_shift (t' := URTM.CTSH.Sim.tp nm24.b (finList nm24 C (.Y :: v) 0 rm))
      (p' := ((RA nm24 C 0).length : Int)) (fun k => ht' _ (by omega))]
    exact readHalt_of_list (bk := nm24.b) (f := lo nm24) (fun _ => rfl) (by intro c; cases c <;> rfl) rfl
      (nm24.b :: RA nm24 C 0 ++ [nm24.b]) rm nm24.st rfl v (by simp [finList]) (by simp; omega)
  · obtain ⟨t', -, he⟩ := readOut138_pre .q0 ((RA nm24 C mf).length + 2 + rm.length : Int)
      (URTM.CTSH.Sim.tp nm24.b (finList nm24 C [] mf rm))
    exact he.trans rfl

/-- **読み戻し（URTM(138,2)）**。 -/
theorem urtm138_2_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 1 ∧ HaltsIn Gen.F138_2.T138 N (E (encC24 C w)) e ∧ readOut138 e = some vf) ∧
    (∀ N e, HaltsIn Gen.F138_2.T138 N (E (encC24 C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut138 e = some vf) := by
  obtain ⟨-, -, -, -, hF, hB, -⟩ := urtm138_2_simulates_ctsh C w
  exact readout_of_sim C w _ (fin138 C) readOut138 (readOut138_fin C) hF hB

end U138

end URTM.CTSH.Readout
