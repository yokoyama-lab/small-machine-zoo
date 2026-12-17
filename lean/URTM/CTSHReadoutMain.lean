/-
  読み戻し（Q06）: 手設計の 6 台 (10,8)(13,7)(15,6)(17,5)(24,4)(32,3) と、
  定理 A/B で得た我々の 3 台 (4,88)(7,65)(8,50) について、停止配置のテープから
  CTSH の最終文字列 vf を取り出す関数 `readOut*` を定義し、
    `readOut* (finCfg* C vf mf rm) = some vf`（(vf, mf) が停止 ID のとき）
  と、主定理から得る系「機械が停止すれば readOut で読んだ vf で C が停止する」を示す。

  `readOut*` が見るのは停止配置の疑似状態・ヘッド位置・テープだけで、finCfg の引数 C・rm は見ない。
  読み方は原典の約束どおり（CTSHReadout.lean の `readCore`）:
    * 疑似状態 null なら λ。
    * 疑似状態 halt ならヘッドは RA(0) の末尾の相マーカー。その 2 つ右から消去済みの小文字列を
      読み飛ばし、その直後の印（(13,7) は Y、(15,6)(17,5) は $、(24,4) は ∗、(32,3) は b）を Y と読み、
      印の右の小文字列 v と合わせて Y v。
    * (10,8) だけは消去済みの列が大文字で残り、最終文字列は Y も含めて小文字のまま並ぶので、
      ヘッドの 2 つ右から大文字列を読み飛ばし、続く小文字列をそのまま読む（`readCore10`）。
  (4,88)(7,65)(8,50) は符号化 E の停止配置がセルごとに `.pl s` なので、`KSym.base` で戻してから読む。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadout
import URTM.CTSH10_8
import URTM.CTSH13_7Main
import URTM.CTSH15_6Main
import URTM.CTSH17_5Main
import URTM.CTSH24_4Main
import URTM.CTSH32_3Main

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.CTSH

/-- 定理 A/B の記号を元の記号に戻す。 -/
def KSym.base {S : Type} : KSym S → S
  | .pl s => s
  | .ctr _ s => s

/-- 読み戻しの共通形（(13,7)(15,6)(17,5)(24,4)(32,3)(7,65)(8,50)）: 停止配置 `fin vf mf` が、
    vf = λ なら疑似状態 null、vf = Y v なら halt で、テープがヘッドの 2 つ右から消去済みの列 ϕ(rm)・
    印 z・ϕ(v) の順（`A` がその手前まで）なら、停止 ID の vf が読める。 -/
theorem read_fin {St Ps Sy : Type} [DecidableEq Ps] {null halt : Ps} (hne : halt ≠ null)
    {dec : Sy → Option Ch} {f : Ch → Sy} (hf : ∀ c, dec (f c) = some c) {bk z : Sy}
    (hb : dec bk = none) (hz : dec z = none) {fin : List Ch → Nat → Cfg St Ps Sy}
    (h0 : ∀ mf, (fin [] mf).st = .halt null)
    (h1 : ∀ v, (fin (.Y :: v) 0).st = .halt halt ∧ ∃ (L A : List Sy) (rm : List Ch),
      (∀ i : Nat, (fin (.Y :: v) 0).tape i = L.getD i bk) ∧ L = A ++ rm.map f ++ z :: v.map f ∧
      (fin (.Y :: v) 0).pos + 2 = A.length)
    {C : CTSH} {vf : List Ch} {mf : Nat} (h : Halting C (vf, mf)) :
    readOutG null halt dec (fin vf mf) = some vf := by
  obtain ⟨-, ⟨v, rfl, rfl⟩ | rfl⟩ := h
  · obtain ⟨hs, L, A, rm, ht, hL, hp⟩ := h1 v
    simp only [readOutG, readVia, hs, readCore_halt hne]
    exact readHalt_of_list ht hf hb A rm z hz v hL hp
  · simp only [readOutG, readVia, h0, readCore_null]

/-! ## 1. URTM(10,8) と URTM(4,88) -/

section U10
open URTM.CTSH.U10_8 URTM.Gen.K10_8

/-- 小文字 y n。 -/
def decL10 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

/-- 大文字 Y N（消去済みの記号）。 -/
def decU10 : Sy → Option Ch
  | .s4 => some .Y
  | .s5 => some .N
  | _ => none

/-- (10,8) の読み戻し: null (h0) なら λ、halt (h1) ならヘッドの 2 つ右から大文字列を読み飛ばし、
    続く小文字列を読む。 -/
noncomputable def readCore10 (h : Ps) (p : Int) (t : Int → Sy) : Option (List Ch) :=
  match h with
  | .h0 => some []
  | .h1 =>
    match readRun decU10 t (p + 2) with
    | some r => readRun decL10 t (p + 2 + r.length)
    | none => none

noncomputable def readOut10 : Cfg St Ps Sy → Option (List Ch) := readVia readCore10

theorem readOut10_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    readOut10 (finCfg C vf mf rm) = some vf := by
  cases vf with
  | nil => rfl
  | cons c v =>
    show readCore10 .h1 ((RA C 0).length : Int) (tapeOf C 0 rm (c :: v)) = _
    have hL : tapeList C 0 rm (c :: v) =
        ((Sy.s0 :: RA C 0 ++ [Sy.s7] : List Sy) ++ rm.map up) ++ (c :: v).map U10_8.lo ++ [] := by
      simp [tapeList]
    have hU : ∀ c, decU10 (up c) = some c := by intro c; cases c <;> rfl
    have hLo : ∀ c, decL10 (U10_8.lo c) = some c := by intro c; cases c <;> rfl
    have h1 := readRun_of_list (dec := decU10) (t := tapeOf C 0 rm (c :: v)) (bk := Sy.s0)
      (fun _ => rfl) hU (Sy.s0 :: RA C 0 ++ [Sy.s7]) rm ((c :: v).map U10_8.lo)
      (by cases c <;> rfl) (by rw [hL]; simp) (p := ((RA C 0).length : Int) + 2) (by simp; omega)
    simp only [readCore10, h1]
    exact readRun_of_list (dec := decL10) (t := tapeOf C 0 rm (c :: v)) (bk := Sy.s0)
      (fun _ => rfl) hLo _ (c :: v) [] rfl hL
      (p := ((RA C 0).length : Int) + 2 + (rm.length : Int)) (by simp; omega)

/-- **読み戻し（URTM(10,8)）**。C が vf で停止すれば U10_8 はある配置 e で停止して `readOut10 e = some vf`、
    逆に U10_8 が e で停止すれば C は `readOut10 e` の文字列で停止する。 -/
theorem urtm10_8_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC C w) e ∧ readOut10 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut10 e = some vf) :=
  have h := urtm10_8_simulates_ctsh C w
  readout_of_sim C w _ (finCfg C) readOut10 (fun vf mf rm _ => readOut10_fin C vf mf rm)
    h.1 h.2.1

/-- (4,88) の読み戻し: 定理 A の記号を `KSym.base` で戻して (10,8) と同じく読む。 -/
noncomputable def readOut4_88 : Cfg KSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base readCore10)

theorem readOut4_88_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    readOut4_88 (enc T (canonOff T qs) (finCfg C vf mf rm)) = some vf := by
  rw [← readOut10_fin C vf mf rm]
  cases vf <;> exact readVia_lift (fun _ => rfl)

/-- **読み戻し（URTM(4,88)）**。 -/
theorem urtm4_88_readout (C : CTSH) (w : List Ch) :
    let T' := conv T qs ss
    let E := enc T (canonOff T qs)
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (encC C w)) e ∧ readOut4_88 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (encC C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut4_88 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, hF, hB, -⟩ := urtm4_88_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (finCfg C vf mf rm)) readOut4_88
    (fun vf mf rm _ => readOut4_88_fin C vf mf rm) hF hB

end U10

/-! ## 2. URTM(13,7) -/

section U13
open URTM.CTSH.U13_7

open URTM.Gen.K13_7 in
def dec13 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

open URTM.Gen.K13_7 in
noncomputable def readOut13 : Cfg St Ps Sy → Option (List Ch) := readOutG nm13.null nm13.halt dec13

open URTM.Gen.K13_7 in
theorem readOut13_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) : readOut13 (finCfg13 C vf mf rm) = some vf :=
  read_fin (by decide) (f := lo nm13) (by intro c; cases c <;> rfl) (bk := nm13.b) rfl (z := nm13.Y) rfl
    (fin := fun vf mf => finCfg nm13 C vf mf rm) (fun _ => rfl) (fun v => ⟨rfl, _,
      nm13.b :: RA nm13 C 0 ++ [nm13.dl], rm, fun _ => rfl, by simp [finList], by simp [finCfg]; omega⟩) h

open URTM.Gen.K13_7 in
/-- **読み戻し（URTM(13,7)）**。 -/
theorem urtm13_7_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC13 C w) e ∧ readOut13 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC13 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut13 e = some vf) :=
  have h := urtm13_7_simulates_ctsh C w
  readout_of_sim C w _ (finCfg13 C) readOut13 (readOut13_fin C) h.1 h.2.1

end U13

/-! ## 3. URTM(15,6) -/

/-- (15,6)(17,5)(7,65)(8,50) の停止配置（`U17_5.Core.finCfg`、印は $）から vf が読める。 -/
theorem read_finCore {St Ps Sy : Type} [DecidableEq Ps] (nm : U17_5.Core St Ps Sy)
    (dec : Sy → Option Ch) (hlo : ∀ c, dec (U17_5.Core.lo nm c) = some c) (hb : dec nm.b = none)
    (hz : dec nm.dl = none) (hne : nm.halt ≠ nm.null) (C : CTSH) (vf : List Ch) (mf : Nat)
    (rm : List Ch) (h : Halting C (vf, mf)) :
    readOutG nm.null nm.halt dec (U17_5.Core.finCfg nm C vf mf rm) = some vf :=
  read_fin hne hlo hb hz (fin := fun vf mf => U17_5.Core.finCfg nm C vf mf rm) (fun _ => rfl)
    (fun v => ⟨rfl, _, nm.b :: U17_5.Core.RA nm C 0 ++ [nm.b], rm, fun _ => rfl,
      by simp [U17_5.Core.finList], by simp [U17_5.Core.finCfg]; omega⟩) h

section U15
open URTM.CTSH.U15_6

open URTM.Gen.K15_6 in
def dec15 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

open URTM.Gen.K15_6 in
noncomputable def readOut15 : Cfg St Ps Sy → Option (List Ch) := readOutG nm15.null nm15.halt dec15

open URTM.Gen.K15_6 in
theorem readOut15_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) : readOut15 (finCfg15 C vf mf rm) = some vf :=
  read_finCore nm15.toCore dec15 (by intro c; cases c <;> rfl) rfl rfl (by decide) C vf mf rm h

open URTM.Gen.K15_6 in
/-- **読み戻し（URTM(15,6)）**。 -/
theorem urtm15_6_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC15 C w) e ∧ readOut15 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC15 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut15 e = some vf) :=
  have h := urtm15_6_simulates_ctsh C w
  readout_of_sim C w _ (finCfg15 C) readOut15 (readOut15_fin C) h.1 h.2.1

end U15

/-! ## 4. URTM(17,5) と URTM(7,65)・URTM(8,50) -/

section U17
open URTM.CTSH.U17_5

section
open URTM.Gen.K17_5

def dec17 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

noncomputable def readOut17 : Cfg St Ps Sy → Option (List Ch) := readOutG nm17.null nm17.halt dec17

theorem readOut17_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) : readOut17 (finCfg17 C vf mf rm) = some vf :=
  read_finCore nm17.toCore dec17 (by intro c; cases c <;> rfl) rfl rfl (by decide) C vf mf rm h

/-- **読み戻し（URTM(17,5)）**。 -/
theorem urtm17_5_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC17 C w) e ∧ readOut17 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC17 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut17 e = some vf) :=
  have h := urtm17_5_simulates_ctsh C w
  readout_of_sim C w _ (finCfg17 C) readOut17 (readOut17_fin C) h.1 h.2.1
end

section
open URTM.Gen.K17_5_b21 URTM.KStateB

def dec21 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

/-- (7,65) の読み戻し: 定理 B の記号を `KSym.base` で戻して (17,5) と同じく読む。 -/
noncomputable def readOut7_65 : Cfg BSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base (readCore nm21.null nm21.halt dec21))

theorem readOut7_65_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) :
    readOut7_65 (KStateB.enc T (canonBlk T qs 2 1) (canonOffB T qs 2 1) (finCfg nm21 C vf mf rm)) =
      some vf := by
  rw [← read_finCore nm21.toCore dec21 (by intro c; cases c <;> rfl) rfl rfl (by decide) C vf mf rm h]
  cases vf <;> exact readVia_lift (fun _ => rfl)

/-- **読み戻し（URTM(7,65)）**。 -/
theorem urtm7_65_readout (C : CTSH) (w : List Ch) :
    let T' := convB T qs ss 2 1
    let E := KStateB.enc T (canonBlk T qs 2 1) (canonOffB T qs 2 1)
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (encC nm21 C w)) e ∧ readOut7_65 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (encC nm21 C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut7_65 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, hF, hB, -⟩ := urtm7_65_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (finCfg nm21 C vf mf rm)) readOut7_65
    (readOut7_65_fin C) hF hB
end

section
open URTM.Gen.K17_5_b22 URTM.KStateB

def dec22 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

/-- (8,50) の読み戻し。 -/
noncomputable def readOut8_50 : Cfg BSt Ps (KSym Sy) → Option (List Ch) :=
  readVia (liftCore KSym.base (readCore nm22.null nm22.halt dec22))

theorem readOut8_50_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) :
    readOut8_50 (KStateB.enc T (canonBlk T qs 2 2) (canonOffB T qs 2 2) (finCfg nm22 C vf mf rm)) =
      some vf := by
  rw [← read_finCore nm22.toCore dec22 (by intro c; cases c <;> rfl) rfl rfl (by decide) C vf mf rm h]
  cases vf <;> exact readVia_lift (fun _ => rfl)

/-- **読み戻し（URTM(8,50)）**。 -/
theorem urtm8_50_readout (C : CTSH) (w : List Ch) :
    let T' := convB T qs ss 2 2
    let E := KStateB.enc T (canonBlk T qs 2 2) (canonOffB T qs 2 2)
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T' N (E (encC nm22 C w)) e ∧ readOut8_50 e = some vf) ∧
    (∀ N e, HaltsIn T' N (E (encC nm22 C w)) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut8_50 e = some vf) := by
  intro T' E
  obtain ⟨-, -, -, -, -, -, hF, hB, -⟩ := urtm8_50_simulates_ctsh C w
  exact readout_of_sim C w _ (fun vf mf rm => E (finCfg nm22 C vf mf rm)) readOut8_50
    (readOut8_50_fin C) hF hB
end

end U17

/-! ## 5. URTM(24,4) -/

section U24
open URTM.CTSH.U24_4

open URTM.Gen.K24_4 in
def dec24 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

open URTM.Gen.K24_4 in
noncomputable def readOut24 : Cfg St Ps Sy → Option (List Ch) := readOutG nm24.null nm24.halt dec24

open URTM.Gen.K24_4 in
theorem readOut24_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) : readOut24 (finCfg24 C vf mf rm) = some vf :=
  read_fin (by decide) (f := lo nm24) (by intro c; cases c <;> rfl) (bk := nm24.b) rfl (z := nm24.st) rfl
    (fin := fun vf mf => finCfg nm24 C vf mf rm) (fun _ => rfl) (fun v => ⟨rfl, _,
      nm24.b :: RA nm24 C 0 ++ [nm24.b], rm, fun _ => rfl, by simp [finList], by simp [finCfg]; omega⟩) h

open URTM.Gen.K24_4 in
/-- **読み戻し（URTM(24,4)）**。 -/
theorem urtm24_4_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC24 C w) e ∧ readOut24 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC24 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut24 e = some vf) :=
  have h := urtm24_4_simulates_ctsh C w
  readout_of_sim C w _ (finCfg24 C) readOut24 (readOut24_fin C) h.1 h.2.1

end U24

/-! ## 6. URTM(32,3) -/

section U32
open URTM.CTSH.U32_3

open URTM.Gen.K32_3 in
def dec32 : Sy → Option Ch
  | .s1 => some .Y
  | .s2 => some .N
  | _ => none

open URTM.Gen.K32_3 in
noncomputable def readOut32 : Cfg St Ps Sy → Option (List Ch) := readOutG nm32.null nm32.halt dec32

open URTM.Gen.K32_3 in
theorem readOut32_fin (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch)
    (h : Halting C (vf, mf)) : readOut32 (finCfg32 C vf mf rm) = some vf :=
  read_fin (by decide) (f := lo nm32) (by intro c; cases c <;> rfl) (bk := nm32.b) rfl (z := nm32.b) rfl
    (fin := fun vf mf => finCfg nm32 C vf mf rm) (fun _ => rfl) (fun v => ⟨rfl, _,
      nm32.b :: RA nm32 C 0 ++ [nm32.b], rm, fun _ => rfl, by simp [finList], by simp [finCfg]; omega⟩) h

open URTM.Gen.K32_3 in
/-- **読み戻し（URTM(32,3)）**。 -/
theorem urtm32_3_readout (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (encC32 C w) e ∧ readOut32 e = some vf) ∧
    (∀ N e, HaltsIn T N (encC32 C w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut32 e = some vf) :=
  have h := urtm32_3_simulates_ctsh C w
  readout_of_sim C w _ (finCfg32 C) readOut32 (readOut32_fin C) h.1 h.2.1

end U32

end URTM.CTSH.Readout
