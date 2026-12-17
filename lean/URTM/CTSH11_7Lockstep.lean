/-
  **T22**: URTM(11,7) の主定理 `urtm11_7_simulates_ctsh` を、並走の塗り替えの一般定理
  `URTM.Lockstep.recolor_simulates`（Lockstep.lean）から証明し直す。新しい定理
  `urtm11_7_simulates_ctsh_lockstep` の文は元の定理と同じ（`same_statement` が型の一致を `rfl` で確かめる）。
  元の証明（CTSH11_7.lean）はそのまま残す。

  使うもの:
  * 親: Morita の URTM(13,7) の主定理 `urtm13_7_simulates_ctsh`（表 `T`、初期配置 `encC13`、停止配置 `finCfg13`）。
  * 子: `T11`（決定性 `hD11`、停止配置 `finCfg11` が停止していること `finCfg11_halted`）と状態の併合 `mu`。
  * 塗り替え `P11`: ゾーンは 5 つ。C（塗り替えない）、DY（右へ読む。y を N に。y n $ を通り Y で C に戻る。
    case_y_1・case_y_2 の右側）、DcY・DcN（左へ読む。y を N に、n を N に。b で C に戻る。copy_c_1〜3 の左側）、
    X（死んだゾーン）。
  * 許される抽象状態の表 `adm11`（98 個）。親の表から、最大不動点で刈ったうえで初期状態から前向きに
    集めたもの（scratchpad の z11b.py。検査は Lean の `check11` が `decide +kernel` で行うので、作り方は信頼しない）。

  個々の掃引の補題も、`rep` の形の不変量も使わない。表に依るのは `check11`（有限の検査）と、
  初期配置・停止配置の読み戻し（`init11`・`fin11`）だけ。

  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.Lockstep
import URTM.CTSH11_7

namespace URTM.CTSH.U11_7L

open URTM URTM.KState URTM.CTSH URTM.Gen.K13_7 URTM.Lockstep
open URTM.CTSH.U13_7 (lo nm13 encC13 finCfg13 urtm13_7_simulates_ctsh)
open URTM.CTSH.U11_7 (T11 hD11 mu gYN gnN loN finCfg11 encC11 finCfg11_halted)

/-! ## 1. 塗り替え -/

inductive Zn where
  | C | DY | DcY | DcN | X
  deriving DecidableEq, Repr

/-- 右へ読み進めるときの遷移（DY: y n $ はそのまま、Y で C へ、他は死ぬ）。 -/
def dR11 : Zn → Sy → Zn
  | .C, _ => .C
  | .DY, .s1 => .DY
  | .DY, .s2 => .DY
  | .DY, .s6 => .DY
  | .DY, .s3 => .C
  | _, _ => .X

/-- 左へ読み進めるときの遷移（DcY・DcN: b で C へ、他はそのまま）。 -/
def dL11 : Zn → Sy → Zn
  | .C, _ => .C
  | .DcY, .s0 => .C
  | .DcY, _ => .DcY
  | .DcN, .s0 => .C
  | .DcN, _ => .DcN
  | _, _ => .X

/-- 各ゾーンでの記号の写像。 -/
def f11 : Zn → Sy → Sy
  | .DY, x => gYN x
  | .DcY, x => gYN x
  | .DcN, x => gnN x
  | _, x => x

def ok11 : Zn → Bool
  | .X => false
  | _ => true

def P11 : Paint Sy Sy Zn := ⟨dR11, dL11, f11, ok11⟩

def syms11 : List Sy := [.s0, .s1, .s2, .s3, .s4, .s5, .s6]
def zs11 : List Zn := [.DY, .DcY, .DcN, .C, .X]

theorem syms11_all : ∀ y, y ∈ syms11 := by intro y; cases y <;> decide

/-- 許される抽象状態（状態, zl, zh, ヘッドの記号, zr）。 -/
def adm11 : List (Tgt St Ps × Zn × Zn × Sy × Zn) := [
  (.go .q0, .C, .C, .s0, .C),
  (.go .q0, .C, .C, .s1, .C),
  (.go .q0, .C, .C, .s2, .C),
  (.go .q0, .C, .C, .s3, .C),
  (.go .q0, .C, .C, .s4, .C),
  (.go .q0, .C, .C, .s5, .C),
  (.go .q0, .C, .C, .s6, .C),
  (.halt .h0, .C, .DY, .s0, .C),
  (.go .q1, .C, .C, .s0, .DY),
  (.go .q1, .C, .C, .s1, .DY),
  (.go .q1, .C, .C, .s2, .DY),
  (.go .q1, .C, .C, .s3, .DY),
  (.go .q1, .C, .C, .s4, .DY),
  (.go .q1, .C, .C, .s5, .DY),
  (.go .q1, .C, .C, .s6, .DY),
  (.go .q3, .C, .C, .s0, .C),
  (.go .q3, .C, .C, .s1, .C),
  (.go .q3, .C, .C, .s2, .C),
  (.go .q3, .C, .C, .s3, .C),
  (.go .q3, .C, .C, .s4, .C),
  (.go .q3, .C, .C, .s5, .C),
  (.go .q3, .C, .C, .s6, .C),
  (.halt .h1, .C, .DY, .s0, .DY),
  (.go .q2, .C, .DY, .s1, .DY),
  (.go .q2, .C, .DY, .s2, .DY),
  (.go .q2, .C, .DY, .s3, .C),
  (.go .q2, .C, .DY, .s6, .DY),
  (.go .q4, .C, .C, .s0, .C),
  (.go .q4, .C, .C, .s1, .C),
  (.go .q4, .C, .C, .s2, .C),
  (.go .q4, .C, .C, .s3, .C),
  (.go .q4, .C, .C, .s4, .C),
  (.go .q4, .C, .C, .s5, .C),
  (.go .q4, .C, .C, .s6, .C),
  (.go .q3, .C, .C, .s3, .DY),
  (.go .q3, .C, .C, .s4, .DY),
  (.go .q12, .DcY, .C, .s0, .C),
  (.go .q12, .C, .C, .s1, .C),
  (.go .q12, .C, .C, .s2, .C),
  (.go .q12, .DcY, .C, .s3, .C),
  (.go .q12, .DcY, .C, .s4, .C),
  (.go .q12, .C, .C, .s5, .C),
  (.go .q12, .C, .C, .s6, .C),
  (.go .q5, .DcY, .C, .s0, .C),
  (.go .q5, .DcY, .C, .s1, .C),
  (.go .q5, .DcY, .C, .s2, .C),
  (.go .q5, .DcY, .C, .s3, .C),
  (.go .q5, .DcY, .C, .s4, .C),
  (.go .q5, .DcY, .C, .s5, .C),
  (.go .q5, .DcY, .C, .s6, .C),
  (.go .q8, .DcN, .C, .s0, .C),
  (.go .q8, .DcN, .C, .s1, .C),
  (.go .q8, .DcN, .C, .s2, .C),
  (.go .q8, .DcN, .C, .s3, .C),
  (.go .q8, .DcN, .C, .s4, .C),
  (.go .q8, .DcN, .C, .s5, .C),
  (.go .q8, .DcN, .C, .s6, .C),
  (.go .q11, .DcY, .C, .s0, .C),
  (.go .q11, .C, .C, .s1, .C),
  (.go .q11, .C, .C, .s2, .C),
  (.go .q11, .C, .C, .s3, .C),
  (.go .q11, .C, .C, .s4, .C),
  (.go .q11, .C, .C, .s5, .C),
  (.go .q11, .C, .C, .s6, .C),
  (.go .q12, .C, .C, .s0, .C),
  (.go .q12, .C, .C, .s3, .C),
  (.go .q12, .C, .C, .s4, .C),
  (.go .q6, .DcY, .C, .s0, .C),
  (.go .q6, .DcY, .C, .s1, .C),
  (.go .q6, .DcY, .C, .s2, .C),
  (.go .q6, .DcY, .C, .s3, .C),
  (.go .q6, .DcY, .C, .s4, .C),
  (.go .q6, .DcY, .C, .s5, .C),
  (.go .q6, .DcY, .C, .s6, .C),
  (.go .q7, .C, .DcY, .s0, .C),
  (.go .q7, .DcY, .DcY, .s1, .C),
  (.go .q7, .DcY, .DcY, .s2, .C),
  (.go .q7, .DcY, .DcY, .s3, .C),
  (.go .q7, .DcY, .DcY, .s4, .C),
  (.go .q7, .DcY, .DcY, .s5, .C),
  (.go .q7, .DcY, .DcY, .s6, .C),
  (.go .q9, .DcN, .C, .s0, .C),
  (.go .q9, .DcN, .C, .s1, .C),
  (.go .q9, .DcN, .C, .s2, .C),
  (.go .q9, .DcN, .C, .s3, .C),
  (.go .q9, .DcN, .C, .s4, .C),
  (.go .q9, .DcN, .C, .s5, .C),
  (.go .q9, .DcN, .C, .s6, .C),
  (.go .q10, .C, .DcN, .s0, .C),
  (.go .q10, .DcN, .DcN, .s1, .C),
  (.go .q10, .DcN, .DcN, .s2, .C),
  (.go .q10, .DcN, .DcN, .s3, .C),
  (.go .q10, .DcN, .DcN, .s4, .C),
  (.go .q10, .DcN, .DcN, .s5, .C),
  (.go .q10, .DcN, .DcN, .s6, .C),
  (.go .q11, .C, .C, .s0, .C),
  (.go .q7, .DcY, .DcY, .s4, .DY),
  (.go .q10, .DcN, .DcN, .s4, .DY) ]

/-! ## 2. 有限の検査 -/

/-- 親の 59 本の各規則と、それが働く `adm11` の各抽象状態で、塗り替えた規則が `T11` にあり、行き先が `adm11` に入る。 -/
theorem check11 : check P11 mu T T11 syms11 zs11 adm11 = true := by decide +kernel

/-! ## 3. 初期配置と停止配置 -/

theorem dR11_C : ∀ x, P11.dR .C x = .C := fun x => by cases x <;> rfl
theorem dL11_C : ∀ x, P11.dL .C x = .C := fun x => by cases x <;> rfl
theorem f11_blank : ∀ z, P11.f z .s0 = .s0 := fun z => by cases z <;> rfl

theorem paint_C {zh : Zn} (c : Cfg St Ps Sy) (hh : P11.f zh (c.tape c.pos) = c.tape c.pos) :
    (paint P11 mu .C zh .C c).tape = c.tape := by
  funext k
  simp only [paint, walkR_fix P11 dR11_C, walkL_fix P11 dL11_C]
  by_cases h1 : k = c.pos
  · rw [if_pos h1, h1]; exact hh
  · rw [if_neg h1]; split <;> rfl

theorem adm_q0 : ∀ h, (Tgt.go St.q0, Zn.C, Zn.C, h, Zn.C) ∈ adm11 := by
  intro h; cases h <;> decide

theorem adm_h0 : ∀ s ∈ adm11, s.1 = .halt .h0 → s.2 = (.C, .DY, .s0, .C) := by decide
theorem adm_h1 : ∀ s ∈ adm11, s.1 = .halt .h1 → s.2 = (.C, .DY, .s0, .DY) := by decide

/-- 初期配置: 子の初期配置は親のものを塗り替えない（ゾーンはすべて C）。 -/
theorem init11 (C : CTSH) (w : List Ch) : Rel P11 mu adm11 (encC13 C w) (encC11 C w) := by
  refine ⟨.C, .C, .C, adm_q0 _, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · rw [walkR_fix P11 dR11_C]; rfl
  · rw [walkL_fix P11 dL11_C]; rfl
  · exact cfg_ext rfl rfl (paint_C _ rfl).symm

theorem mapR_C : ∀ L : List Sy, mapR P11 .C L = L
  | [] => rfl
  | x :: L => by simp only [mapR, dR11_C, mapR_C L]; rfl

theorem mapL_C : ∀ L : List Sy, mapL P11 .C L = L
  | [] => rfl
  | x :: L => by simp only [mapL, dL11_C, mapL_C L]; rfl

theorem mapR_DY_lo : ∀ (rm : List Ch) (R : List Sy),
    mapR P11 .DY (rm.map (lo nm13) ++ R) = rm.map loN ++ mapR P11 .DY R
  | [], _ => rfl
  | .Y :: rm, R => by
    show P11.f .DY .s1 :: mapR P11 (P11.dR .DY .s1) (rm.map (lo nm13) ++ R) = _
    rw [show P11.dR .DY .s1 = .DY from rfl, mapR_DY_lo rm R]; rfl
  | .N :: rm, R => by
    show P11.f .DY .s2 :: mapR P11 (P11.dR .DY .s2) (rm.map (lo nm13) ++ R) = _
    rw [show P11.dR .DY .s2 = .DY from rfl, mapR_DY_lo rm R]; rfl

/-- halt の停止配置の右側（$ · ϕ₁(rm) · Y · ϕ₁(v)）の塗り替え。 -/
theorem mapR_fin (rm v : List Ch) :
    mapR P11 .DY (Sy.s6 :: rm.map (lo nm13) ++ Sy.s3 :: v.map (lo nm13)) =
      Sy.s6 :: rm.map loN ++ Sy.s3 :: v.map (lo nm13) := by
  show P11.f .DY .s6 :: mapR P11 (P11.dR .DY .s6) (rm.map (lo nm13) ++ Sy.s3 :: v.map (lo nm13)) = _
  rw [show P11.dR .DY .s6 = .DY from rfl, mapR_DY_lo]
  show _ :: (_ ++ (P11.f .DY .s3 :: mapR P11 (P11.dR .DY .s3) (v.map (lo nm13)))) = _
  rw [show P11.dR .DY .s3 = .C from rfl, mapR_C]; rfl

/-- 停止配置: 親の停止配置の塗り替えは `finCfg11`（halt では ϕ₁(rm) の y が N になる）。 -/
theorem fin11 (C : CTSH) :
    ∀ vf mf rm e', Rel P11 mu adm11 (finCfg13 C vf mf rm) e' → e' = finCfg11 C vf mf rm := by
  rintro vf mf rm e' ⟨zl, zh, zr, hadm, -, rfl⟩
  cases vf with
  | nil =>
    have h := adm_h0 _ hadm rfl
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, hh, rfl⟩ := h
    exact cfg_ext rfl rfl (paint_C _ (by rw [hh]; rfl))
  | cons c v =>
    have h := adm_h1 _ hadm rfl
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    have e1 : finCfg13 C (c :: v) mf rm =
        { st := .halt .h1, pos := (nm13.b :: U13_7.Hi nm13 C 0).length,
          tape := Sim.tp Sy.s0 ((nm13.b :: U13_7.Hi nm13 C 0) ++ Sy.s0 ::
            (Sy.s6 :: rm.map (lo nm13) ++ Sy.s3 :: v.map (lo nm13))) } := by
      simp [finCfg13, U13_7.finCfg, U13_7.finList, U13_7.RA, Sim.RA_zero, nm13]
    rw [e1, paint_zip P11 f11_blank, mapR_fin, mapL_C, List.reverse_reverse,
      show P11.f .DY .s0 = .s0 from rfl]
    refine cfg_ext rfl (by simp [finCfg11, U13_7.RA, Sim.RA_zero]) ?_
    show Sim.tp Sy.s0 _ = Sim.tp Sy.s0 _
    congr 1
    simp [U11_7.finList11, U13_7.RA, Sim.RA_zero, nm13]

/-! ## 4. 主定理（一般定理経由） -/

/-- **URTM(11,7) は任意の CTSH を模倣する**（`urtm11_7_simulates_ctsh` と同じ文。証明は一般定理
    `recolor_simulates` に、親 (13,7) の主定理、検査 `check11`、初期配置 `init11`、停止配置 `fin11` を渡すだけ）。 -/
theorem urtm11_7_simulates_ctsh_lockstep (C : CTSH) (w : List Ch) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T11 N (encC11 C w) (finCfg11 C vf mf rm)) ∧
    (∀ N e, HaltsIn T11 N (encC11 C w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = finCfg11 C vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T11 N (encC11 C w) e)) :=
  recolor_simulates P11 syms11_all check11 hD11 (init11 C w) (fin11 C) (finCfg11_halted C)
    (urtm13_7_simulates_ctsh C w)

/-- 新しい定理の文は元の定理の文と同じ（型が定義として一致しなければ、この `rfl` は通らない）。 -/
theorem same_statement :
    @URTM.CTSH.U11_7.urtm11_7_simulates_ctsh = @urtm11_7_simulates_ctsh_lockstep := rfl

end URTM.CTSH.U11_7L
