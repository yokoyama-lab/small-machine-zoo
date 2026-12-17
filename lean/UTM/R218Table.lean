/-
  生成物（tools/gen_rogozhin_lean.py が、原典の表を 2 人が独立に書き写して一致した TSV から書き出した）。
  手で編集しない。Rogozhin, TCS 168 (1996), p. 237 の UTM(2,18)。空白は ←1（`L1`）。←x は `Lx`、→x は `Rx`、添字 1 は末尾の `1`（←1₁ = `L11`、→b₁ = `Rb1`）、b₂ b₃ c₂ は `b2` `b3` `c2`。
  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import URTM.KState

namespace UTM.R218

open URTM URTM.KState

/-- テープ記号（空白は `L1`）。 -/
inductive Sy where
  | L1 | one | R1 | L11 | R11 | b | Lb | Rb | Lb1 | Rb1 | b2 | b3 | c | Lc | Rc | Lc1 | Rc1 | c2
  deriving DecidableEq, Repr

inductive St where
  | q1 | q2
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- UTM(2,18) の表（原典の表の並び。35 規則）。 -/
def U : Machine St Empty Sy :=
  [ R q1 Sy.one Sy.c2 .L q1,
    R q1 Sy.R1 Sy.L11 .R q1,
    R q1 Sy.L1 Sy.c2 .L q1,
    R q1 Sy.R11 Sy.one .R q1,
    R q1 Sy.L11 Sy.R11 .L q1,
    R q1 Sy.b Sy.Lb .R q1,
    R q1 Sy.Rb Sy.Lb1 .R q1,
    R q1 Sy.Lb Sy.b .L q1,
    R q1 Sy.Rb1 Sy.b .R q1,
    R q1 Sy.Lb1 Sy.Rb1 .L q1,
    R q1 Sy.b2 Sy.b3 .L q2,
    R q1 Sy.b3 Sy.Rb1 .L q2,
    R q1 Sy.c Sy.R1 .L q2,
    R q1 Sy.Rc Sy.Lc .R q1,
    R q1 Sy.Lc Sy.Rc1 .L q1,
    R q1 Sy.Rc1 Sy.Lc1 .R q2,
    R q1 Sy.c2 Sy.L1 .R q1,
    R q2 Sy.one Sy.L1 .R q2,
    R q2 Sy.R1 Sy.L1 .R q2,
    R q2 Sy.L1 Sy.R1 .L q2,
    R q2 Sy.R11 Sy.L11 .R q2,
    R q2 Sy.L11 Sy.one .L q2,
    R q2 Sy.b Sy.b2 .R q1,
    R q2 Sy.Rb Sy.Lb .R q2,
    R q2 Sy.Lb Sy.Rb .L q2,
    R q2 Sy.Rb1 Sy.Lb1 .R q2,
    R q2 Sy.Lb1 Sy.Rb .L q2,
    R q2 Sy.b2 Sy.b .R q1,
    R q2 Sy.b3 Sy.Lb1 .R q2,
    R q2 Sy.c Sy.Lc .R q2,
    R q2 Sy.Rc Sy.Lc .R q2,
    R q2 Sy.Lc Sy.Rc .L q2,
    R q2 Sy.Rc1 Sy.c2 .R q2,
    R q2 Sy.Lc1 Sy.c2 .L q1,
    R q2 Sy.c2 Sy.c .L q2 ]

theorem U_length : U.length = 35 := rfl

theorem U_det : Deterministic U := by decide

/-- 状態と記号の全組。 -/
def pairs : List (St × Sy) :=
  [q1, q2].flatMap fun p => [Sy.L1, Sy.one, Sy.R1, Sy.L11, Sy.R11, Sy.b, Sy.Lb, Sy.Rb, Sy.Lb1, Sy.Rb1, Sy.b2, Sy.b3, Sy.c, Sy.Lc, Sy.Rc, Sy.Lc1, Sy.Rc1, Sy.c2].map fun s => (p, s)

/-- 規則の無い組（停止）は (q1, c_1<) だけ。 -/
theorem only_halt : (∀ r ∈ U, ¬ ((r.p = q1 ∧ r.s = Sy.Lc1))) ∧
    ∀ ps ∈ pairs, (ps ≠ (q1, Sy.Lc1)) → ∃ r ∈ U, r.p = ps.1 ∧ r.s = ps.2 := by decide

end UTM.R218
