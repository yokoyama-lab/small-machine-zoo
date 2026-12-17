/-
  生成物（tools/gen_rogozhin_lean.py が、原典の表を 2 人が独立に書き写して一致した TSV から書き出した）。
  手で編集しない。Rogozhin, TCS 168 (1996), p. 232 の UTM(4,6)。記号 0（空白 `z`）, 1, b, ←b（`Lb`）, →b（`Rb`）, c。
  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import URTM.KState

namespace UTM.R46

open URTM URTM.KState

/-- テープ記号（空白は `z`）。 -/
inductive Sy where
  | z | one | b | Lb | Rb | c
  deriving DecidableEq, Repr

inductive St where
  | q1 | q2 | q3 | q4
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- UTM(4,6) の表（原典の表の並び。22 規則）。 -/
def U : Machine St Empty Sy :=
  [ R q1 Sy.one Sy.Lb .L q1,
    R q1 Sy.b Sy.Rb .R q1,
    R q1 Sy.Rb Sy.b .L q1,
    R q1 Sy.Lb Sy.z .R q1,
    R q1 Sy.z Sy.Lb .L q1,
    R q1 Sy.c Sy.z .R q4,
    R q2 Sy.one Sy.z .R q2,
    R q2 Sy.b Sy.Rb .L q3,
    R q2 Sy.Rb Sy.Lb .R q2,
    R q2 Sy.Lb Sy.Rb .L q2,
    R q2 Sy.z Sy.one .L q2,
    R q2 Sy.c Sy.b .R q2,
    R q3 Sy.one Sy.one .R q3,
    R q3 Sy.b Sy.Lb .R q4,
    R q3 Sy.Rb Sy.b .R q3,
    R q3 Sy.z Sy.c .R q1,
    R q3 Sy.c Sy.one .R q1,
    R q4 Sy.one Sy.z .R q4,
    R q4 Sy.b Sy.c .L q2,
    R q4 Sy.Rb Sy.Lb .R q4,
    R q4 Sy.z Sy.c .L q2,
    R q4 Sy.c Sy.b .R q4 ]

theorem U_length : U.length = 22 := rfl

theorem U_det : Deterministic U := by decide

/-- 状態と記号の全組。 -/
def pairs : List (St × Sy) :=
  [q1, q2, q3, q4].flatMap fun p => [Sy.z, Sy.one, Sy.b, Sy.Lb, Sy.Rb, Sy.c].map fun s => (p, s)

/-- 規則の無い組（停止）は (q3, b<), (q4, b<) だけ。 -/
theorem only_halt : (∀ r ∈ U, ¬ ((r.p = q3 ∧ r.s = Sy.Lb) ∨ (r.p = q4 ∧ r.s = Sy.Lb))) ∧
    ∀ ps ∈ pairs, (ps ≠ (q3, Sy.Lb) ∧ ps ≠ (q4, Sy.Lb)) → ∃ r ∈ U, r.p = ps.1 ∧ r.s = ps.2 := by decide

end UTM.R46
