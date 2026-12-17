/-
  Kudlek–Rogozhin の UTM(3,9): 原典 §4 の例との照合と、主定理の公理の確認。

  例（原典 §4, p. 316）: A = {a1, a2, a3, a4}、α1 = a2 a1 a3, α2 = a3, α3 = a1 a2（a4 が停止記号）。
  N1 = 1, N2 = 9, N3 = 13, N4 = 19。P0 = b, P1 = b1bbb1^13 bb1bb1^9, P2 = b1bbb1^13,
  P3 = b1bbb1^9 bb1, P4 = →1 b。語 a3 a2 a1 a3 a2 が a1 a3 a2 a1 a2 に変わる 1 ステップ。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.KR39

namespace UTM.KR39.Paper

open URTM URTM.KState URTM.CTSH.Sim
open UTM.KR39 UTM.KR39.Tag Sy St Ab

/-- 原典 §4 の 2-tag 系。 -/
def T1 : Tag := ⟨[[2, 1, 3], [3], [1, 2]]⟩

theorem T1_valid : T1.Valid := by
  intro i h1 h2
  have : i = 1 ∨ i = 2 ∨ i = 3 := by simp [Tag.n, T1] at h2; omega
  rcases this with rfl | rfl | rfl <;> simp [Tag.prod, T1, Tag.symOk, Tag.n]

/-- N1 … N4（原典: 1, 9, 13, 19）。 -/
theorem T1_N : [T1.Nv 1, T1.Nv 2, T1.Nv 3, T1.Nv 4] = [1, 9, 13, 19] := by decide

abbrev o (n : Nat) : List Sy := List.replicate n Sy.one

/-- 左の符号 P4 P3 P2 P1 P0 が原典の文字列 →1 b · b1bbb1^9 bb1 · b1bbb1^13 · b1bbb1^13 bb1bb1^9 · b と一致。 -/
theorem T1_encP : encP T1 =
    [R1, b] ++ ([b, Sy.one, b, b, b] ++ o 9 ++ [b, b, Sy.one]) ++ ([b, Sy.one, b, b, b] ++ o 13) ++
      ([b, Sy.one, b, b, b] ++ o 13 ++ [b, b, Sy.one, b, b] ++ o 9) ++ [b] := by decide

/-- 語 a3 a2 a1 a3 a2 の符号 S = c1^13 c1^9 c1 c1^13 c1^9。 -/
theorem T1_encS : encS T1 [3, 2, 1, 3, 2] =
    [c] ++ o 13 ++ [c] ++ o 9 ++ [c, Sy.one, c] ++ o 13 ++ [c] ++ o 9 := by decide

/-- 例の 1 ステップ: a3 a2 a1 a3 a2 ⊢ a1 a3 a2 a1 a2。 -/
theorem T1_step : T1.Step [3, 2, 1, 3, 2] [1, 3, 2, 1, 2] := .mk 3 2 [1, 3, 2] (by decide) (by decide)

/-- UTM(3,9) は原典の初期配置（終端の印 c と →c のどちらでも）から、例の 1 ステップを 1 サイクルで模倣する。
    サイクルの後、R の領域は 1^{0 + N3 + N2 + 2} = 1^24（原典の図の最後の 2 行は 1^23・1^24 と書く。
    数え方の違いは docs/17 を参照）。 -/
theorem T1_U (E : Sy) (hE : E = c ∨ E = Rc) :
    Reach1 (initE T1 [3, 2, 1, 3, 2] E) (Cyc T1 24 [1, 3, 2, 1, 2] Rc) := by
  rw [initE_eq]
  exact step_sim_cons T1_valid [1, 3, 2] (r := 3) (s := 2) (by decide) (by decide) 0 hE

end UTM.KR39.Paper
