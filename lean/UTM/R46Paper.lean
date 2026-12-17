/-
  Rogozhin の UTM(4,6): 小さな型 T₂ の系での照合と、主定理が空でないことの確認。

  原典（TCS 168, 1996, §8）には UTM(4,6) 上の実行例が無いので、ここでは型 T₂ の小さな系
  a1 → a2 a2 a3、a2 → a2 a2、a3 → STOP（n = 2）と語 a1 a1 を使う（a1 a1 ⊢ a2 a2 a3 ⊢ a3 a2 a2 で停止）。
  N1 = 1, N2 = 7, N3 = 11。左の符号 P3 P2 P1 P0 は `tools/rogozhin_sim.py` の `enc46` と同じ文字列
  （←b b · b1b1^7bb · b1b1^{11}bb1^7bb1^6 · b）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R46

namespace UTM.R46.Paper

open URTM URTM.KState URTM.CTSH.Sim
open UTM.R46 UTM.R46.Tag Sy St
open UTM.KR39 (Tag)

def T2ex : Tag := ⟨[[2, 2, 3], [2, 2]]⟩

theorem T2ex_valid : T2ex.Valid := by
  intro i h1 h2
  have : i = 1 ∨ i = 2 := by simp [UTM.KR39.Tag.n, T2ex] at h2; omega
  rcases this with rfl | rfl <;> simp [UTM.KR39.Tag.prod, T2ex, UTM.KR39.Tag.symOk, UTM.KR39.Tag.n]

theorem T2ex_T2 : IsT2 T2ex := by
  refine ⟨by decide, by decide, ?_⟩
  intro i h1 h2
  have : i = 1 := by simp [UTM.KR39.Tag.n, T2ex] at h2; omega
  subst this; exact ⟨[3], by decide, by decide⟩

theorem T2ex_N : [Nv T2ex 1, Nv T2ex 2, Nv T2ex 3] = [1, 7, 11] := by decide

abbrev o (n : Nat) : List Sy := List.replicate n Sy.one

/-- 左の符号（原典 p. 231 の P_i の式の字義どおりの書き下し）。 -/
theorem T2ex_encP : encP T2ex =
    [Lb, b] ++ ([b, Sy.one, b] ++ o 7 ++ [b, b]) ++
      ([b, Sy.one, b] ++ o 11 ++ [b, b] ++ o 7 ++ [b, b] ++ o 6) ++ [b] := by decide

theorem T2ex_encS : encS T2ex [1, 1] = [Sy.one, c, Sy.one] := by decide

theorem T2ex_halts : T2ex.HaltsIn 2 [1, 1] [3, 2, 2] := by
  refine ⟨.cons (.mk 1 1 [] (by decide) (by decide)) (.cons (.mk 2 2 [3] (by decide) (by decide)) (.refl _)),
    .inr (by decide)⟩

/-- UTM(4,6) は `init T2ex [1, 1]` から停止し、停止配置のテープから β a_{n+1} = a2 a3 が読める
    （停止語 a3 a2 a2 の 2 文字目 a2 は跡に併合される）。 -/
theorem T2ex_U : ∃ N L, 2 ≤ N ∧ URTM.KState.HaltsIn U N (init T2ex [1, 1]) (K q3 [] L) ∧
    readout T2ex L = [2, 3] := by
  obtain ⟨h, -, -⟩ := r46_universal_T2 T2ex_valid T2ex_T2 (w := [1, 1])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩) (by decide)
  exact h 2 _ T2ex_halts

end UTM.R46.Paper
