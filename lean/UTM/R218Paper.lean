/-
  Rogozhin の UTM(2,18): 原典 §3 の 2-tag 系の例での照合と、主定理が空でないことの確認。

  例（原典 p. 220）: T1 は a1 → a2 a1 a3、a2 → a1、a3 → STOP、初期語 a2 a1 a1 で
  a2a1a1 ⊢ a1a1 ⊢ a2a1a3 ⊢ a3a1（停止）。原典には UTM(2,18) 上の実行例は無い。
  N1 = 1, N2 = 5, N3 = 7。左の符号 P3 P2 P1 P0 は `tools/rogozhin_sim.py` の `enc218` と同じ文字列
  （←c₁←c₁ · bb1 · bb1^7 1b1 1b1^5 · bb）、語の符号は 1^5 c 1 c 1 c。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R218

namespace UTM.R218.Paper

open URTM URTM.KState URTM.CTSH.Sim
open UTM.R218 UTM.R218.Tag Sy St
open UTM.KR39 (Tag)

def T1 : Tag := ⟨[[2, 1, 3], [1]]⟩

theorem T1_valid : T1.Valid := by
  intro i h1 h2
  have : i = 1 ∨ i = 2 := by simp [UTM.KR39.Tag.n, T1] at h2; omega
  rcases this with rfl | rfl <;> simp [UTM.KR39.Tag.prod, T1, UTM.KR39.Tag.symOk, UTM.KR39.Tag.n]

theorem T1_N : [Nv T1 1, Nv T1 2, Nv T1 3] = [1, 5, 7] := by decide

abbrev o (n : Nat) : List Sy := List.replicate n Sy.one

/-- 左の符号（原典 p. 236 の P_i の式の字義どおりの書き下し）。 -/
theorem T1_encP : encP T1 =
    [Lc1, Lc1] ++ [b, b, Sy.one] ++ ([b, b] ++ o 7 ++ [Sy.one, b, Sy.one, Sy.one, b] ++ o 5) ++ [b, b] := by
  decide

theorem T1_encS : encS T1 [2, 1, 1] = o 5 ++ [c, Sy.one, c, Sy.one, c] := by decide

theorem T1_halts : T1.HaltsIn 3 [2, 1, 1] [3, 1] := by
  refine ⟨.cons (.mk 2 1 [1] (by decide) (by decide)) (.cons (.mk 1 1 [] (by decide) (by decide))
    (.cons (.mk 2 1 [3] (by decide) (by decide)) (.refl _))), .inr (by decide)⟩

/-- 到達する語は a2a1a1, a1a1, a2a1a3, a3a1 だけ（どれも長さ 2 以上）。 -/
theorem T1_reach : ∀ m w', T1.StepN m [2, 1, 1] w' →
    w' ∈ [[2, 1, 1], [1, 1], [2, 1, 3], [3, 1]] := by
  have hcl : ∀ x ∈ ([[2, 1, 1], [1, 1], [2, 1, 3], [3, 1]] : List (List Nat)), ∀ y, T1.Step x y →
      y ∈ ([[2, 1, 1], [1, 1], [2, 1, 3], [3, 1]] : List (List Nat)) := by
    intro x hx y hs
    cases hs with
    | mk a b' s h1 h2 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have hn : T1.n = 2 := rfl
      rcases hx with h | h | h | h <;> simp only [List.cons.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl⟩ := h <;> first | omega | decide
  have gen : ∀ m x w', T1.StepN m x w' → x ∈ ([[2, 1, 1], [1, 1], [2, 1, 3], [3, 1]] : List (List Nat)) →
      w' ∈ ([[2, 1, 1], [1, 1], [2, 1, 3], [3, 1]] : List (List Nat)) := by
    intro m x w' h
    induction h with
    | refl => exact id
    | cons hs _ ih => exact fun hx => ih (hcl _ hx _ hs)
  intro m w' h
  exact gen m _ w' h (by simp)

theorem T1_hlen : ∀ m w', T1.StepN m [2, 1, 1] w' → 2 ≤ w'.length := by
  intro m w' h
  have := T1_reach m w' h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- UTM(2,18) は原典の初期配置 `init T1 [2, 1, 1]` から停止し、停止配置のテープから停止語 a3 a1 が読める。 -/
theorem T1_U : ∃ N L, 3 ≤ N ∧ URTM.KState.HaltsIn U N (init T1 [2, 1, 1]) (K q1 [] L) ∧
    readout T1 L = [3, 1] := by
  obtain ⟨h, -, -⟩ := r218_universal T1_valid (w := [2, 1, 1])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩) T1_hlen
  exact h 3 _ T1_halts

end UTM.R218.Paper
