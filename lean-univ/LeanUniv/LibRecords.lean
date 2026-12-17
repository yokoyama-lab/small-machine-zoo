/-
  **ライブラリ L4 の記録点との接続**（`docs/LIBRARY_ROADMAP.md` の L4）。

  `STATUS.md`（2026-11-08）の既知の非支配点 13 点が、すべて `Realized`（`Lib/Size.lean`）であることを、
  既存の存在定理（層 1）から示す。存在定理の文は `Realized m n` の定義そのものなので、ここでは名前を並べるだけで、
  新しい証明は無い。あわせて、13 点が互いに支配しあわないこと（`decide`）と、どれかの点より右上の点がすべて
  実現できること（上方閉包、`Realized.mono`）を示す。

  このモジュールは記録点の重い証明を読み込むので、軽い集約 `LeanUniv.Lib` には入れず、ルート `LeanUniv` から
  読み込む（CI の lean-lib ジョブは建てない。`tests/check.sh` の層 (7) が公理を検査する）。

  ここで言うのは「これらの点が実現できる」ことだけで、最小性（より小さい点が実現できないこと）は主張しない。
-/
import LeanUniv.Lib.Size
import LeanUniv.Final3_600
import LeanUniv.FinalSymMerge
import LeanUniv.Final9_8
import LeanUniv.Final10_7
import LeanUniv.FinalMorita
import LeanUniv.Final85_2

namespace URTM.Lib.Records
open URTM URTM.Spec URTM.Lib

/-- 既知の非支配点（`STATUS.md` 2026-11-08 の「更新後の既知非支配点」）。 -/
def frontier : List (ℕ × ℕ) :=
  [(3, 600), (4, 38), (5, 36), (6, 28), (7, 26), (8, 21), (9, 8), (10, 7), (15, 6), (17, 5), (24, 4),
    (32, 3), (85, 2)]

/-- **13 点はすべて実現できる**（既存の存在定理、層 1）。 -/
theorem realized_frontier : ∀ p ∈ frontier, Realized p.1 p.2 := by
  intro p hp
  simp only [frontier, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact URTM.Univ.Final3_600.exists_urtm_3_600
  · exact URTM.Univ.FinalSymMerge.exists_urtm_4_38
  · exact URTM.Univ.FinalSymMerge.exists_urtm_5_36
  · exact URTM.Univ.FinalSymMerge.exists_urtm_6_28
  · exact URTM.Univ.FinalSymMerge.exists_urtm_7_26
  · exact URTM.Univ.FinalSymMerge.exists_urtm_8_21
  · exact URTM.Univ.Final9_8.exists_urtm_9_8
  · exact URTM.Univ.Final10_7.exists_urtm_10_7
  · exact URTM.Univ.FinalMorita.exists_urtm_15_6
  · exact URTM.Univ.FinalMorita.exists_urtm_17_5
  · exact URTM.Univ.FinalMorita.exists_urtm_24_4
  · exact URTM.Univ.FinalMorita.exists_urtm_32_3
  · exact URTM.Univ.Final85_2.exists_urtm_85_2

/-- 13 点は互いに支配しあわない（列として冗長でない）。 -/
theorem frontier_antichain : ∀ p ∈ frontier, ∀ q ∈ frontier, ¬ Dominates p q := by
  unfold Dominates; decide

/-- **13 点のどれかより右上（状態数も記号数も以上）の点はすべて実現できる**。 -/
theorem realized_of_above {m n : ℕ} (h : ∃ p ∈ frontier, p.1 ≤ m ∧ p.2 ≤ n) : Realized m n := by
  obtain ⟨p, hp, hm, hn⟩ := h
  exact (realized_frontier p hp).mono hm hn

/-- 例: 既知の記録より大きい (10, 8)（Morita の URTM(10,8) の点）も、上方閉包から実現できる。 -/
theorem realized_10_8 : Realized 10 8 := realized_of_above ⟨(9, 8), by simp [frontier], by decide, le_rfl⟩

end URTM.Lib.Records
