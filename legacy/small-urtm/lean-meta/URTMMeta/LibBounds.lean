/-
  **ライブラリ L5: 下界の領域**（`docs/LIBRARY_ROADMAP.md` の L5）。

  lean-univ のライブラリ（`lean-univ/LeanUniv/Lib/Size.lean`）の `Realized m n`（決定的かつ可逆で状態数 `m`・
  記号数 `n` の `IsUTMStrict` な表がある）を、lean-meta の下界の定理で否定する。lean-meta は `Spec`・`Strict` の
  写し（lean-univ の `tests/check.sh` の層 (1)(1c) が照合）を持つ別の環境なので、`Realized` の定義もここに文字どおり
  写す（層 (7) が照合する）。

  * `not_realized_le_two_states`: 状態数 2 以下は実現できない（`no_le_two_state_URTMStrict`）。
  * `not_realized_le_one_sym`: 記号数 1 以下は実現できない（`no_one_symbol_UTMStrict`）。
  * `not_realized_three_two`: (3, 2) は実現できない（`no_three_two_URTMStrict_spec`）。状態数がちょうど 3 の表から
    3 つの出発状態を取り出し（`three_sources`）、記号数がちょうど 2 の表から 0 でない記号 `σ` を取り出して
    （既存の `Sat.symbols_of_nsyms_two`）この定理の形にする。
  * まとめて `not_realized_region`: `m ≤ 2 ∨ n ≤ 1 ∨ (m ≤ 3 ∧ n ≤ 2)` の点はどれも実現できない。

  ここで言うのはこの領域の点が実現できないことだけで、領域の外の点（例えば (3, 3) や (4, 2)）については何も言わない。
-/
import URTMMeta.Corners
import URTMMeta.ThreeStrictSpec
import URTMMeta.MoritaOverSingle

namespace URTM.Lib
open URTM URTM.Spec

/-- **点 `(m, n)` が実現できる**（lean-univ の `LeanUniv/Lib/Size.lean` の `Realized` の写し。`def` から本体の終わりまでが
    文字どおり一致することを lean-univ の `tests/check.sh` の層 (7) が照合する）。 -/
def Realized (m n : ℕ) : Prop :=
  ∃ U : List URTM.Quint, URTM.Spec.Deterministic U ∧ URTM.Spec.Reversible U ∧ URTM.Spec.NStates U = m ∧
    URTM.Spec.NSyms U = n ∧ URTM.Spec.IsUTMStrict U

/-- 状態数 2 以下の点は実現できない。 -/
theorem not_realized_le_two_states {m n : ℕ} (hm : m ≤ 2) : ¬ Realized m n := by
  rintro ⟨U, hdet, hrev, rfl, -, hU⟩
  exact no_le_two_state_URTMStrict hdet hrev hm hU

/-- 記号数 1 以下の点は実現できない。 -/
theorem not_realized_le_one_sym {m n : ℕ} (hn : n ≤ 1) : ¬ Realized m n := by
  rintro ⟨U, hdet, -, -, rfl, hU⟩
  exact no_one_symbol_UTMStrict hdet hn hU

/-- 出発状態がちょうど 3 種類なら、それを名指せる。 -/
theorem three_sources {U : List Quint} (h : NStates U = 3) :
    ∃ q₀ q₁ q₂ : ℕ, q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₁ ≠ q₂ ∧ ∀ r ∈ U, r.p = q₀ ∨ r.p = q₁ ∨ r.p = q₂ := by
  obtain ⟨a, b, c, hl⟩ := List.length_eq_three.1 h
  have hnd : [a, b, c].Nodup := hl ▸ List.nodup_dedup _
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  refine ⟨a, b, c, hnd.1.1, hnd.1.2, hnd.2, fun r hr => ?_⟩
  have : r.p ∈ (U.map Quint.p).dedup := List.mem_dedup.2 (List.mem_map_of_mem hr)
  rw [hl] at this
  simpa using this

/-- (3, 2) は実現できない。 -/
theorem not_realized_three_two : ¬ Realized 3 2 := by
  rintro ⟨U, hdet, hrev, hm, hn, hU⟩
  obtain ⟨q₀, q₁, q₂, n01, n02, n12, src⟩ := three_sources hm
  obtain ⟨σ, hσ, hsym⟩ := URTM.Meta.Sat.symbols_of_nsyms_two hn
  have hs : ∀ r ∈ U, r.s ∈ symbols U := fun r hr => List.mem_flatMap.2 ⟨r, hr, by simp⟩
  have ht : ∀ r ∈ U, r.t ∈ symbols U := fun r hr => List.mem_flatMap.2 ⟨r, hr, by simp⟩
  exact URTM.Meta.no_three_two_URTMStrict_spec hdet hrev n01 n02 n12 src hσ
    (fun r hr => ⟨hsym _ (hs r hr), hsym _ (ht r hr)⟩) hU

/-- **下界の領域**: `m ≤ 2`、`n ≤ 1`、`m ≤ 3 ∧ n ≤ 2` のどれかを満たす点は実現できない。 -/
theorem not_realized_region {m n : ℕ} (h : m ≤ 2 ∨ n ≤ 1 ∨ (m ≤ 3 ∧ n ≤ 2)) : ¬ Realized m n := by
  rcases h with h | h | ⟨hm, hn⟩
  · exact not_realized_le_two_states h
  · exact not_realized_le_one_sym h
  · rcases Nat.lt_or_ge m 3 with h3 | h3
    · exact not_realized_le_two_states (by omega)
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · exact not_realized_le_one_sym (by omega)
      · obtain rfl : m = 3 := by omega
        obtain rfl : n = 2 := by omega
        exact not_realized_three_two

end URTM.Lib
