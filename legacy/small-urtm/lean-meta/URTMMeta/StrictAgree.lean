/-
  **2 つの URTM を直接比べる**（`IsUTMStrict` の系）。**手書き**。

  `IsUTMStrict U`（lean-univ の `LeanUniv/Strict.lean` の写し、Morita Def. 7.1）は、各 URTM を TM の列挙
  `tm n` と比べる定義である。ここでは、決定的な 2 つの URTM U₁, U₂ を直接比べる: 同じ `(n, a)` について、
  U₁ と U₂ は一緒に停止するか一緒に停止せず（その停止は `tm n` の停止と一致する）、両方が停止したなら、
  それぞれの停止 ID のどの符号をそれぞれの復号器で読んでも、同じ ID β（`tm n` の停止 ID）の符号になる。
  一致するのは停止と復号した結果であって、符号化した入力・実行の過程・歩数は機械ごとに違う。
  符号化 c₁, c₂ と復号 d₁, d₂ は機械ごとに違ってよい（`IsUTMStrict` の存在量化をそのまま取り出す）。
  決定性は、U の停止 ID が 1 つに決まること（`haltsAt_unique`）に使う。

  lean-univ の存在定理（13 点の `exists_urtm_*`）はどれも `Deterministic U ∧ … ∧ IsUTMStrict U` の形なので、
  そのどの 2 つにもこの定理が当てはまる。二つの lake 環境をまたぐ点は `exists_moritaOver_of_strict` と同じ
  （定義の写しの字句の一致に依る。lean-univ の tests/check.sh が検査）。
-/
import URTMMeta.MoritaOverSat

namespace URTM.Meta.Sat
open URTM URTM.TwoState URTM.Meta URTM.Spec

/-- **2 つの URTM は同じ計算をする**: 決定的で `IsUTMStrict` を満たす表 U₁, U₂ には、計算可能な符号化
    c₁, c₂ と復号 d₁, d₂ があって、列挙の各 TM `tm n` の各有限 ID `toID 0 a` について、
    (0) `c₁ (n, a)`, `c₂ (n, a)` はそれぞれ U₁, U₂ の ID。
    (1) U₁ が `c₁ (n, a)` から停止する ⇔ U₂ が `c₂ (n, a)` から停止する ⇔ `tm n` が `a` から停止する。
    (2) 両方がそれぞれ停止 ID γ₁, γ₂ に着いたなら、γ₁ と γ₂ には符号があり、`tm n` の停止 ID β があって、
        γ₁ のどの符号を d₁ で読んでも、γ₂ のどの符号を d₂ で読んでも、結果はどちらも β の符号になる。 -/
theorem isUTMStrict_agree {U₁ U₂ : List Quint}
    (hdet₁ : Spec.Deterministic U₁) (hdet₂ : Spec.Deterministic U₂)
    (hU₁ : IsUTMStrict U₁) (hU₂ : IsUTMStrict U₂) :
    ∃ (c₁ c₂ : ℕ × Code → Code) (d₁ d₂ : Code → Option Code),
      Computable c₁ ∧ Computable c₂ ∧ Computable d₁ ∧ Computable d₂ ∧
      ∀ n a, IsIDOf (tm n) (toID 0 a) →
        IsIDOf U₁ (toID 0 (c₁ (n, a))) ∧ IsIDOf U₂ (toID 0 (c₂ (n, a))) ∧
        (Halts U₁ (toID 0 (c₁ (n, a))) ↔ Halts U₂ (toID 0 (c₂ (n, a)))) ∧
        (Halts U₁ (toID 0 (c₁ (n, a))) ↔ Halts (tm n) (toID 0 a)) ∧
        ∀ γ₁ γ₂, HaltsAt U₁ (toID 0 (c₁ (n, a))) γ₁ → HaltsAt U₂ (toID 0 (c₂ (n, a))) γ₂ →
          (∃ g₁, toID γ₁.pos g₁ = γ₁) ∧ (∃ g₂, toID γ₂.pos g₂ = γ₂) ∧
          ∃ β, HaltsAt (tm n) (toID 0 a) β ∧
            ∀ g₁ g₂, toID γ₁.pos g₁ = γ₁ → toID γ₂.pos g₂ = γ₂ →
              ∃ b₁ b₂, d₁ g₁ = some b₁ ∧ d₂ g₂ = some b₂ ∧
                toID β.pos b₁ = β ∧ toID β.pos b₂ = β := by
  obtain ⟨c₁, d₁, hc₁, hd₁, H₁⟩ := hU₁
  obtain ⟨c₂, d₂, hc₂, hd₂, H₂⟩ := hU₂
  refine ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, fun n a ha => ?_⟩
  obtain ⟨hi₁, hh₁, hn₁⟩ := H₁ n a ha
  obtain ⟨hi₂, hh₂, hn₂⟩ := H₂ n a ha
  have e₁ : Halts U₁ (toID 0 (c₁ (n, a))) ↔ Halts (tm n) (toID 0 a) :=
    ⟨fun h => Classical.byContradiction fun hc => hn₁ hc h,
      fun ⟨β, hβ⟩ => let ⟨γ, hγ, _⟩ := hh₁ β hβ; ⟨γ, hγ⟩⟩
  have e₂ : Halts U₂ (toID 0 (c₂ (n, a))) ↔ Halts (tm n) (toID 0 a) :=
    ⟨fun h => Classical.byContradiction fun hc => hn₂ hc h,
      fun ⟨β, hβ⟩ => let ⟨γ, hγ, _⟩ := hh₂ β hβ; ⟨γ, hγ⟩⟩
  refine ⟨hi₁, hi₂, e₁.trans e₂.symm, e₁, fun γ₁ γ₂ hγ₁ hγ₂ => ?_⟩
  obtain ⟨β, hβ⟩ := e₁.mp ⟨γ₁, hγ₁⟩
  obtain ⟨γ₁', hγ₁', hex₁, hall₁⟩ := hh₁ β hβ
  obtain ⟨γ₂', hγ₂', hex₂, hall₂⟩ := hh₂ β hβ
  obtain rfl := haltsAt_unique hdet₁ hγ₁' hγ₁
  obtain rfl := haltsAt_unique hdet₂ hγ₂' hγ₂
  refine ⟨hex₁, hex₂, β, hβ, fun g₁ g₂ hg₁ hg₂ => ?_⟩
  obtain ⟨b₁, hb₁, hb₁'⟩ := hall₁ g₁ hg₁
  obtain ⟨b₂, hb₂, hb₂'⟩ := hall₂ g₂ hg₂
  exact ⟨b₁, b₂, hb₁, hb₂, hb₁', hb₂'⟩

end URTM.Meta.Sat
