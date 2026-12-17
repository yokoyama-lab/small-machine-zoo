/-
  **文字列上の ID の Def. 7.1 から、両側無限テープの ID の Def. 7.1 へ**（`StringID` の逆向き）。

  `StringID.isUTM_MoritaStrict` は `Deterministic U → IsUTMStrict U → IsUTM_MoritaStrict U` を示す。
  ここではその逆 `Deterministic U → IsUTM_MoritaStrict U → IsUTMStrict U` を示し、
  決定的な表の上で両者が同値であることを述べる（`isUTMStrict_iff_moritaStrict`）。
  弱い形についても `IsUTM_Morita U → IsUTM U` を示す（`isUTM_of_isUTM_Morita`。legacy lean-meta の
  `MoritaBridge.lean` に同名・同文の定理があり、そちらは 2 状態の非存在定理と同じ環境で系を導く）。

  符号化 `c` と復号 `d` はそのまま使う（`Code` と `ZID` は同じ型）。`tm n` は `tmOf n` の
  決定的な場合なので、番号の付け替えは要らない。
-/
import LeanUniv.StringID

namespace URTM.Univ.StringID
open URTM URTM.Spec
open URTM.Meta (ZID ZHalts ZHaltsAt IDOf ZSame tmOf statesOf symsOf quintOf IsUTM_Morita)

/-- `tm n` に ID があれば（状態が現れれば）、`tm n` は `tmOf n` そのもので、決定的。 -/
theorem tm_eq_tmOf {n : ℕ} {c : ID} (h : IsIDOf (tm n) c) :
    tm n = tmOf n ∧ Deterministic (tmOf n) := by
  have e : (Denumerable.ofNat (List (ℕ × ℕ × ℕ × ℕ × ℕ)) n).map quintOfNat = tmOf n := by
    rw [quintOfNat_eq_quintOf]; rfl
  unfold tm at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hd
  · exact ⟨e, e ▸ hd⟩
  · exact absurd h.2.1 (by simp [states])

/-- 文字列側の ID(U) から Spec の ID(U) へ。 -/
theorem isIDOf_of_IDOf' {U : List Quint} {x : ZID} (h : IDOf U x) : IsIDOf U (toID 0 x) :=
  KToSpec.isIDOf_toID U 0 x h.1 h.2

/-- **逆向き（強い形）**: 決定的な表 `U` が文字列上の ID の Def. 7.1 の強い形を満たすなら、
    両側無限テープの ID の `IsUTMStrict` を満たす。 -/
theorem isUTMStrict_of_moritaStrict {U : List Quint} (hdet : Deterministic U)
    (hU : IsUTM_MoritaStrict U) : IsUTMStrict U := by
  obtain ⟨c, d, hc, hd, h⟩ := hU
  refine ⟨c, d, hc, hd, fun n a ha => ?_⟩
  obtain ⟨htm, hdetn⟩ := tm_eq_tmOf ha
  rw [htm] at ha ⊢
  obtain ⟨hid, hhalt, hnon⟩ := h n a (IDOf_of_isIDOf ha)
  refine ⟨isIDOf_of_IDOf' hid, fun β hβ => ?_, fun hn hz => ?_⟩
  · obtain ⟨p, z, rfl, hz⟩ := zhaltsAt_of_haltsAt hdetn hβ
    obtain ⟨γ, hγ, hall⟩ := hhalt z hz
    obtain ⟨pγ, hγ'⟩ := haltsAt_of_zhaltsAt hγ
    refine ⟨toID pγ γ, hγ', ⟨γ, rfl⟩, fun g hg => ?_⟩
    obtain ⟨β', hd', hs⟩ := hall g ((toID_eq_iff pγ g γ).mp hg)
    exact ⟨β', hd', (toID_eq_iff p β' z).mpr hs⟩
  · exact hnon (fun hz' => hn ((halts_iff hdetn a).mpr hz')) ((halts_iff hdet _).mp hz)

/-- **同値**: 決定的な表の上で、両側無限テープの ID の Def. 7.1（強い形）と
    文字列上の ID の Def. 7.1（強い形）は同値。 -/
theorem isUTMStrict_iff_moritaStrict {U : List Quint} (hdet : Deterministic U) :
    IsUTMStrict U ↔ IsUTM_MoritaStrict U :=
  ⟨isUTM_MoritaStrict hdet, isUTMStrict_of_moritaStrict hdet⟩

/-- **逆向き（弱い形）**: 決定的な表 `U` が `IsUTM_Morita` を満たすなら `IsUTM` を満たす。 -/
theorem isUTM_of_isUTM_Morita {U : List Quint} (hdet : Deterministic U) (hU : IsUTM_Morita U) :
    IsUTM U := by
  obtain ⟨c, d, hc, hd, h⟩ := hU
  refine ⟨c, d, hc, hd, fun n a ha => ?_⟩
  obtain ⟨htm, hdetn⟩ := tm_eq_tmOf ha
  rw [htm] at ha ⊢
  obtain ⟨hhalt, hnon⟩ := h n a (IDOf_of_isIDOf ha)
  refine ⟨fun β hβ => ?_, fun hn hz => ?_⟩
  · obtain ⟨p, z, rfl, hz⟩ := zhaltsAt_of_haltsAt hdetn hβ
    obtain ⟨γ, hγ, β', hd', hs⟩ := hhalt z hz
    obtain ⟨pγ, hγ'⟩ := haltsAt_of_zhaltsAt hγ
    exact ⟨toID pγ γ, hγ', γ, β', rfl, hd', (toID_eq_iff p β' z).mpr hs⟩
  · exact hnon (fun hz' => hn ((halts_iff hdetn a).mpr hz')) ((halts_iff hdet _).mp hz)

end URTM.Univ.StringID
