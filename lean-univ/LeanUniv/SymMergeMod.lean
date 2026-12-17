/-
  **Merging symbols when the decoder reads the cells only modulo a map `e`.**

  `SymMerge.isUTMStrict_mapQ` asks that the merge `h` be undone by its section `s` on every symbol
  that can be on a halting tape (`s (h a) = a` for `a ∈ F`). When the decoder `d` of `U` only looks
  at the cells through a map `e` (for URTM(9,14), `e = (· % 8)` erases the tags), it is enough that
  `s` undoes `h` up to `e`: `e (s (h a)) = e a` for `a ∈ F`. Two symbols of `F` with the same image
  under `e` (a symbol and its tagged copy) may then be merged.

  * `strictBody_mapQ_mod`: the body of Def. 7.1 for `mapQ h U` with the encoder `mapCode h ∘ c` and
    the decoder `d ∘ mapCode s`, from the body for `U`, the clause on the halting IDs, determinism of
    the merged table, and the two hypotheses on `d` and `e` above.
  * `isUTMStrict_mapQ_mod`: the same with `c`, `d` computable and `h`, `s` primitive recursive.

  With `e = id` the condition on `s` is `s (h a) = a`, that of `SymMergeBook.strictBody_mapQ`, but
  `hd` is still an additional hypothesis: it says that `d` gives the same value on any two codes of
  the same ID (codes with different trailing blanks are different codes), which `strictBody_mapQ`
  does not need. The proof is that of `strictBody_mapQ`, except at the last step: the code
  `mapCode s g` of the read-back ID agrees with a code of the halting ID of `U` after `e`, and `d`
  gives the same answer on both.
-/
import LeanUniv.SymMerge

namespace URTM.Univ.SymMergeMod
open URTM URTM.Spec URTM.Univ.DropGen URTM.Univ.SymMerge

theorem mapID_mod {h s e : ℕ → ℕ} {F : List ℕ} (hseh : ∀ a ∈ F, e (s (h a)) = e a) (γ : ID)
    (hF : ∀ x, γ.tape x ∈ F) : mapID e (mapID s (mapID h γ)) = mapID e γ := by
  obtain ⟨st, pos, tape⟩ := γ
  simp only [mapID, ID.mk.injEq, true_and]
  funext x
  exact hseh _ (hF x)

/-- **The body of Def. 7.1 for the merged table**, when the decoder reads the cells modulo `e`. -/
theorem strictBody_mapQ_mod {U : List Quint} {F : List ℕ} {h s e : ℕ → ℕ}
    {c : ℕ × Code → Code} {d : Code → Option Code} (hb : StrictBody U c d)
    (hP : ∀ n a, IsIDOf (tm n) (toID 0 a) → ∀ γ, HaltsAt U (toID 0 (c (n, a))) γ →
      γ.st ∉ U.map Quint.p ∧ ∀ x, γ.tape x ∈ F)
    (hdet : Deterministic (mapQ h U)) (h0 : h 0 = 0) (s0 : s 0 = 0)
    (hd : ∀ p g g', mapID e (toID p g) = mapID e (toID p g') → d g = d g')
    (hseh : ∀ a ∈ F, e (s (h a)) = e a) :
    StrictBody (mapQ h U) (fun p => mapCode h (c p)) (fun g => d (mapCode s g)) := by
  intro n a ha
  obtain ⟨hID, hhalt, hnon⟩ := hb n a ha
  show IsIDOf (mapQ h U) (toID 0 (mapCode h (c (n, a)))) ∧ _ ∧ _
  rw [toID_mapCode h0]
  refine ⟨isIDOf_map h0 hID, fun β hβ => ?_, fun hn => not_halts_map h hdet (hnon hn)⟩
  obtain ⟨γ, hγ, ⟨g₀, hg₀⟩, hall⟩ := hhalt β hβ
  obtain ⟨hst, hF⟩ := hP n a ha γ hγ
  refine ⟨mapID h γ, ⟨reach_map h hγ.1, halted_map h hst⟩,
    ⟨mapCode h g₀, show toID γ.pos (mapCode h g₀) = mapID h γ by rw [toID_mapCode h0, hg₀]⟩,
    fun g hg => ?_⟩
  have hg' : toID γ.pos g = mapID h γ := hg
  obtain ⟨b, hb₀, hβb⟩ := hall g₀ hg₀
  refine ⟨b, ?_, hβb⟩
  rw [← hb₀]
  apply hd γ.pos
  rw [toID_mapCode s0, hg', mapID_mod hseh γ hF, hg₀]

/-- **Merging symbols keeps Def. 7.1** when the decoder reads the cells modulo `e`. -/
theorem isUTMStrict_mapQ_mod {U : List Quint} {F : List ℕ} {h s e : ℕ → ℕ}
    {c : ℕ × Code → Code} {d : Code → Option Code} (hc : Computable c) (hdc : Computable d)
    (hb : StrictBody U c d)
    (hP : ∀ n a, IsIDOf (tm n) (toID 0 a) → ∀ γ, HaltsAt U (toID 0 (c (n, a))) γ →
      γ.st ∉ U.map Quint.p ∧ ∀ x, γ.tape x ∈ F)
    (hdet : Deterministic (mapQ h U)) (hh : Primrec h) (hs : Primrec s) (h0 : h 0 = 0)
    (s0 : s 0 = 0) (hd : ∀ p g g', mapID e (toID p g) = mapID e (toID p g') → d g = d g')
    (hseh : ∀ a ∈ F, e (s (h a)) = e a) : IsUTMStrict (mapQ h U) :=
  isUTMStrict_of_body ((mapCode_primrec hh).to_comp.comp hc) (hdc.comp (mapCode_primrec hs).to_comp)
    (strictBody_mapQ_mod hb hP hdet h0 s0 hd hseh)

end URTM.Univ.SymMergeMod
