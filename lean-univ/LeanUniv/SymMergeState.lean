/-
  **Merging symbols with a read-back that depends on the halting state.**

  `SymMergeMod.isUTMStrict_mapQ_mod` reads the merged halting tape back with one section `s`. The
  decoder of Def. 7.1 receives the whole code of the halting ID, including its state, so the section
  may depend on that state: `s q` for a halting ID in the state `q`. Then two symbols that never occur
  on the same halting tape (because they occur only in halting IDs in different states) may be merged.

  * `mapCodeSt s z = mapCode (s z.1) z`: the cells mapped by the section of the state of the code.
  * `strictBody_mapQ_st`: the body of Def. 7.1 for `mapQ h U` with the encoder `mapCode h ∘ c` and the
    decoder `d ∘ mapCodeSt s`. Hypotheses: the body for `U`; every halting ID reached from an encoded
    input is in a pseudo-state `q` with every cell in `F q`; `mapQ h U` is deterministic; `h 0 = 0`
    and `s q 0 = 0`; the decoder `d` reads the codes only through `e` (`hd`, as in `SymMergeMod`);
    and `e (s q (h a)) = e a` for every `a ∈ F q`.
  * `isUTMStrict_mapQ_st`: the same with `c`, `d` computable, `h` primitive recursive and `s`
    primitive recursive in both arguments.

  With `s` and `F` not depending on `q`, this is `SymMergeMod.strictBody_mapQ_mod`.
-/
import LeanUniv.SymMergeMod

namespace URTM.Univ.SymMergeState
open URTM URTM.Spec URTM.Univ.DropGen URTM.Univ.SymMerge URTM.Univ.SymMergeMod

/-- The cells of a code mapped by the section of the code's state. -/
def mapCodeSt (s : ℕ → ℕ → ℕ) (z : Code) : Code := mapCode (s z.1) z

open Primrec in
theorem mapCodeSt_primrec {s : ℕ → ℕ → ℕ} (hs : Primrec₂ s) : Primrec (mapCodeSt s) :=
  pair fst (pair (list_map (fst.comp snd) (hs.comp (fst.comp fst) snd).to₂)
    (list_map (snd.comp snd) (hs.comp (fst.comp fst) snd).to₂))

/-- **The body of Def. 7.1 for the merged table**, with a read-back depending on the halting state. -/
theorem strictBody_mapQ_st {U : List Quint} {F : ℕ → List ℕ} {h e : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
    {c : ℕ × Code → Code} {d : Code → Option Code} (hb : StrictBody U c d)
    (hP : ∀ n a, IsIDOf (tm n) (toID 0 a) → ∀ γ, HaltsAt U (toID 0 (c (n, a))) γ →
      γ.st ∉ U.map Quint.p ∧ ∀ x, γ.tape x ∈ F γ.st)
    (hdet : Deterministic (mapQ h U)) (h0 : h 0 = 0) (s0 : ∀ q, s q 0 = 0)
    (hd : ∀ p g g', mapID e (toID p g) = mapID e (toID p g') → d g = d g')
    (hseh : ∀ q, ∀ a ∈ F q, e (s q (h a)) = e a) :
    StrictBody (mapQ h U) (fun p => mapCode h (c p)) (fun g => d (mapCodeSt s g)) := by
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
  have hq : g.1 = γ.st := congrArg ID.st hg'
  obtain ⟨b, hb₀, hβb⟩ := hall g₀ hg₀
  refine ⟨b, ?_, hβb⟩
  rw [← hb₀]
  apply hd γ.pos
  show mapID e (toID γ.pos (mapCode (s g.1) g)) = _
  rw [toID_mapCode (s0 _), hg', hq, mapID_mod (hseh γ.st) γ hF, hg₀]

/-- **Merging symbols keeps Def. 7.1**, with a read-back depending on the halting state. -/
theorem isUTMStrict_mapQ_st {U : List Quint} {F : ℕ → List ℕ} {h e : ℕ → ℕ} {s : ℕ → ℕ → ℕ}
    {c : ℕ × Code → Code} {d : Code → Option Code} (hc : Computable c) (hdc : Computable d)
    (hb : StrictBody U c d)
    (hP : ∀ n a, IsIDOf (tm n) (toID 0 a) → ∀ γ, HaltsAt U (toID 0 (c (n, a))) γ →
      γ.st ∉ U.map Quint.p ∧ ∀ x, γ.tape x ∈ F γ.st)
    (hdet : Deterministic (mapQ h U)) (hh : Primrec h) (hs : Primrec₂ s) (h0 : h 0 = 0)
    (s0 : ∀ q, s q 0 = 0) (hd : ∀ p g g', mapID e (toID p g) = mapID e (toID p g') → d g = d g')
    (hseh : ∀ q, ∀ a ∈ F q, e (s q (h a)) = e a) : IsUTMStrict (mapQ h U) :=
  isUTMStrict_of_body ((mapCode_primrec hh).to_comp.comp hc) (hdc.comp (mapCodeSt_primrec hs).to_comp)
    (strictBody_mapQ_st hb hP hdet h0 s0 hd hseh)

end URTM.Univ.SymMergeState
