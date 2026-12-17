/-
  **The output clause of the old strict form is vacuous; the new one is not** (audit of
  2026-10-03, docs/24 末尾).

  `dToy g` decodes the code numbered by the first `unpair` component of the length of the right
  list of `g`. It is computable (`dToy_computable`). Since appending blanks does not change the
  ID (`CodePad.toID_pad`), every code `g₀` of a halting ID `γ` can be padded so that `dToy`
  outputs any wanted code:

  * `weak_out_vacuous`: for every finite `γ` and every `β` that has a code, the old output clause
    `∃ g b, toID γ.pos g = γ ∧ d g = some b ∧ toID β.pos b = β` holds with `d = dToy`. So under
    `IsUTMStrictWeak` the output clause adds nothing beyond "U halts iff T halts" (and `γ` finite).
  * `strict_out_fails`: for every finite `γ` and every `β`, the new output clause
    `∀ g, toID γ.pos g = γ → ∃ b, d g = some b ∧ toID β.pos b = β` **fails** with `d = dToy`
    (two paddings decode to IDs with different states).
-/
import LeanUniv.Strict
import LeanUniv.CodePad

namespace URTM.Spec.StrictToy
open URTM URTM.Spec URTM.Spec.CodePad Encodable

/-- The toy decoder: look up an enumeration of codes by the length of the right list. -/
def dToy (g : Code) : Option Code := decode (α := Code) g.2.2.length.unpair.1

theorem dToy_computable : Computable dToy :=
  (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))))).to_comp

/-- Every code can be padded (same ID at every head position) so that `dToy` outputs `b`. -/
theorem dToy_pad (g₀ b : Code) : ∃ g, (∀ p, toID p g = toID p g₀) ∧ dToy g = some b := by
  obtain ⟨s, l, r⟩ := g₀
  refine ⟨(s, l, r ++ List.replicate (Nat.pair (encode b) r.length - r.length) 0),
    fun p => by simpa using toID_pad p s l r 0 _, ?_⟩
  have hle : r.length ≤ Nat.pair (encode b) r.length := Nat.right_le_pair _ _
  simp only [dToy, List.length_append, List.length_replicate, Nat.add_sub_cancel' hle,
    Nat.unpair_pair, Encodable.encodek]

/-- **The old output clause is vacuous**: `dToy` meets it for any finite `γ` and any `β`. -/
theorem weak_out_vacuous (γ β : ID) (g₀ b₀ : Code) (hg : toID γ.pos g₀ = γ)
    (hb : toID β.pos b₀ = β) :
    ∃ g b, toID γ.pos g = γ ∧ dToy g = some b ∧ toID β.pos b = β := by
  obtain ⟨g, hgg, hd⟩ := dToy_pad g₀ b₀
  exact ⟨g, b₀, (hgg _).trans hg, hd, hb⟩

/-- **The new output clause is not vacuous**: `dToy` fails it for every finite `γ` and every `β`. -/
theorem strict_out_fails (γ β : ID) (g₀ : Code) (hg : toID γ.pos g₀ = γ) :
    ¬ ∀ g, toID γ.pos g = γ → ∃ b, dToy g = some b ∧ toID β.pos b = β := by
  intro h
  obtain ⟨g₁, h₁, e₁⟩ := dToy_pad g₀ (0, [], [])
  obtain ⟨g₂, h₂, e₂⟩ := dToy_pad g₀ (1, [], [])
  obtain ⟨b₁, f₁, k₁⟩ := h g₁ ((h₁ _).trans hg)
  obtain ⟨b₂, f₂, k₂⟩ := h g₂ ((h₂ _).trans hg)
  rw [e₁, Option.some.injEq] at f₁
  rw [e₂, Option.some.injEq] at f₂
  subst f₁ f₂
  have := congrArg ID.st (k₁.trans k₂.symm)
  simp [toID] at this

end URTM.Spec.StrictToy
