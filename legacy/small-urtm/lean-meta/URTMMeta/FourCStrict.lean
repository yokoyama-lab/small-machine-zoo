/-
  4 状態 2 記号の URTM の非存在 その 3: **地図の C（状態の図が強連結でない）に当てる系**。**手書き**。

  `Lower42Three.no_URTMStrict_staySrc_three`（地図の B）と同じ道で、判定器を `FourC.two_block_halting_computable` に替える。
  表 U から疑似状態への出口を除いた表 `staySrc U` が、閉じた塊 Q（Q から出る規則は Q へ入る）と残りに分かれ、
  Q の外から出る規則の出発状態が p₀, p₁, p₂ のどれか、Q から出る規則の出発状態が q₀, q₁, q₂ のどれかなら、
  U は `IsUTMStrict` の意味で万能でない。状態の図が強連結でない 4 出発状態の表では、出発状態の集合の真部分で
  後ろへ閉じたもの（ある状態から行ける状態のうち、そこへ戻れないものを含む側）を Q に取れば、両側とも 3 状態以下になる
  （足りない名前は表に現れない数で埋める）。
-/
import URTMMeta.FourC
import URTMMeta.Lower42Three

namespace URTM.Meta
open URTM URTM.TwoState URTM.Three

/-- **地図の C の系**: 仕様の意味で決定的かつ可逆で、`0` と `σ ≠ 0` だけを読み書きし、`staySrc U` が閉じた塊 Q と
    その残りに分かれ、どちらの側の出発状態も 3 つ以下の表 U は、`IsUTMStrict` の意味で万能でない。 -/
theorem no_URTMStrict_staySrc_twoBlock {U : List Quint} {Q : List Nat} {p₀ p₁ p₂ q₀ q₁ q₂ σ : Nat}
    (hdet : Spec.Deterministic U) (hrev : Spec.Reversible U)
    (hQ : ∀ r ∈ Spec.staySrc U, r.p ∈ Q → r.q ∈ Q)
    (np01 : p₀ ≠ p₁) (np02 : p₀ ≠ p₂) (np12 : p₁ ≠ p₂)
    (srcP : ∀ r ∈ Spec.staySrc U, r.q ∉ Q → r.p = p₀ ∨ r.p = p₁ ∨ r.p = p₂)
    (nq01 : q₀ ≠ q₁) (nq02 : q₀ ≠ q₂) (nq12 : q₁ ≠ q₂)
    (srcQ : ∀ r ∈ Spec.staySrc U, r.p ∈ Q → r.p = q₀ ∨ r.p = q₁ ∨ r.p = q₂) (sig : σ ≠ 0)
    (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) :
    ¬ Spec.IsUTMStrict U := by
  have hdV := Spec.staySrc_det hdet
  have hrV := Spec.staySrc_rev hrev
  have hm : ∀ r, r ∈ (Spec.staySrc U).dedup ↔ r ∈ Spec.staySrc U := fun r => List.mem_dedup
  let V := (Spec.staySrc U).dedup
  have Vdet : deterministic V = true :=
    allPairs_true_of_nodup (List.nodup_dedup _) fun a ha b hb hab => by
      have hd := hdV a ((hm a).1 ha) b ((hm b).1 hb)
      by_cases hp : a.p = b.p
      · by_cases hs : a.s = b.s
        · exact absurd (hd hp hs) hab
        · simp [detPair, hs]
      · simp [detPair, hp]
  have Vrev : reversible V = true :=
    allPairs_true_of_nodup (List.nodup_dedup _) fun a ha b hb hab => by
      have hr := hrV a ((hm a).1 ha) b ((hm b).1 hb) hab
      by_cases hq : a.q = b.q
      · obtain ⟨hd, ht⟩ := hr hq
        simp [revPair, hd, ht]
      · simp [revPair, hq]
  have symV : ∀ r ∈ V, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ) := fun r hr =>
    sym r (Spec.mem_staySrc.mp ((hm r).1 hr)).1
  have HP : RTM32 (blockP V Q) p₀ p₁ p₂ σ :=
    { det := allPairs_filter _ _ _ Vdet
      rev := allPairs_filter _ _ _ Vrev
      n01 := np01, n02 := np02, n12 := np12
      src := fun r hr => by
        obtain ⟨hmV, hq⟩ := List.mem_filter.mp hr
        exact srcP r ((hm r).1 hmV) (by simpa using hq)
      sig := sig
      sym := fun r hr => symV r (List.mem_filter.mp hr).1 }
  have HQ : RTM32 (blockQ V Q) q₀ q₁ q₂ σ :=
    { det := allPairs_filter _ _ _ Vdet
      rev := allPairs_filter _ _ _ Vrev
      n01 := nq01, n02 := nq02, n12 := nq12
      src := fun r hr => by
        obtain ⟨hmV, hp⟩ := List.mem_filter.mp hr
        exact srcQ r ((hm r).1 hmV) (by simpa using hp)
      sig := sig
      sym := fun r hr => symV r (List.mem_filter.mp hr).1 }
  have hQV : ∀ r ∈ V, r.p ∈ Q → r.q ∈ Q := fun r hr => hQ r ((hm r).1 hr)
  have htV : ∀ r ∈ V, r.t = 0 ∨ r.t ∈ [σ] := fun r hr => by
    rcases (symV r hr).2 with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  obtain ⟨f, hf, hfe⟩ := two_block_halting_computable Vdet hQV htV sig HP HQ
  apply Spec.not_isUTMStrict_of_halting_decidable_on
  refine ⟨f, hf, fun z hz => ?_⟩
  have hbin : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ [σ] := by
    intro a ha
    obtain ⟨x, hx⟩ := exists_tape_of_mem_code ha
    rcases hz.2.2 x with h0 | hs
    · rw [hx] at h0
      exact Or.inl h0
    · rw [hx] at hs
      simp only [Spec.symbols] at hs
      obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.mp hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with h | h
      · exact (sym r hr).1.imp (fun e => h.trans e) (fun e => List.mem_singleton.mpr (h.trans e))
      · exact (sym r hr).2.imp (fun e => h.trans e) (fun e => List.mem_singleton.mpr (h.trans e))
  rw [Spec.halts_iff_staySrc hdet, ← Spec.halts_dedup,
    Spec.halts_toID_iff (Spec.det_dedup hdV) 0]
  exact hfe z hbin

/-! ### 仮定が空虚でないこと -/

/-- C の例: 出発状態 0, 1, 2, 3 の 4 つ、記号 0, 1。状態 3 は自分にしか入らない閉じた塊 Q = [3]（0 → 3 で入る）、
    残りは 0 → 1 → 2 → 0 の輪。強連結でないので地図の C に入る。 -/
private def exC : List Quint :=
  [⟨0, 0, 1, .R, 1⟩, ⟨1, 0, 1, .R, 2⟩, ⟨2, 0, 1, .R, 0⟩, ⟨0, 1, 0, .L, 3⟩, ⟨3, 0, 1, .L, 3⟩]

example : Spec.NStates exC = 4 ∧ Spec.NSyms exC = 2 := by decide

example : ¬ Spec.IsUTMStrict exC := by
  apply no_URTMStrict_staySrc_twoBlock (Q := [3]) (p₀ := 0) (p₁ := 1) (p₂ := 2)
    (q₀ := 3) (q₁ := 4) (q₂ := 5) (σ := 1)
  · simp [exC, Spec.Deterministic]
  · simp [exC, Spec.Reversible]
  all_goals decide

#print axioms no_URTMStrict_staySrc_twoBlock

end URTM.Meta
