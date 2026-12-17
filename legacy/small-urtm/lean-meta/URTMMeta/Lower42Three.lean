/-
  T31（2026-11-09）: 4 状態 2 記号の下界の地図（docs/LOWER_BOUND_4_2_MAP.md）の部分クラス B。**手書き**。

  表 U から疑似状態への出口を除いた表 `staySrc U` の出発状態が 3 つ以下なら、`staySrc U` は `RTM32` で、
  3 状態 2 記号の停止の判定器（`three_halting_computable_M`、例外は `isExcM_false` で 0 表）が使える。
  `halts_iff_staySrc`（G_ν）で U の停止に戻し、`not_isUTMStrict_of_halting_decidable_on`（G_bin）で結ぶ。
  U そのものの出発状態は 4 つ以上でもよい（出口しか持たない出発状態があってよい）。

  `ThreeM` に依存するので、既定のライブラリでなく `URTMMetaThree` に置く。既存の定理の文は変えない。
-/
import URTMMeta.Lower42
import URTMMeta.ThreeStrictSpec

namespace URTM.Meta
open URTM URTM.TwoState URTM.Three

/-- 符号の列に現れる記号は、その符号を位置 0 に置いた ID のテープのどこかに現れる。 -/
theorem exists_tape_of_mem_code {z : ZID} {a : ℕ} (ha : a ∈ z.2.1 ++ z.2.2) :
    ∃ x, (Spec.toID 0 z).tape x = a := by
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨-1 - (i : ℤ), ?_⟩
    have hx : ¬ ((0 : ℤ) ≤ -1 - (i : ℤ)) := by omega
    have hi' : ((0 : ℤ) - 1 - (-1 - (i : ℤ))).toNat = i := by omega
    simp only [Spec.toID, if_neg hx, hi', List.getD_eq_getElem _ _ hi]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    refine ⟨(i : ℤ), ?_⟩
    have hx : (0 : ℤ) ≤ (i : ℤ) := by omega
    have hi' : ((i : ℤ) - 0).toNat = i := by omega
    simp only [Spec.toID, if_pos hx, hi', List.getD_eq_getElem _ _ hi]

/-- **地図の B**: 仕様の意味で決定的かつ可逆で、`0` と `σ ≠ 0` だけを読み書きし、疑似状態への出口を除いた表
    `staySrc U` の出発状態が `q₀, q₁, q₂` のどれかである表 U は、`IsUTMStrict` の意味で万能でない。
    U の出発状態の数は問わない。 -/
theorem no_URTMStrict_staySrc_three {U : List Quint} {q₀ q₁ q₂ σ : Nat}
    (hdet : Spec.Deterministic U) (hrev : Spec.Reversible U)
    (n01 : q₀ ≠ q₁) (n02 : q₀ ≠ q₂) (n12 : q₁ ≠ q₂)
    (src : ∀ r ∈ Spec.staySrc U, r.p = q₀ ∨ r.p = q₁ ∨ r.p = q₂) (sig : σ ≠ 0)
    (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) :
    ¬ Spec.IsUTMStrict U := by
  have hdV := Spec.staySrc_det hdet
  have hrV := Spec.staySrc_rev hrev
  have hm : ∀ r, r ∈ (Spec.staySrc U).dedup ↔ r ∈ Spec.staySrc U := fun r => List.mem_dedup
  have H : RTM32 (Spec.staySrc U).dedup q₀ q₁ q₂ σ :=
    { det := allPairs_true_of_nodup (List.nodup_dedup _) fun a ha b hb hab => by
        have hd := hdV a ((hm a).1 ha) b ((hm b).1 hb)
        by_cases hp : a.p = b.p
        · by_cases hs : a.s = b.s
          · exact absurd (hd hp hs) hab
          · simp [detPair, hs]
        · simp [detPair, hp]
      rev := allPairs_true_of_nodup (List.nodup_dedup _) fun a ha b hb hab => by
        have hr := hrV a ((hm a).1 ha) b ((hm b).1 hb) hab
        by_cases hq : a.q = b.q
        · obtain ⟨hd, ht⟩ := hr hq
          simp [revPair, hd, ht]
        · simp [revPair, hq]
      n01 := n01
      n02 := n02
      n12 := n12
      src := fun r hr => src r ((hm r).1 hr)
      sig := sig
      sym := fun r hr => sym r (Spec.mem_staySrc.mp ((hm r).1 hr)).1 }
  obtain ⟨f, hf, hfe⟩ := three_halting_computable_M H (isExcM_false (absKey_valid H))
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

/-! ### 仮定が空虚でないこと、と既存の定理が直接は当たらないこと -/

/-- B の例: U の出発状態は 4 つだが、状態 3 の規則は疑似状態 7・8 への出口だけなので、`staySrc U` の出発状態は
    0, 1, 2 の 3 つ。左の規則が 2 本・右の規則が 3 本あるので Pav73 も、出発状態が 4 つなので (3,2) の定理も、
    U そのものには直接は当たらない。 -/
private def exB : List Quint :=
  [⟨0, 0, 1, .L, 1⟩, ⟨1, 0, 1, .R, 2⟩, ⟨2, 0, 1, .L, 0⟩, ⟨3, 0, 1, .R, 7⟩, ⟨3, 1, 0, .R, 8⟩]

example : Spec.NStates exB = 4 ∧ Spec.NSyms exB = 2 ∧
    2 ≤ (exB.filter fun r => r.d == .L).length ∧ 2 ≤ (exB.filter fun r => r.d == .R).length := by decide

example : ¬ Spec.IsUTMStrict exB := by
  apply no_URTMStrict_staySrc_three (q₀ := 0) (q₁ := 1) (q₂ := 2) (σ := 1)
  · simp [exB, Spec.Deterministic]
  · simp [exB, Spec.Reversible]
  all_goals decide

end URTM.Meta
