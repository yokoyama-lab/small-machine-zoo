/-
  U_{5,5} の証明で使った ⟨B⟩（群の並び `encB`）が、原典の式 (4) と Table 1–3 の U_{5,5} の行を
  字義どおりに書き下したもの `encB_paper` と一致することの証明と、原典の符号化で述べた主定理。

  原典（Neary–Woods 2009, p. 112, 式 (4)）:

      ⟨B⟩ = H ⟨P(e_{h−1}, a_q)⟩ V ⟨P(e_{h−1}, a_{q−1})⟩ … V ⟨P(e_{h−1}, a_1)⟩
              ⋮
            V ⟨P(e_1, a_q)⟩ V ⟨P(e_1, a_{q−1})⟩ … V ⟨P(e_1, a_1)⟩
            V² ⟨P(a_q)⟩ V² ⟨P(a_{q−1})⟩ … V² ⟨P(a_1)⟩ V³

  U_{5,5} では V = δ、H = c d δ（Table 1）。規則の符号は Table 2・3。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW55

namespace UTM.NW55

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap
  B1 B1_valid B1_run)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 式 (4) と Table 1–3 の字義どおりの ⟨B⟩ -/

def Hw : List Sy := [c, d, δ]
def Vw : List Sy := [δ]

/-- x₁ V x₂ V … V xₙ。 -/
def sepJoin : List (List Sy) → List Sy
  | [] => []
  | x :: xs => x ++ (xs.map (Vw ++ ·)).flatten

/-- Table 2・3 の U_{5,5} の行。 -/
def encP_paper (q h : Nat) : Pc → List Sy
  | .rot i => [δ, δ] ++ rd (16 * i - 6)
  | .ae k m =>
    if m = h then [δ, δ] ++ rd (16 * h * q + 14) ++ [δ] ++ rd (16 * k - 6)
    else [δ, δ] ++ rd (16 * m * q) ++ [δ] ++ rd (16 * k - 6)
  | .aae v k m =>
    if m = h then [δ] ++ rd (16 * h * q + 14) ++ [δ] ++ rd (16 * k - 2) ++ [δ] ++ rd (16 * v - 6)
    else [δ] ++ rd (16 * m * q) ++ [δ] ++ rd (16 * k - 2) ++ [δ] ++ rd (16 * v - 6)

/-- 式 (4) の ⟨B⟩ を字義どおりに。 -/
def encB_paper (B : BTS) : List Sy :=
  Hw ++ sepJoin ((eProds B).map (fun x => encP_paper B.q B.h x.toPc)) ++
    ((List.range B.q).reverse.map (fun i' => Vw ++ Vw ++ encP_paper B.q B.h (.rot (i' + 1)))).flatten ++
    Vw ++ Vw ++ Vw

theorem encP_paper_eq (q h : Nat) (p : Pc) : encP_paper q h p = encP q h p := by
  cases p with
  | rot i => simp [encP_paper, encP, gp, flat, grp]
  | ae k m =>
    by_cases hm : m = h
    · simp [encP_paper, encP, gp, flat, grp, em, hm, Nat.mul_assoc]
    · simp [encP_paper, encP, gp, flat, grp, em, hm, Nat.mul_assoc]
  | aae v k m =>
    by_cases hm : m = h
    · simp [encP_paper, encP, gp, flat, grp, em, hm, Nat.mul_assoc]
    · simp [encP_paper, encP, gp, flat, grp, em, hm, Nat.mul_assoc]

theorem flat_gsA : ∀ Q, flat (gsA Q) =
    ((List.range Q).reverse.map (fun i' => Vw ++ Vw ++ encP 0 0 (.rot (i' + 1)))).flatten
  | 0 => rfl
  | Q + 1 => by
    rw [gsA, flat_append, flat_gA, flat_gsA Q, List.range_succ, List.reverse_append]
    simp [Vw]

theorem flat_gsE (B : BTS) : ∀ T, flat (gsE B T) =
    ((List.range T).reverse.map (fun t => Vw ++ encP B.q B.h (prodAt B t).toPc)).flatten
  | 0 => rfl
  | T + 1 => by
    rw [gsE, flat_append, flat_gsE B T, List.range_succ, List.reverse_append]
    simp [gV, flat_cons, encP, Vw, grp]

/-- **⟨B⟩ の一致**: 証明で使った群の並びの ⟨B⟩ は、式 (4) を字義どおりに書いたものと等しい。 -/
theorem encB_paper_eq {B : BTS} (hB : B.Valid) : encB_paper B = encB B := by
  have hq := hB.1
  have hNE : 1 ≤ NE B := by
    have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by have := hB.2.1; omega) hq
    simpa [NE] using this
  obtain ⟨T, hT⟩ : ∃ T, NE B = T + 1 := ⟨NE B - 1, by omega⟩
  have hfirst : firstP B = prodAt B T := by simp [firstP, prodAt, hT]
  rw [encB_paper, encB, allG, eProds_eq hq, hT, hfirst, List.range_succ, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, List.map_cons, sepJoin, List.map_map,
    Nat.add_sub_cancel, flat_append, flat_gsE, flat_gsA, encP_paper_eq, List.append_assoc]
  simp [gTail, flat, grp, Vw, Hw, Function.comp_def, encP, gp]

/-! ## 2. 主定理（原典の符号化で述べたもの） -/

/-- **主定理**（U_{5,5} は任意の bi-tag 系を模倣する）。有効な bi-tag 系 B と整形語 w
    （原典 Def. 2.2 の配置 A*(AE ∪ EA)A*）について、U_{5,5} を式 (3)(4) の初期配置
    `… c ⟨B⟩ ⟨w⟩ c …`（状態 u1、ヘッドは ⟨w⟩ の先頭）から動かすと:
    (1) B が w から n ステップで停止語 wf に達するなら、U_{5,5} は N ≥ n ステップで停止し、
        停止配置のテープ L から `readout` で wf が読み出せる。
    (2) U_{5,5} が停止するなら、B も w から停止し、停止配置のテープから停止語が読み出せる。
    (3) B が停止しない ⇔ U_{5,5} が停止しない。 -/
theorem u55_universal {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    init B w = K u1 (encB_paper B) (enc B w) ∧
    (∀ n wf, BHaltsIn B n w wf →
      ∃ N L, n ≤ N ∧ HaltsIn U55 N (init B w) (K u5 [] L) ∧ readout B L = wf) ∧
    (∀ N e, HaltsIn U55 N (init B w) e →
      ∃ n wf L, BHaltsIn B n w wf ∧ e = K u5 [] L ∧ readout B L = wf) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U55 N (init B w) e)) := by
  obtain ⟨h1, h2, h3⟩ := u55_simulates hB hw
  refine ⟨by rw [init, encB_paper_eq hB], ?_, ?_, h3⟩
  · intro n wf h
    obtain ⟨N, e, hN, hH, L, rfl, hL⟩ := h1 n wf h
    exact ⟨N, L, hN, hH, hL⟩
  · intro N e h
    obtain ⟨n, wf, hb, L, rfl, hL⟩ := h2 N e h
    exact ⟨n, wf, L, hb, rfl, hL⟩

/-! ## 3. 原典の例 2.1 -/

theorem B1_wf1 : WF1 B1 [.a 2, .e 1, .a 1] := by
  refine ⟨?_, by decide, by decide⟩
  intro x hx; simp at hx
  rcases hx with rfl | rfl | rfl <;> simp [symOk, okA, okE, B1]

/-- 例 2.1 を U_{5,5} は停止で模倣し、停止配置から e₂a₁a₁ が読み出せる（Lean では N ≥ 7 だけを主張）。 -/
theorem B1_U55 : ∃ N L, 7 ≤ N ∧ HaltsIn U55 N (init B1 [.a 2, .e 1, .a 1]) (K u5 [] L) ∧
    readout B1 L = [.e 3, .a 2, .a 2] :=
  (u55_universal B1_valid B1_wf1).2.1 7 _ B1_run

end UTM.NW55
