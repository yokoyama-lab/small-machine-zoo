/-
  U_{6,4} の証明で使った ⟨B⟩（群の並び `encB`）と語の符号 `enc` が、原典の式 (3)(4)(5) と
  Table 1–3 の U_{6,4} の行を字義どおりに書き下したものと一致することの証明と、原典の符号化で
  述べた主定理。

  原典（Neary–Woods 2009）: 式 (4)（p. 112）
      ⟨B⟩ = H ⟨P(e_{h−1}, a_q)⟩ V … V ⟨P(e_1, a_1)⟩ V² ⟨P(a_q)⟩ … V² ⟨P(a_1)⟩ V³
  と式 (5)（p. 120）H = c g b V² ⟨P(a_q)⟩ V² ⟨P(a_{q−1})⟩ … V² ⟨P(a_1)⟩ V³、V = δ。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW64

namespace UTM.NW64

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap
  B1 B1_valid B1_run)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 字義どおりの符号 -/

def Vw : List Sy := [δ]

def sepJoin : List (List Sy) → List Sy
  | [] => []
  | x :: xs => x ++ (xs.map (Vw ++ ·)).flatten

/-- Table 2・3 の U_{6,4} の行。 -/
def encP_paper (q h : Nat) : Pc → List Sy
  | .rot i => [δ, δ, δ, δ, δ] ++ rg (12 * i - 10) ++ [δ]
  | .ae k m =>
    if m = h then [δ, δ, δ, δ] ++ rg (12 * q * (h + 1) + 8) ++ [δ, δ] ++ rg (12 * k - 10) ++ [δ]
    else [δ, δ, δ, δ] ++ rg (12 * m * q) ++ [δ, δ] ++ rg (12 * k - 10) ++ [δ]
  | .aae v k m =>
    if m = h then
      [δ, δ] ++ rg (12 * q * (h + 1) + 8) ++ [δ, δ] ++ rg (12 * h * q + 12 * k - 4) ++ [δ, δ] ++
        rg (12 * v - 10) ++ [δ]
    else
      [δ, δ] ++ rg (12 * m * q) ++ [δ, δ] ++ rg (12 * h * q + 12 * k - 4) ++ [δ, δ] ++
        rg (12 * v - 10) ++ [δ]

/-- V² ⟨P(a_q)⟩ V² ⟨P(a_{q−1})⟩ … V² ⟨P(a_1)⟩。 -/
def aPart (q h : Nat) : List Sy :=
  ((List.range q).reverse.map (fun i' => Vw ++ Vw ++ encP_paper q h (.rot (i' + 1)))).flatten

/-- 式 (5) の H。 -/
def H_paper (B : BTS) : List Sy := [c, g, b] ++ aPart B.q B.h ++ Vw ++ Vw ++ Vw

/-- 式 (4) の ⟨B⟩ を字義どおりに。 -/
def encB_paper (B : BTS) : List Sy :=
  H_paper B ++ sepJoin ((eProds B).map (fun x => encP_paper B.q B.h x.toPc)) ++
    aPart B.q B.h ++ Vw ++ Vw ++ Vw

/-- Table 1 の記号の符号と式 (3) の語の符号（最後に D = b）。 -/
def enc_paper (B : BTS) (w : List BSym) : List Sy :=
  w.flatMap (fun x => match x with
    | .a i => rb (8 * i - 5) ++ [δ]
    | .e j => if j = B.h then rb (8 * B.q * (B.h + 1) + 5) ++ [δ] else rb (8 * j * B.q)) ++ [b]

theorem enc_paper_eq (B : BTS) (w : List BSym) : enc_paper B w = enc B w := by
  simp only [enc_paper, enc, encX]
  congr 1
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.flatMap_cons, List.map_cons, ih]
    congr 1
    cases x with
    | a i => rfl
    | e j =>
      simp only [inj, phiX, phiE]
      by_cases hj : j = B.h
      · subst hj; simp [Nat.mul_assoc]
      · simp [hj, Nat.mul_assoc]

theorem encP_paper_eq (q h : Nat) (p : Pc) : encP_paper q h p = encP q h p := by
  cases p with
  | rot i => simp [encP_paper, encP, gp, flat, grp]
  | ae k m =>
    by_cases hm : m = h
    · simp [encP_paper, encP, gp, flat, grp, Gm, hm, Nat.mul_assoc]
    · simp [encP_paper, encP, gp, flat, grp, Gm, hm, Nat.mul_assoc]
  | aae v k m =>
    by_cases hm : m = h
    · simp [encP_paper, encP, gp, flat, grp, Gm, hm, Nat.mul_assoc]
    · simp [encP_paper, encP, gp, flat, grp, Gm, hm, Nat.mul_assoc]

theorem flat_gsA (q h : Nat) : ∀ Q, flat (gsA Q) =
    ((List.range Q).reverse.map (fun i' => Vw ++ Vw ++ encP_paper q h (.rot (i' + 1)))).flatten
  | 0 => rfl
  | Q + 1 => by
    rw [gsA, flat_append, flat_gA, flat_gsA q h Q, List.range_succ, List.reverse_append]
    simp [Vw, encP_paper_eq, encP, gp]

theorem flat_gsE (B : BTS) : ∀ T, flat (gsE B T) =
    ((List.range T).reverse.map (fun t => Vw ++ encP B.q B.h (prodAt B t).toPc)).flatten
  | 0 => rfl
  | T + 1 => by
    rw [gsE, flat_append, flat_gsE B T, List.range_succ, List.reverse_append]
    simp [gV, flat_cons, encP, Vw, grp]

/-- **⟨B⟩ の一致**: 証明で使った群の並びの ⟨B⟩ は、式 (4)(5) を字義どおりに書いたものと等しい。 -/
theorem encB_paper_eq {B : BTS} (hB : B.Valid) : encB_paper B = encB B := by
  have hq := hB.1
  have hNE : 1 ≤ NE B := by
    have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by have := hB.2.1; omega) hq
    simpa [NE] using this
  obtain ⟨T, hT⟩ : ∃ T, NE B = T + 1 := ⟨NE B - 1, by omega⟩
  have hfirst : firstP B = prodAt B T := by simp [firstP, prodAt, hT]
  rw [encB_paper, H_paper, aPart, encB, allG, eProds_eq hq, hT, hfirst, List.range_succ,
    List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, List.map_cons, sepJoin, List.map_map,
    Nat.add_sub_cancel, flat_append, flat_gsE, flat_gsA B.q B.h, encP_paper_eq, List.append_assoc]
  simp [gTail, flat, grp, Vw, Function.comp_def, encP, gp]

/-! ## 2. 主定理（原典の符号化で述べたもの） -/

/-- **主定理**（U_{6,4} は任意の bi-tag 系を模倣する）。有効な bi-tag 系 B と整形語 w
    （原典 Def. 2.2 の配置）について、U_{6,4} を式 (3)(4)(5) の初期配置
    `… c ⟨B⟩ ⟨w⟩ D c …`（状態 u1、ヘッドは ⟨w⟩ の先頭）から動かすと:
    (1) B が w から停止語 wf に達するなら、U_{6,4} は停止し、停止配置のテープから wf が読み出せる。
    (2) U_{6,4} が停止するなら、B も停止し、停止配置のテープから停止語が読み出せる。
    (3) B が停止しない ⇔ U_{6,4} が停止しない。 -/
theorem u64_universal {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    init B w = K u1 (encB_paper B) (enc_paper B w) ∧
    (∀ n wf, BHaltsIn B n w wf →
      ∃ N L, n ≤ N ∧ HaltsIn U64 N (init B w) (K u6 [] L) ∧ readout B L = wf) ∧
    (∀ N e, HaltsIn U64 N (init B w) e →
      ∃ n wf L, BHaltsIn B n w wf ∧ e = K u6 [] L ∧ readout B L = wf) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U64 N (init B w) e)) := by
  obtain ⟨h1, h2, h3⟩ := u64_simulates hB hw
  refine ⟨by rw [init, encB_paper_eq hB, enc_paper_eq], ?_, ?_, h3⟩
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

theorem B1_U64 : ∃ N L, 7 ≤ N ∧ HaltsIn U64 N (init B1 [.a 2, .e 1, .a 1]) (K u6 [] L) ∧
    readout B1 L = [.e 3, .a 2, .a 2] :=
  (u64_universal B1_valid B1_wf1).2.1 7 _ B1_run

end UTM.NW64
