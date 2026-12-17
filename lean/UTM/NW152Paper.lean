/-
  U_{15,2} の証明で使った ⟨B⟩（群の並び `encB`）と語の符号 `enc` が、原典の式 (3)(4) と
  Table 1–3 の U_{15,2} の行を字義どおりに書き下したものと一致することの証明と、原典の符号化で
  述べた主定理。

  原典（Neary–Woods 2009, p. 112）: 式 (4)、V = cb、H = bbcccb、G = bc（ヘッドは G の右の c の上）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW152

namespace UTM.NW152

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap
  B1 B1_valid B1_run)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 字義どおりの符号 -/

/-- u^n（語 u の n 回の連結）。 -/
def pw (u : List Sy) (n : Nat) : List Sy := (List.replicate n u).flatten

def Hw : List Sy := [b, b, c, c, c, b]
def Vw : List Sy := [c, b]

def sepJoin : List (List Sy) → List Sy
  | [] => []
  | x :: xs => x ++ (xs.map (Vw ++ ·)).flatten

/-- Table 2・3 の U_{15,2} の行。 -/
def encP_paper (q h : Nat) : Pc → List Sy
  | .rot i => pw [c, b] 4 ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * i - 5)
  | .ae k m =>
    if m = h then pw [c, b] 3 ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * h * q + 3) ++ pw [c, c, c, b] 2 ++
      pw [c, c] (8 * k - 5)
    else pw [c, b] 5 ++ pw [c, c] (8 * m * q) ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * k - 5)
  | .aae v k m =>
    if m = h then pw [c, b] 1 ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * h * q + 3) ++ pw [c, c, c, b] 2 ++
      pw [c, c] (8 * k - 5) ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * v - 5)
    else pw [c, b] 3 ++ pw [c, c] (8 * m * q) ++ pw [c, c, c, b] 2 ++ pw [c, c] (8 * k - 5) ++
      pw [c, c, c, b] 2 ++ pw [c, c] (8 * v - 5)

/-- V² ⟨P(a_q)⟩ … V² ⟨P(a_1)⟩。 -/
def aPart (q h : Nat) : List Sy :=
  ((List.range q).reverse.map (fun i' => Vw ++ Vw ++ encP_paper q h (.rot (i' + 1)))).flatten

/-- 式 (4) の ⟨B⟩ を字義どおりに。 -/
def encB_paper (B : BTS) : List Sy :=
  Hw ++ sepJoin ((eProds B).map (fun x => encP_paper B.q B.h x.toPc)) ++ aPart B.q B.h ++ Vw ++ Vw ++ Vw

/-- Table 1 の記号の符号と式 (3) の語の符号（D = ε）。 -/
def enc_paper (B : BTS) (w : List BSym) : List Sy :=
  w.flatMap (fun x => match x with
    | .a i => pw [c, b] (8 * i - 5) ++ [b, b]
    | .e j => if j = B.h then pw [c, b] (8 * B.h * B.q + 3) ++ [b, b] else pw [c, b] (8 * j * B.q))

theorem pw_cb (n : Nat) : pw [c, b] n = unm (rb n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pw, List.replicate_succ, unm_cons] at ih ⊢; exact ih

theorem pw_cc (n : Nat) : pw [c, c] n = unm (rc n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pw, List.replicate_succ, unm_cons] at ih ⊢; exact ih

theorem pw_cccb2 : pw [c, c, c, b] 2 = unm [c, b, c, b] := rfl

theorem enc_paper_eq (B : BTS) (w : List BSym) : enc_paper B w = enc B w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [enc_paper, List.flatMap_cons] at ih ⊢
    rw [ih, enc_cons]
    congr 1
    cases x with
    | a i => simp [phi, pw_cb]
    | e j =>
      simp only [phi, phiE]
      by_cases hj : j = B.h
      · subst hj; simp [pw_cb, Nat.mul_assoc]
      · simp [hj, pw_cb, Nat.mul_assoc]

theorem encP_paper_eq (q h : Nat) (p : Pc) (hp : p.ok) : encP_paper q h p = encP q h p := by
  match p, hp with
  | .rot i, hi =>
    have hi : 1 ≤ i := hi
    have := congrArg unm (sP_rot hi q h)
    simp only [unm_append] at this
    simp only [encP_paper, encP, pw_cb, pw_cc, pw_cccb2]
    have e : unm (sP q h (.rot i)) = unm [b, b, b, b] ++ unm [c, b, c, b] ++ unm (rc (8 * i - 5)) := by
      have h2 : unm [b] ++ unm (sP q h (.rot i)) = unm [b] ++ (unm [b, b, b, b] ++ unm [c, b, c, b] ++
          unm (rc (8 * i - 5))) := by rw [this]; simp [unm]
      simpa using h2
    rw [e]; rfl
  | .ae k m, _ =>
    have := congrArg unm (sP_ae q h k m)
    simp only [unm_append] at this
    have e : unm (sP q h (.ae k m)) = unm [b, b] ++ unm (Em q h m) ++ unm [c, b, c, b] ++
        unm (rc (8 * k - 5)) := by
      have h2 : unm [b] ++ unm (sP q h (.ae k m)) = unm [b] ++ (unm [b, b] ++ unm (Em q h m) ++
          unm [c, b, c, b] ++ unm (rc (8 * k - 5))) := by rw [this]; simp [unm]
      simpa using h2
    simp only [encP_paper, encP, e]
    by_cases hm : m = h
    · simp only [if_pos hm, Em, pw_cb, pw_cc, pw_cccb2]
      subst hm; simp [unm_append, Nat.mul_assoc, rb, List.replicate]
    · simp only [if_neg hm, Em, pw_cb, pw_cc, pw_cccb2]
      simp [unm_append, Nat.mul_assoc, rb, List.replicate]
  | .aae v k m, hvk =>
    have hk : 1 ≤ k := hvk.2
    have := congrArg unm (sP_aae hk q h v m)
    simp only [unm_append] at this
    have e : unm (sP q h (.aae v k m)) = unm (Em q h m) ++ unm [c, b, c, b] ++ unm (rc (8 * k - 5)) ++
        unm [c, b, c, b] ++ unm (rc (8 * v - 5)) := by
      have h2 : unm [b] ++ unm (sP q h (.aae v k m)) = unm [b] ++ (unm (Em q h m) ++ unm [c, b, c, b] ++
          unm (rc (8 * k - 5)) ++ unm [c, b, c, b] ++ unm (rc (8 * v - 5))) := by rw [this]; simp [unm]
      simpa using h2
    simp only [encP_paper, encP, e]
    by_cases hm : m = h
    · simp only [if_pos hm, Em, pw_cb, pw_cc, pw_cccb2]
      subst hm; simp [unm_append, Nat.mul_assoc, rb, List.replicate]
    · simp only [if_neg hm, Em, pw_cb, pw_cc, pw_cccb2]
      simp [unm_append, Nat.mul_assoc, rb, List.replicate]

theorem unm_secs_gA (q h i : Nat) (hi : 1 ≤ i) : unm (secs (gA i)) = Vw ++ Vw ++ encP_paper q h (.rot i) := by
  rw [encP_paper_eq q h (.rot i) hi, secs_gA q h i]
  simp [Vw, encP, unm_append]

theorem unm_secs_gsA (q h : Nat) : ∀ Q, unm (secs (gsA Q)) =
    ((List.range Q).reverse.map (fun i' => Vw ++ Vw ++ encP_paper q h (.rot (i' + 1)))).flatten
  | 0 => rfl
  | Q + 1 => by
    rw [gsA, secs_append, unm_append, unm_secs_gA q h (Q + 1) (by omega), unm_secs_gsA q h Q,
      List.range_succ, List.reverse_append]
    simp

theorem unm_secs_gsE {B : BTS} (hB : B.Valid) : ∀ T, T ≤ NE B → unm (secs (gsE B T)) =
    ((List.range T).reverse.map (fun t => Vw ++ encP_paper B.q B.h (prodAt B t).toPc)).flatten
  | 0, _ => rfl
  | T + 1, hT => by
    have hok := UTM.NW93.prodAt_ok hB (t := T) (by omega)
    rw [gsE, secs_append, unm_append, unm_secs_gsE hB T (by omega), List.range_succ, List.reverse_append,
      secs_gV]
    simp [Vw, encP, unm_append, encP_paper_eq _ _ _ hok]

/-- **⟨B⟩ の一致**: 証明で使った群の並びの ⟨B⟩ は、式 (4) を字義どおりに書いたものと等しい。 -/
theorem encB_paper_eq {B : BTS} (hB : B.Valid) : encB_paper B = encB B := by
  have hq := hB.1
  have hNE : 1 ≤ NE B := by
    have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by have := hB.2.1; omega) hq
    simpa [NE] using this
  obtain ⟨T, hT⟩ : ∃ T, NE B = T + 1 := ⟨NE B - 1, by omega⟩
  have hfirst : firstP B = prodAt B T := by simp [firstP, prodAt, hT]
  have hok : (prodAt B T).toPc.ok := UTM.NW93.prodAt_ok hB (by omega)
  rw [encB_paper, aPart, encB, allG, eProds_eq hq, hT, hfirst, List.range_succ, List.reverse_append]
  simp only [List.reverse_singleton, List.singleton_append, List.map_cons, sepJoin, List.map_map,
    Nat.add_sub_cancel, secs_append, unm_append, List.append_assoc]
  rw [unm_secs_gsE hB T (by omega), unm_secs_gsA B.q B.h B.q, encP_paper_eq _ _ _ hok]
  simp [gTail, secs, gs1, Vw, Hw, Function.comp_def, encP, sP]

/-! ## 2. 主定理（原典の符号化で述べたもの） -/

/-- **主定理**（U_{15,2} は任意の bi-tag 系を模倣する）。有効な bi-tag 系 B と整形語 w
    （原典 Def. 2.2 の配置）について、U_{15,2} を式 (3)(4) の初期配置
    `… c ⟨B⟩ G ⟨w⟩ c …`（G = bc、状態 u1、ヘッドは G の c の上）から動かすと:
    (1) B が w から停止語 wf に達するなら、U_{15,2} は停止し、停止配置のテープから wf が読み出せる。
    (2) U_{15,2} が停止するなら、B も停止し、停止配置のテープから停止語が読み出せる。
    (3) B が停止しない ⇔ U_{15,2} が停止しない。 -/
theorem u152_universal {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    init B w = K u1 (encB_paper B ++ [b]) (c :: enc_paper B w) ∧
    (∀ n wf, BHaltsIn B n w wf →
      ∃ N L, n ≤ N ∧ HaltsIn U152 N (init B w) (K u10 [] L) ∧ readout B L = wf) ∧
    (∀ N e, HaltsIn U152 N (init B w) e →
      ∃ n wf L, BHaltsIn B n w wf ∧ e = K u10 [] L ∧ readout B L = wf) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U152 N (init B w) e)) := by
  obtain ⟨h1, h2, h3⟩ := u152_simulates hB hw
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

theorem B1_U152 : ∃ N L, 7 ≤ N ∧ HaltsIn U152 N (init B1 [.a 2, .e 1, .a 1]) (K u10 [] L) ∧
    readout B1 L = [.e 3, .a 2, .a 2] :=
  (u152_universal B1_valid B1_wf1).2.1 7 _ B1_run

end UTM.NW152
