/-
  Neary–Woods の U_{15,2} が任意の bi-tag 系を模倣することの一般証明（主定理）。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126。
  * bi-tag 系: Def. 2.2・2.3（p. 110）。定義は `NW93.lean` のもの。
  * U_{15,2} の符号化: Def. 3.1 の式 (3)・(4)（p. 112）、Table 1–3 の U_{15,2} の行:
      ⟨a_i⟩ = (cb)^{8i−5}、⟨e_j⟩ = (cb)^{8jq}、⟨e_h⟩ = (cb)^{8hq+3} bb、S = (cc)²、G = bc、N = bb、
      D = ε、V = cb、H = bbcccb、
      ⟨P(a_i)⟩ = (cb)⁴ (cccb)² (cc)^{8i−5}、
      ⟨P(e_j, a_i)⟩ = (cb)⁵ (cc)^{8mq} (cccb)² (cc)^{8k−5}（= a_k e_m）、
                     (cb)³ (cccb)² (cc)^{8hq+3} (cccb)² (cc)^{8k−5}（= a_k e_h）、
                     (cb)³ (cc)^{8mq} (cccb)² (cc)^{8k−5} (cccb)² (cc)^{8v−5}（= a_v a_k e_m）、
                     cb (cccb)² (cc)^{8hq+3} (cccb)² (cc)^{8k−5} (cccb)² (cc)^{8v−5}（= a_v a_k e_h）。
    初期配置のヘッドは G の右の記号（c）の上（式 (3) の下の注）。
  * U_{15,2} の表: Table 16（p. 121）。機械語レベルの補題は `NW152Core.lean`。

  主定理 `u152_universal`（`NW152Paper.lean`）の仮定: `Valid`（q ≥ 1、h ≥ 2）と原典どおりの整形語。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW152Core
import UTM.BTSim
import UTM.NW93Paper

namespace UTM.NW152

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 規則の符号化と印字（サイクル 2） -/

/-- ⟨P(e, a)⟩ のうち ⟨e_m⟩ を印字する部分（対の 2 番目の記号の並び）。 -/
def Em (q h m : Nat) : List Sy :=
  if m = h then [b, c, b, c, b] ++ rc (8 * (h * q) + 3) else [b, b, b] ++ rc (8 * (m * q))

/-- 群の並びとしての Em ++ [c]。 -/
def Ge (q h m : Nat) : List Nat := if m = h then [1, 1, 8 * (h * q) + 4] else [0, 0, 8 * (m * q) + 1]

/-- 規則の符号の群の並び。 -/
def gp (q h : Nat) : Pc → List Nat
  | .rot i => [0, 0, 0, 1, 1, 8 * i - 5]
  | .ae k m => [0, 0] ++ Ge q h m ++ [1, 8 * k - 5]
  | .aae v k m => Ge q h m ++ [1, 8 * k - 4, 1, 8 * v - 5]

/-- 規則の符号の対の 2 番目の記号の並び。 -/
def sP (q h : Nat) (p : Pc) : List Sy := secs (gp q h p)

/-- 規則の符号 ⟨P⟩。 -/
def encP (q h : Nat) (p : Pc) : List Sy := unm (sP q h p)

/-- ⟨e_m⟩（Table 1）。 -/
def phiE (q h m : Nat) : List Sy :=
  if m = h then unm (rb (8 * (h * q) + 3)) ++ [b, b] else unm (rb (8 * (m * q)))

/-- 規則の模倣で印字される語（サイクル 1 の終わりの cb を含む）。 -/
def outP (q h : Nat) : Pc → List Sy
  | .rot i => unm (rb (8 * i - 5)) ++ [b, b]
  | .ae k m => unm (rb (8 * k - 5)) ++ [b, b] ++ phiE q h m
  | .aae v k m => unm (rb (8 * v - 5)) ++ [b, b] ++ unm (rb (8 * k - 5)) ++ [b, b] ++ phiE q h m

theorem rc_comm (n : Nat) : [c] ++ rc n = rc n ++ [c] := by
  rw [← rc_succ']; rfl

theorem rc_comm' (n : Nat) : c :: rc n = rc n ++ [c] := by
  rw [← rc_succ']; rfl

theorem c_rc (n : Nat) (X : List Sy) : c :: (List.replicate n c ++ X) = List.replicate n c ++ c :: X := by
  have := congrArg (· ++ X) (rc_comm' n)
  simpa using this

theorem secs_Ge (q h m : Nat) : secs (Ge q h m) = Em q h m ++ [c] := by
  unfold Ge Em
  split
  · simp only [secs, List.flatMap_cons, List.flatMap_nil, gs1, List.append_nil]
    rw [show rc (8 * (h * q) + 4) = rc (8 * (h * q) + 3) ++ [c] from rc_succ' _]
    rfl
  · simp [secs, gs1, rc_succ']

theorem sP_rot {i : Nat} (hi : 1 ≤ i) (q h : Nat) :
    [b] ++ sP q h (.rot i) = [b, b, b, b, b] ++ [c, b, c, b] ++ rc (8 * i - 5) := by
  simp [sP, gp, secs, gs1]

theorem sP_ae (q h k m : Nat) :
    [b] ++ sP q h (.ae k m) = [b, b, b] ++ Em q h m ++ [c, b, c, b] ++ rc (8 * k - 5) := by
  simp only [sP, gp, secs_append, secs_Ge]
  simp [secs, gs1]

theorem sP_aae {k : Nat} (hk : 1 ≤ k) (q h v m : Nat) :
    [b] ++ sP q h (.aae v k m) =
      [b] ++ Em q h m ++ [c, b, c, b] ++ rc (8 * k - 5) ++ [c, b, c, b] ++ rc (8 * v - 5) := by
  simp only [sP, gp, secs_append, secs_Ge]
  rw [show 8 * k - 4 = 8 * k - 5 + 1 by omega]
  simp [secs, gs1, rc_succ']

/-- 記号 a の部分（(cccb)² (cc)^{n+1}）の印字: 右端へ (cb)^n bb。 -/
theorem aprint (P1 s0 : List Sy) (n : Nat) {Z : List Sy} (hZ : Good Z) :
    Reach (K' u7 (P1 ++ unm (s0 ++ [c, b, c, b] ++ rc (n + 1)) ++ Z) [])
      (K' u7 (P1 ++ unm (s0 ++ [c]) ++ mrk ([b, c, b, c] ++ rc n) ++ Z ++ (unm (rb n) ++ [b, b])) []) ∧
    Good (mrk ([b, c, b, c] ++ rc n) ++ Z ++ (unm (rb n) ++ [b, b])) := by
  have h1 := pAs P1 (s0 ++ [c, b, c, b]) n hZ
  have hZ1 := Good_As hZ n
  have h2 := pB1 P1 (s0 ++ [c, b]) hZ1
  have hZ2 := Good_B1 hZ1
  have h3 := pB1 P1 s0 hZ2
  have hZ3 := Good_B1 hZ2
  have e : mrk [b, c] ++ (mrk [b, c] ++ (mrk (rc n) ++ Z ++ unm (rb n)) ++ [b]) ++ [b] =
      mrk ([b, c, b, c] ++ rc n) ++ Z ++ (unm (rb n) ++ [b, b]) := by simp [mrk_append]
  refine ⟨h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.of_eq (by simp)).trans
    (h3.trans (Reach.of_eq ?_))))), ?_⟩
  · congr 1; simp only [mrk_append, List.append_assoc]; simp
  · rw [← e]; simpa using hZ3

/-- ⟨e_m⟩ の部分の印字と、サイクル 3 の始まり。 -/
theorem eprint (q h m : Nat) (P1 pfx : List Sy) {Z : List Sy} (hZ : Good Z) :
    ∃ pre ws, pre ++ ws = pfx ++ [b] ++ Em q h m ++ [c] ∧
      Reach (K' u7 (P1 ++ unm (pfx ++ [b] ++ Em q h m ++ [c]) ++ Z) [])
        (K u14 (P1 ++ unm pre) (mrk ws ++ Z ++ phiE q h m)) := by
  by_cases hm : m = h
  · have hE : Em q h m = [b, c, b, c, b] ++ rc (8 * (h * q) + 3) := by simp [Em, hm]
    have hP : phiE q h m = unm (rb (8 * (h * q) + 3)) ++ [b, b] := by simp [phiE, hm]
    rw [hE, hP]
    generalize 8 * (h * q) + 3 = N
    refine ⟨pfx ++ [b], [b, c, b, c, b, c] ++ rc N, ?_, ?_⟩
    · simp only [List.append_assoc]; congr 1; simp [rc_comm']
    · have e : pfx ++ [b] ++ ([b, c, b, c, b] ++ rc N) ++ [c] = (pfx ++ [b, b, c, b, c, b]) ++ rc (N + 1) := by
        rw [rc_succ']; simp
      rw [e]
      have h1 := pAs P1 (pfx ++ [b, b, c, b, c, b]) N hZ
      have hZ1 := Good_As hZ N
      have h2 := pB1 P1 (pfx ++ [b, b, c, b]) hZ1
      have hZ2 := Good_B1 hZ1
      have h3 := pB1 P1 (pfx ++ [b, b]) hZ2
      have hZ3 := Good_B1 hZ2
      have h4 := pB2 P1 pfx hZ3
      refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.of_eq (by simp)).trans
        (h3.trans ((Reach.of_eq (by simp)).trans (h4.trans (Reach.of_eq ?_)))))))
      simp [mrk_append]
  · have hE : Em q h m = [b, b, b] ++ rc (8 * (m * q)) := by simp [Em, hm]
    have hP : phiE q h m = unm (rb (8 * (m * q))) := by simp [phiE, hm]
    rw [hE, hP]
    generalize 8 * (m * q) = N
    refine ⟨pfx ++ [b, b, b], [b, c] ++ rc N, ?_, ?_⟩
    · simp only [List.append_assoc]; congr 1; simp [rc_comm']
    · have e : pfx ++ [b] ++ ([b, b, b] ++ rc N) ++ [c] = (pfx ++ [b, b, b, b]) ++ rc (N + 1) := by
        rw [rc_succ']; simp
      rw [e]
      have h1 := pAs P1 (pfx ++ [b, b, b, b]) N hZ
      have hZ1 := Good_As hZ N
      have h2 := pB2 P1 (pfx ++ [b, b]) hZ1
      refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq ?_)))
      simp [mrk_append]

/-- **サイクル 2**: 索引された規則の符号（直前の V・H の cb を含めて `[b] ++ sP`）を右から読み、
    出力を右端へ書き、u14 でサイクル 3 に入る。 -/
theorem cyc2 (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) {Z : List Sy} (hZ : Good Z) :
    ∃ pre ws out, pre ++ ws = [b] ++ sP q h p ∧ [c, b] ++ out = outP q h p ∧
      Reach (K' u7 (P1 ++ unm ([b] ++ sP q h p) ++ Z) []) (K u14 (P1 ++ unm pre) (mrk ws ++ Z ++ out)) := by
  match p, hp with
  | .rot i, hi =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp [Pc.ok] at hi; omega⟩
    have e8 : 8 * (i' + 1) - 5 = 8 * i' + 2 + 1 := by omega
    rw [sP_rot (by omega), e8]
    obtain ⟨h1, hZ1⟩ := aprint P1 [b, b, b, b, b] (8 * i' + 2) hZ
    have h2 := pB2 P1 [b, b, b] hZ1
    refine ⟨[b, b, b, b], [b, c] ++ [b, c, b, c] ++ rc (8 * i' + 2), unm (rb (8 * i' + 2)) ++ [b, b],
      ?_, ?_, ?_⟩
    · simp [rc_succ', List.replicate_succ]
    · simp only [outP, e8]; simp [List.replicate_succ]
    · refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq ?_)))
      simp [mrk_append]
  | .ae k m, hk =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hk; omega⟩
    have e8 : 8 * (k' + 1) - 5 = 8 * k' + 2 + 1 := by omega
    rw [sP_ae, e8]
    obtain ⟨h1, hZ1⟩ := aprint P1 ([b, b, b] ++ Em q h m) (8 * k' + 2) hZ
    obtain ⟨pe, we, hpe, he⟩ := eprint q h m P1 [b, b] hZ1
    refine ⟨pe, we ++ [b, c, b, c] ++ rc (8 * k' + 2), unm (rb (8 * k' + 2)) ++ [b, b] ++ phiE q h m,
      ?_, ?_, ?_⟩
    · simp only [List.append_assoc] at hpe ⊢
      rw [← List.append_assoc pe we, hpe]; simp [List.replicate_succ]
    · simp only [outP, e8]; simp [List.replicate_succ]
    · refine h1.trans ((Reach.of_eq (by simp)).trans (he.trans (Reach.of_eq ?_)))
      simp [mrk_append]
  | .aae v k m, hvk =>
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by simp [Pc.ok] at hvk; omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hvk; omega⟩
    have ev : 8 * (v' + 1) - 5 = 8 * v' + 2 + 1 := by omega
    have ek : 8 * (k' + 1) - 5 = 8 * k' + 3 := by omega
    rw [sP_aae (by omega), ev, ek]
    obtain ⟨h1, hZ1⟩ := aprint P1 ([b] ++ Em q h m ++ [c, b, c, b] ++ rc (8 * k' + 3)) (8 * v' + 2) hZ
    obtain ⟨h2, hZ2⟩ := aprint P1 ([b] ++ Em q h m) (8 * k' + 3) hZ1
    obtain ⟨pe, we, hpe, he⟩ := eprint q h m P1 [] hZ2
    refine ⟨pe, we ++ [b, c, b, c] ++ rc (8 * k' + 3) ++ [b, c, b, c] ++ rc (8 * v' + 2),
      unm (rb (8 * v' + 2)) ++ [b, b] ++ unm (rb (8 * k' + 3)) ++ [b, b] ++ phiE q h m, ?_, ?_, ?_⟩
    · simp only [List.append_assoc] at hpe ⊢
      rw [← List.append_assoc pe we, hpe]; simp [List.replicate_succ, c_rc]
    · simp only [outP, ev, ek]; simp [List.replicate_succ]
    · refine h1.trans ((Reach.of_eq ?_).trans (h2.trans ((Reach.of_eq (by simp)).trans
        (he.trans (Reach.of_eq ?_)))))
      · rw [rc_succ' (8 * k' + 3)]; simp
      · simp [mrk_append]

/-! ## 2. 1 サイクル全体と停止 -/

theorem Good_Z0 (Y : List Sy) (n : Nat) (hY : Y ≠ []) {R' : List Sy} (hR : NC (b :: R'))
    (hl : (b :: R').getLast? ≠ some c) :
    Good (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]) := by
  refine ⟨Z0_NC Y n hR hl, ?_, ?_⟩
  · obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hY; simp
  · rw [List.getLast?_append]; simp

/-- **1 サイクル（停止しない場合）**。 -/
theorem cycle (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) (G : List Nat) (t : Nat)
    (hG : G.length = 2 * t + 1) {R' : List Sy} (hR : NC (b :: R')) (hl : (b :: R').getLast? ≠ some c)
    {Rt0 : List Sy} (hRc : R' ++ [c, b] = c :: Rt0) :
    Reach1 (K u1 (P1 ++ unm ([b] ++ sP q h p) ++ unm (secs G) ++ [b])
        (c :: (unm (rb (2 * t + 1)) ++ ([b, b] ++ R'))))
      (K u1 (P1 ++ unm ([b] ++ sP q h p) ++ unm (secs G) ++ unm (rc (2 * t + 2)) ++ [b])
        (c :: (R' ++ outP q h p))) := by
  have h1 := C1 ([b, b] ++ R') G (P1 ++ unm ([b] ++ sP q h p)) [] 0 0
  have h2 := end1 (P1 ++ unm ([b] ++ sP q h p)) (secs G) (2 * t + 1) hR hl
  have hGne : secs G ≠ [] := by
    obtain ⟨r, G', rfl⟩ := List.exists_cons_of_ne_nil (show G ≠ [] by intro h; simp [h] at hG)
    simp [secs, gs1]
  have hZ := Good_Z0 (secs G) (2 * t + 1) hGne hR hl
  obtain ⟨pre, ws, out, hpw, hout, h3⟩ := cyc2 q h p hp P1 hZ
  have h4 := restore (ws ++ secs G ++ rc (2 * t + 1 + 1) ++ [b]) (P1 ++ unm pre) (R' ++ [c, b] ++ out)
  have h5 := fin3 (P1 ++ unm pre ++ unm (ws ++ secs G ++ rc (2 * t + 1 + 1))) (Rt0 ++ out)
  rw [hG] at h1
  simp only [Nat.zero_add, List.append_nil] at h1
  refine rtrans1 (Reach.of_eq ?_) (rtrans1 h1 (h2.trans ((Reach.of_eq (by simp)).trans (h3.trans
    ((Reach.of_eq ?_).trans (h4.trans ((Reach.of_eq ?_).trans (h5.trans (Reach.of_eq ?_)))))))))
  · simp [Acfg]
  · congr 1; simp [mrk_append]
  · congr 1
    · simp [unm_append]
    · rw [hRc]; rfl
  · congr 1
    · rw [← hpw, show 2 * t + 2 = 2 * t + 1 + 1 by omega]; simp [unm_append]
    · rw [← hout]
      have : R' ++ [c, b] ++ out = c :: (Rt0 ++ out) := by rw [hRc]; rfl
      rw [← List.append_assoc, this]

/-- **停止**: 索引が H の cb まで使い切ると (u10, b) で止まる。 -/
theorem haltcyc (G : List Nat) {R' : List Sy} (hR : NC (b :: R')) (hl : (b :: R').getLast? ≠ some c) :
    Reach1 (K u1 ([b, b, c, c] ++ unm (secs G) ++ [b]) (c :: (unm (rb G.length) ++ ([b, b] ++ R'))))
      (K u10 [] (b :: b :: b :: c :: (mrk (secs G) ++ mrk (rc (G.length + 1)) ++ [b, b] ++ R' ++ [c, b]))) := by
  have h1 := C1 ([b, b] ++ R') G [b, b, c, c] [] 0 0
  have h2 := halt1 (secs G) G.length hR hl
  simp only [Nat.zero_add, List.append_nil] at h1
  exact rtrans1 (Reach.of_eq (by simp [Acfg])) (rtrans1 h1 h2)

/-! ## 3. bi-tag 系の符号化（Def. 3.1、Table 1 の U_{15,2} の行） -/

/-- 記号の符号（Table 1）: ⟨a_i⟩N = (cb)^{8i−5} bb、⟨e_j⟩ = (cb)^{8jq}（j ≠ h）、⟨e_h⟩ = (cb)^{8hq+3} bb。 -/
def phi (B : BTS) : BSym → List Sy
  | .a i => unm (rb (8 * i - 5)) ++ [b, b]
  | .e j => phiE B.q B.h j

def enc (B : BTS) (w : List BSym) : List Sy := w.flatMap (phi B)

theorem enc_cons (B : BTS) (x : BSym) (w : List BSym) : enc B (x :: w) = phi B x ++ enc B w := by
  simp [enc]
theorem enc_append (B : BTS) (w v : List BSym) : enc B (w ++ v) = enc B w ++ enc B v := by
  simp [enc]

/-- 対 cb・bb の並び。 -/
inductive CBs : List Sy → Prop
  | nil : CBs []
  | cb {l : List Sy} : CBs l → CBs (c :: b :: l)
  | bb {l : List Sy} : CBs l → CBs (b :: b :: l)

theorem CBs.append {X Y : List Sy} (hX : CBs X) (hY : CBs Y) : CBs (X ++ Y) := by
  induction hX with
  | nil => exact hY
  | cb _ ih => exact .cb ih
  | bb _ ih => exact .bb ih

theorem CBs_unm_rb : ∀ n, CBs (unm (rb n))
  | 0 => .nil
  | n + 1 => .cb (CBs_unm_rb n)

theorem CBs_bb : CBs [b, b] := .bb .nil

theorem CBs_phiE (q h m : Nat) : CBs (phiE q h m) := by
  unfold phiE; split
  · exact (CBs_unm_rb _).append CBs_bb
  · exact CBs_unm_rb _

theorem CBs_enc (B : BTS) : ∀ w, CBs (enc B w)
  | [] => .nil
  | x :: w => by
    rw [enc_cons]; refine CBs.append ?_ (CBs_enc B w)
    cases x with
    | a i => exact (CBs_unm_rb _).append CBs_bb
    | e j => exact CBs_phiE _ _ _

theorem CBs_NC {X : List Sy} (h : CBs X) : NC (b :: X) ∧ (b :: X).getLast? ≠ some c := by
  induction h with
  | nil => exact ⟨⟨by simp, trivial⟩, by simp⟩
  | @cb l _ ih =>
    refine ⟨⟨by simp, ⟨fun _ => by simp, ih.1⟩⟩, ?_⟩
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact ih.2
  | @bb l _ ih =>
    refine ⟨⟨by simp, ⟨by simp, ih.1⟩⟩, ?_⟩
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact ih.2

theorem enc_head (B : BTS) (hq : 1 ≤ B.q) {w : List BSym} (hw : ∀ x ∈ w, symOk B x) :
    ∃ Rt, enc B w ++ [c, b] = c :: Rt := by
  cases w with
  | nil => exact ⟨[b], rfl⟩
  | cons x w =>
    have hx := hw x (by simp)
    rw [enc_cons]
    cases x with
    | a i =>
      obtain ⟨n, hn⟩ : ∃ n, 8 * i - 5 = n + 1 := ⟨8 * i - 6, by simp [symOk, okA] at hx; omega⟩
      exact ⟨_, by simp only [phi, hn]; rfl⟩
    | e j =>
      have hj : 1 ≤ j := hx.1
      show ∃ Rt, phiE B.q B.h j ++ enc B w ++ [c, b] = c :: Rt
      unfold phiE
      split
      · obtain ⟨n, hn⟩ : ∃ n, 8 * (B.h * B.q) + 3 = n + 1 := ⟨8 * (B.h * B.q) + 2, rfl⟩
        exact ⟨b :: (unm (rb n) ++ [b, b] ++ enc B w ++ [c, b]), by rw [hn]; rfl⟩
      · have : 1 ≤ j * B.q := Nat.mul_le_mul hj hq
        obtain ⟨n, hn⟩ : ∃ n, 8 * (j * B.q) = n + 1 := ⟨8 * (j * B.q) - 1, by omega⟩
        exact ⟨b :: (unm (rb n) ++ enc B w ++ [c, b]), by rw [hn]; rfl⟩

theorem outP_toPc (B : BTS) (p : Prod) : outP B.q B.h p.toPc = enc B p.out := by
  cases p <;> simp [outP, Prod.toPc, enc, phi, Prod.out]

theorem outP_rot (B : BTS) (i : Nat) : outP B.q B.h (.rot i) = enc B [.a i] := by
  simp [outP, enc, phi]

/-! ### 左の領域 ⟨B⟩ S*（群の並びとして） -/

/-- V² ⟨P(a_i)⟩ の群（8 個）。 -/
def gA (i : Nat) : List Nat := [0, 0, 0, 0, 0, 1, 1, 8 * i - 5]

/-- V ⟨P(e, a)⟩ の群（8 個）。 -/
def gV (B : BTS) (p : Prod) : List Nat := 0 :: gp B.q B.h p.toPc

/-- V³ S^s の群（3 個）。S = (cc)²。 -/
def gTail (s : Nat) : List Nat := [0, 0, 2 * s]

def gsA : Nat → List Nat
  | 0 => []
  | i + 1 => gA (i + 1) ++ gsA i

def gsE (B : BTS) : Nat → List Nat
  | 0 => []
  | t + 1 => gV B (prodAt B t) ++ gsE B t

/-- H の cb、左端の ⟨P(e_{h−1}, a_q)⟩、残りの V⟨P(e, a)⟩、V²⟨P(a_i)⟩、V³ S^s。 -/
def allG (B : BTS) (s : Nat) : List Nat :=
  [0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ gsA B.q ++ gTail s

/-- ⟨B⟩（式 (4)）。先頭の bbcc は H = bbcccb の最初の 4 記号（cb は `allG` の先頭の群）。 -/
def encB (B : BTS) : List Sy := [b, b, c, c] ++ unm (secs (allG B 0))

/-- サイクルの始めの配置（式 (3)）: 状態 u1、テープ … c ⟨B⟩ S^s G ⟨w⟩ c …、ヘッドは G = bc の c の上。 -/
def rep (B : BTS) (w : List BSym) (s : Nat) : Cfg St Empty Sy :=
  K u1 (encB B ++ unm (rc (2 * s)) ++ [b]) (c :: enc B w)

theorem secs_gTail (s : Nat) : secs (gTail s) = secs (gTail 0) ++ rc (2 * s) := by
  simp [gTail, secs, gs1]

theorem region_eq (B : BTS) (s : Nat) :
    encB B ++ unm (rc (2 * s)) = [b, b, c, c] ++ unm (secs (allG B s)) := by
  simp only [encB, allG, secs_append, secs_gTail s, unm_append, List.append_assoc]

theorem gp_len (q h : Nat) (p : Prod) : (gp q h p.toPc).length = 7 := by
  cases p with
  | ae k m => simp only [Prod.toPc, gp, Ge]; split <;> rfl
  | aae v k m => simp only [Prod.toPc, gp, Ge]; split <;> rfl

theorem gsA_length : ∀ i, (gsA i).length = 8 * i
  | 0 => rfl
  | i + 1 => by simp [gsA, gA, gsA_length i]; omega

theorem gsE_length (B : BTS) : ∀ t, (gsE B t).length = 8 * t
  | 0 => rfl
  | t + 1 => by
    simp only [gsE, List.length_append, gsE_length B t, gV, List.length_cons, gp_len]
    omega

theorem gsA_split {i : Nat} (hi : 1 ≤ i) : ∀ Q, i ≤ Q → ∃ X, gsA Q = X ++ gA i ++ gsA (i - 1)
  | 0, h => by omega
  | Q + 1, h => by
    by_cases hq : i = Q + 1
    · subst hq; exact ⟨[], by simp [gsA]⟩
    · obtain ⟨X, hX⟩ := gsA_split hi Q (by omega)
      exact ⟨gA (Q + 1) ++ X, by simp [gsA, hX]⟩

theorem gsE_split (B : BTS) {t : Nat} : ∀ T, t < T → ∃ X, gsE B T = X ++ gV B (prodAt B t) ++ gsE B t
  | 0, h => by omega
  | T + 1, h => by
    by_cases ht : t = T
    · subst ht; exact ⟨[], by simp [gsE]⟩
    · obtain ⟨X, hX⟩ := gsE_split B (t := t) T (by omega)
      exact ⟨gV B (prodAt B T) ++ X, by simp [gsE, hX]⟩

theorem secs_gA (q h i : Nat) : secs (gA i) = [b] ++ ([b] ++ sP q h (.rot i)) := by
  simp [gA, sP, gp, secs, gs1]

theorem secs_gV (B : BTS) (p : Prod) : secs (gV B p) = [b] ++ sP B.q B.h p.toPc := by
  simp [gV, sP, secs, gs1]

/-- 回転 P(a_i) の索引: 左の領域の右端 8i − 5 群。 -/
theorem region_split_A (B : BTS) {i : Nat} (hi : okA B i) (s : Nat) :
    ∃ P1, encB B ++ unm (rc (2 * s)) =
      P1 ++ unm ([b] ++ sP B.q B.h (.rot i)) ++ unm (secs (gsA (i - 1) ++ gTail s)) := by
  obtain ⟨X, hX⟩ := gsA_split hi.1 B.q hi.2
  refine ⟨[b, b, c, c] ++ unm (secs ([0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ X) ++ [b]),
    ?_⟩
  rw [region_eq, allG, hX]
  simp only [secs_append, secs_gA B.q B.h i, unm_append, List.append_assoc]

/-- P(e_j, a_i) の索引: 左の領域の右端 8jq + 8i − 5 群。 -/
theorem region_split_E {B : BTS} (hB : B.Valid) {J i : Nat} (hj : J + 1 < B.h) (hi : okA B i)
    (s : Nat) : ∃ P1, encB B ++ unm (rc (2 * s)) =
      P1 ++ unm ([b] ++ sP B.q B.h (B.P (J + 1) i).toPc) ++
        unm (secs (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s)) := by
  obtain ⟨hq, hh, hP⟩ := hB
  have hpair : pair B.q (J * B.q + (i - 1)) = (J + 1, i) := by
    rw [pair_eq hq J (i - 1) (by have := hi.2; omega)]; congr 1; have := hi.1; omega
  have hle : J * B.q + (i - 1) ≤ NE B - 1 := by
    simp only [NE]
    have e : (B.h - 1) * B.q = (B.h - 2) * B.q + B.q := by
      rw [show B.h - 1 = B.h - 2 + 1 by omega, Nat.succ_mul]
    have : J * B.q ≤ (B.h - 2) * B.q := Nat.mul_le_mul_right _ (by omega)
    have := hi.2; have := hi.1; omega
  rw [region_eq]
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨X, hX⟩ := gsE_split B (NE B - 1) hlt
    refine ⟨[b, b, c, c] ++ unm (secs ([0] ++ gp B.q B.h (firstP B).toPc ++ X)), ?_⟩
    have hpa : prodAt B (J * B.q + (i - 1)) = B.P (J + 1) i := by simp [prodAt, hpair]
    rw [allG, hX, hpa]
    simp only [secs_append, secs_gV, unm_append, List.append_assoc]
  · have hf : firstP B = B.P (J + 1) i := by simp [firstP, ← heq, hpair]
    refine ⟨[b, b, c, c], ?_⟩
    rw [allG, ← heq, hf]
    simp [secs_append, unm_append, sP, secs, gs1]

theorem allG_length {B : BTS} (hB : B.Valid) (s : Nat) :
    (allG B s).length = 8 * (B.h * B.q) + 3 := by
  obtain ⟨hq, hh, _⟩ := hB
  simp only [allG, List.length_append, gp_len, gsE_length, gsA_length, gTail,
    List.length_cons, List.length_nil, NE]
  have e : B.h * B.q = (B.h - 1) * B.q + B.q := by
    rw [show B.h = B.h - 1 + 1 from by omega, Nat.add_mul, Nat.one_mul]; simp
  have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (by omega) hq
  omega

/-! ## 4. 1 ステップの模倣と停止 -/

theorem gTail_len (s : Nat) : (gTail s).length = 3 := rfl

theorem enc_ea {B : BTS} {j : Nat} (hj : j ≠ B.h) (i : Nat) (w0 : List BSym) :
    enc B (.e j :: .a i :: w0) = unm (rb (8 * (j * B.q) + (8 * i - 5))) ++ ([b, b] ++ enc B w0) := by
  simp only [enc_cons, phi, phiE, if_neg hj, rb_add, unm_append, List.append_assoc]

/-- **1 ステップの模倣**: bi-tag 系の 1 ステップ w ⊢ w′ を、U_{15,2} は表現 `rep w s` から
    表現 `rep w′ s′` へ 1 ステップ以上で模倣する。 -/
theorem step_sim {B : BTS} (hB : B.Valid) {w w' : List BSym} (hs : BStep B w w') (hw : WF1 B w)
    (s : Nat) : ∃ s', Reach1 (rep B w s) (rep B w' s') := by
  obtain ⟨hok, _, _⟩ := hw
  cases hs with
  | rot i w0 =>
    have hi : okA B i := hok (.a i) (by simp)
    have hw0 : ∀ x ∈ w0, symOk B x := fun x hx => hok x (by simp [hx])
    obtain ⟨P1, hP1⟩ := region_split_A B hi s
    obtain ⟨hR, hl⟩ := CBs_NC (CBs_enc B w0)
    obtain ⟨Rt0, hRc⟩ := enc_head B hB.1 hw0
    have hc := cycle B.q B.h (.rot i) hi.1 P1 (gsA (i - 1) ++ gTail s) (4 * i - 3)
      (by simp [gsA_length, gTail]; have := hi.1; omega) hR hl hRc
    refine ⟨s + (4 * i - 2), ?_⟩
    simp only [rep]
    rw [hP1, enc_cons]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
    · simp only [phi]; rw [show 8 * i - 5 = 2 * (4 * i - 3) + 1 by have := hi.1; omega]; simp
    · have e1 : encB B ++ unm (rc (2 * (s + (4 * i - 2)))) =
          encB B ++ unm (rc (2 * s)) ++ unm (rc (2 * (4 * i - 3) + 2)) := by
        rw [show 2 * (s + (4 * i - 2)) = 2 * s + (2 * (4 * i - 3) + 2) by have := hi.1; omega,
          rc_add, unm_append, List.append_assoc]
      rw [e1, hP1, enc_append, ← outP_rot]
  | prod j i w0 hj =>
    have hjok : okE B j := hok (.e j) (by simp)
    have hi : okA B i := hok (.a i) (by simp)
    have hw0 : ∀ x ∈ w0, symOk B x := fun x hx => hok x (by simp [hx])
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by have := hjok.1; omega⟩
    have hJ : J + 1 < B.h := by have := hjok.2; omega
    obtain ⟨P1, hP1⟩ := region_split_E hB hJ hi s
    have hPok := toPc_ok (hB.2.2 (J + 1) i (by omega) hJ hi)
    obtain ⟨hR, hl⟩ := CBs_NC (CBs_enc B w0)
    obtain ⟨Rt0, hRc⟩ := enc_head B hB.1 hw0
    have ht : 8 * ((J + 1) * B.q) + (8 * i - 5) = 2 * (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; have := hi.1; omega
    have hc := cycle B.q B.h (B.P (J + 1) i).toPc hPok P1
      (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s) (4 * (J * B.q + (i - 1)) + 4 * B.q + 1)
      (by simp [gsE_length, gsA_length, gTail]; have := hi.1; omega) hR hl hRc
    refine ⟨s + (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1, ?_⟩
    simp only [rep]
    rw [hP1, enc_ea hj, ht]
    refine rtrans1 (Reach.of_eq rfl) (hc.trans (Reach.of_eq ?_))
    have e1 : encB B ++ unm (rc (2 * (s + (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1))) =
        encB B ++ unm (rc (2 * s)) ++ unm (rc (2 * (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 2)) := by
      rw [show 2 * (s + (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1) =
          2 * s + (2 * (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 2) by omega,
        rc_add, unm_append, List.append_assoc]
    rw [e1, hP1, enc_append, ← outP_toPc]

/-- 停止配置のテープ（原典 p. 122 の「u10, bb bc bb ⟨P(e_{h−1}, a_q)⟩′ …」）。 -/
def finList (B : BTS) (s : Nat) (w0 : List BSym) : List Sy :=
  b :: b :: b :: c :: (mrk (secs (allG B s)) ++ mrk (rc (8 * (B.h * B.q) + 3 + 1)) ++ [b, b] ++
    enc B w0 ++ [c, b])

/-- **停止の模倣**: 停止語（左端が e_h）の表現から、U_{15,2} は 1 ステップ以上で (u10, b) に達して止まる。 -/
theorem halt_sim {B : BTS} (hB : B.Valid) (w0 : List BSym) (s : Nat) :
    Reach1 (rep B (.e B.h :: w0) s) (K u10 [] (finList B s w0)) := by
  obtain ⟨hR, hl⟩ := CBs_NC (CBs_enc B w0)
  have hc := haltcyc (allG B s) hR hl
  rw [allG_length hB] at hc
  simp only [rep, finList]
  rw [region_eq, enc_cons]
  refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq rfl))
  simp [phi, phiE]

/-! ## 5. 停止配置からの読み出し

  停止配置のテープを位置 0 から 2 記号ずつの対に分けると、右端の印字 cb の前に
  ⟨w₀⟩ の記号 (cb)^{8i−5} bb が並び、その左に停止記号の区切り bb と、読み終えた対 bc が来る。
  対の列を右から見て、bb で区切られた cb の連を数えれば w₀ が戻る。 -/

def pairsOf : List Sy → List (Sy × Sy)
  | x :: y :: l => (x, y) :: pairsOf l
  | _ => []

/-- 右から見た対の列（右端の印字と最後の bb を除いたもの）で、cb の連の長さを bb ごとに出す。 -/
def go : Nat → List (Sy × Sy) → List Nat
  | m, (c, b) :: l => go (m + 1) l
  | m, (b, b) :: l => m :: go 0 l
  | _, _ => []

/-- 停止配置のテープから停止語を読み出す。 -/
def readout (B : BTS) (L : List Sy) : List BSym :=
  .e B.h :: ((go 0 ((pairsOf L).dropLast.reverse.drop 1)).reverse.map (fun m => .a ((m + 5) / 8)))

theorem pairsOf_mrk (t X : List Sy) : pairsOf (mrk t ++ X) = t.map (fun y => (b, y)) ++ pairsOf X := by
  induction t with
  | nil => rfl
  | cons y t ih => simp [mrk_cons, pairsOf, ih]

theorem pairsOf_unm (t X : List Sy) : pairsOf (unm t ++ X) = t.map (fun y => (c, y)) ++ pairsOf X := by
  induction t with
  | nil => rfl
  | cons y t ih => simp [unm_cons, pairsOf, ih]

def alen : BSym → Nat
  | .a i => 8 * i - 5
  | .e _ => 0

def blk (x : BSym) : List (Sy × Sy) := List.replicate (alen x) (c, b) ++ [(b, b)]

theorem pairsOf_enc (B : BTS) (X : List Sy) : ∀ w0 : List BSym, (∀ x ∈ w0, ∃ i, x = .a i) →
    pairsOf (enc B w0 ++ X) = w0.flatMap blk ++ pairsOf X
  | [], _ => rfl
  | x :: w0, h => by
    obtain ⟨i, rfl⟩ := h x (by simp)
    rw [enc_cons, phi, List.append_assoc, List.append_assoc, pairsOf_unm, List.flatMap_cons]
    simp only [List.cons_append, List.nil_append, pairsOf]
    rw [pairsOf_enc B X w0 (fun y hy => h y (by simp [hy]))]
    simp [blk, alen, List.map_replicate]

theorem go_rep (l : List (Sy × Sy)) : ∀ (r m : Nat),
    go m (List.replicate r (c, b) ++ (b, b) :: l) = (m + r) :: go 0 l
  | 0, m => by simp [go]
  | r + 1, m => by
    rw [List.replicate_succ, List.cons_append, go, go_rep l r (m + 1)]
    congr 1; omega

theorem go_blocks (rest : List (Sy × Sy)) : ∀ ws : List BSym,
    go 0 ((ws.flatMap blk) ++ rest) = ws.map alen ++ go 0 rest
  | [] => by simp
  | x :: ws => by
    rw [List.flatMap_cons, List.append_assoc, blk, List.append_assoc, List.singleton_append, go_rep,
      go_blocks rest ws]
    simp

theorem rev_blocks : ∀ ws : List BSym,
    (ws.flatMap blk).reverse ++ [(b, b)] = [(b, b)] ++ ws.reverse.flatMap blk
  | [] => rfl
  | x :: ws => by
    have ih := rev_blocks ws
    have hx : (blk x).reverse = (b, b) :: List.replicate (alen x) (c, b) := by
      simp [blk, List.reverse_replicate]
    rw [List.flatMap_cons, List.reverse_append, hx, List.reverse_cons, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    calc (ws.flatMap blk).reverse ++ (b, b) :: List.replicate (alen x) (c, b) ++ [(b, b)]
        = ((ws.flatMap blk).reverse ++ [(b, b)]) ++ blk x := by simp [blk]
      _ = [(b, b)] ++ (ws.reverse.flatMap blk ++ blk x) := by rw [ih, List.append_assoc]

/-- **読み出し**: 停止配置のテープから、停止語 e_h w₀ がそのまま戻る。 -/
theorem readout_fin {B : BTS} {s : Nat} {w0 : List BSym} (hw : WF1 B (.e B.h :: w0)) :
    readout B (finList B s w0) = .e B.h :: w0 := by
  obtain ⟨hok, h1, _⟩ := hw
  have h0 : ∀ x ∈ w0, ¬ (BSym.isE x = true) := by
    have : w0.countP BSym.isE = 0 := by
      have := h1; simp only [List.countP_cons, BSym.isE] at this; simpa using this
    exact List.countP_eq_zero.mp this
  have hA : ∀ x ∈ w0, ∃ i, x = .a i ∧ 1 ≤ i := by
    intro x hx
    have hx' := hok x (by simp [hx])
    cases x with
    | a i' => exact ⟨i', rfl, hx'.1⟩
    | e j' => exact absurd rfl (h0 _ hx)
  have hp : pairsOf (finList B s w0) = [(b, b), (b, c)] ++
      (secs (allG B s)).map (fun y => (b, y)) ++ (rc (8 * (B.h * B.q) + 3 + 1)).map (fun y => (b, y)) ++
      [(b, b)] ++ w0.flatMap blk ++ [(c, b)] := by
    simp only [finList, List.cons_append]
    simp only [pairsOf]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, pairsOf_mrk, pairsOf_mrk]
    simp only [List.cons_append, pairsOf, List.nil_append]
    rw [pairsOf_enc B [c, b] w0 (fun x hx => by obtain ⟨i, h, _⟩ := hA x hx; exact ⟨i, h⟩)]
    simp [pairsOf]
  rw [readout, hp]
  have hdl : ([(b, b), (b, c)] ++ (secs (allG B s)).map (fun y => (b, y)) ++
      (rc (8 * (B.h * B.q) + 3 + 1)).map (fun y => (b, y)) ++ [(b, b)] ++ w0.flatMap blk ++
      [(c, b)]).dropLast = [(b, b), (b, c)] ++ (secs (allG B s)).map (fun y => (b, y)) ++
      (rc (8 * (B.h * B.q) + 3 + 1)).map (fun y => (b, y)) ++ [(b, b)] ++ w0.flatMap blk :=
    List.dropLast_concat
  rw [hdl]
  have hrev : ([(b, b), (b, c)] ++ (secs (allG B s)).map (fun y => (b, y)) ++
      (rc (8 * (B.h * B.q) + 3 + 1)).map (fun y => (b, y)) ++ [(b, b)] ++ w0.flatMap blk).reverse =
      [(b, b)] ++ w0.reverse.flatMap blk ++ ((b, c) :: ((rc (8 * (B.h * B.q) + 3)).map (fun y => (b, y))).reverse ++
        ((secs (allG B s)).map (fun y => (b, y))).reverse ++ [(b, c), (b, b)]) := by
    rw [List.reverse_append, ← rev_blocks]
    simp [List.replicate_succ', List.map_append, List.reverse_append]
  rw [hrev]
  simp only [List.singleton_append, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.nil_append]
  rw [go_blocks]
  have hgo : ∀ l, go 0 ((b, c) :: l) = [] := fun l => rfl
  rw [hgo, List.append_nil]
  simp only [List.map_reverse, List.reverse_reverse, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id w0]
  apply List.map_congr_left
  intro x hx
  obtain ⟨i, rfl, hi⟩ := hA x hx
  simp only [Function.comp, alen, id]
  congr 1; omega

/-! ## 6. 主定理 -/

/-- 式 (3) の初期配置（S* は空）: … c ⟨B⟩ G ⟨w⟩ c …、状態 u1、ヘッドは G = bc の c の上。 -/
def init (B : BTS) (w : List BSym) : Cfg St Empty Sy := K u1 (encB B ++ [b]) (c :: enc B w)

theorem init_eq (B : BTS) (w : List BSym) : init B w = rep B w 0 := by simp [init, rep]

def Out (B : BTS) (wf : List BSym) (e : Cfg St Empty Sy) : Prop :=
  ∃ L, e = K u10 [] L ∧ readout B L = wf

theorem u152_simulates {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    (∀ n wf, BHaltsIn B n w wf → ∃ N e, n ≤ N ∧ HaltsIn U152 N (init B w) e ∧ Out B wf e) ∧
    (∀ N e, HaltsIn U152 N (init B w) e → ∃ n wf, BHaltsIn B n w wf ∧ Out B wf e) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U152 N (init B w) e)) := by
  refine simulates_rel (WF1 B) (fun w c => ∃ s, c = rep B w s) (Out B) U152_det
    (fun w w' h hw => WF1_step hB h hw) (fun w hw hh => progress1 hw hh) ?_ ?_ hw ⟨0, init_eq B w⟩
  · rintro w w' c hw hs ⟨s, rfl⟩
    obtain ⟨s', h⟩ := step_sim hB hs hw s
    exact ⟨_, h, s', rfl⟩
  · rintro w c hw ⟨w0, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, halt_sim hB w0 s, halted_u10 [] _, finList B s w0, rfl, readout_fin hw⟩

end UTM.NW152
