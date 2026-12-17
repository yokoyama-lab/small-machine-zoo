/-
  Neary–Woods の U_{5,5} が任意の bi-tag 系を模倣することの一般証明（主定理）。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126。
  * bi-tag 系: Def. 2.2・2.3（p. 110）。定義は `NW93.lean` のもの。
  * U_{5,5} の符号化: Def. 3.1 の式 (3)・(4)（p. 112）、Table 1–3 の U_{5,5} の行（pp. 112–113）:
      ⟨a_i⟩ = b^{4i−1}、⟨e_j⟩ = b^{4jq}、⟨e_h⟩ = b^{4hq+3} δ、S = d²、G = ε、N = δ、D = ε、V = δ、H = cdδ、
      ⟨P(a_i)⟩ = δδ d^{16i−6}、
      ⟨P(e_j, a_i)⟩ = δδ d^{16mq} δ d^{16k−6}（= a_k e_m）、δδ d^{16hq+14} δ d^{16k−6}（= a_k e_h）、
                     δ d^{16mq} δ d^{16k−2} δ d^{16v−6}（= a_v a_k e_m）、δ d^{16hq+14} δ d^{16k−2} δ d^{16v−6}（= a_v a_k e_h）。
  * U_{5,5} の表: Table 8（p. 118）。機械語レベルの補題は `NW55Core.lean`。

  主定理 `u55_universal`: 有効な bi-tag 系 B と整形語 w（原典の配置 A*(AE ∪ EA)A* そのもの）について、
  式 (3)(4) の初期配置から U_{5,5} を動かすと、停止の順方向・逆方向（停止配置のテープから停止語を
  `readout` で読み出せる）・非停止の同値が成り立つ。

  仮定（原典との差）: `Valid` は q ≥ 1、h ≥ 2（U_{9,3} と同じ。h = 1 では ⟨B⟩ の δ が 4q + 4 個で、
  ⟨e_1⟩ の索引 4q + 3 が H に届かず停止しない。シミュレータで確認。docs/19）。
  語の条件は原典どおり（A の記号 1 個以上）。U_{9,3} で要った「A の記号 2 個以上」は U_{5,5} では要らない。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW55Core
import UTM.BTSim
import UTM.NW93Paper

namespace UTM.NW55

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 規則の符号化と印字（サイクル 2） -/

/-- ⟨e_m⟩ の d の個数（Table 2・3）: m = h なら 16hq + 14、そうでなければ 16mq。 -/
def em (q h m : Nat) : Nat := if m = h then 16 * (h * q) + 14 else 16 * (m * q)

/-- 規則の符号の群の並び（`flat` で ⟨P⟩ になる）。 -/
def gp (q h : Nat) : Pc → List Nat
  | .rot i => [0, 16 * i - 6]
  | .ae k m => [0, em q h m, 16 * k - 6]
  | .aae v k m => [em q h m, 16 * k - 2, 16 * v - 6]

/-- 規則の符号 ⟨P⟩。 -/
def encP (q h : Nat) (p : Pc) : List Sy := flat (gp q h p)

/-- ⟨e_m⟩（Table 1）。 -/
def phiE (q h m : Nat) : List Sy := if m = h then rb (4 * (h * q) + 3) ++ [δ] else rb (4 * (m * q))

/-- 規則が印字する語。 -/
def outP (q h : Nat) : Pc → List Sy
  | .rot i => rb (4 * i - 1) ++ [δ]
  | .ae k m => rb (4 * k - 1) ++ [δ] ++ phiE q h m
  | .aae v k m => rb (4 * v - 1) ++ [δ] ++ rb (4 * k - 1) ++ [δ] ++ phiE q h m

theorem BX_phiE (q h m : Nat) : BX (phiE q h m) := by
  unfold phiE; split
  · exact BX_append (BX_rb _) (BX_cons (.inr rfl) BX_nil)
  · exact BX_rb _

/-- ⟨e_m⟩ の部分 δδ d^{em} を印字する。 -/
theorem eprint (q h m : Nat) (L1 : List Sy) {W : List Sy} (hW : BX W) :
    ∃ pre Wp, EvenTok Wp ∧ pre ++ Wp.map db = [δ, δ] ++ rd (em q h m) ∧
      Reach (K' u3 (L1 ++ [δ, δ] ++ rd (em q h m)) W) (K u3 (L1 ++ pre) (Wp ++ W ++ phiE q h m)) := by
  by_cases hm : m = h
  · have hem : em q h m = 4 * (4 * (h * q) + 3) + 2 := by simp [em, hm]; omega
    have hph : phiE q h m = rb (4 * (h * q) + 3) ++ [δ] := by simp [phiE, hm]
    refine ⟨[δ], [δ, b, b] ++ rb (4 * (4 * (h * q) + 3)), ?_, ?_, ?_⟩
    · exact EvenTok.δ (EvenTok.bb (EvenTok.rb4 _))
    · rw [hem, rd42]; simp [db, List.map_replicate]
    · rw [hem, hph]
      have h1 := pa (L := L1 ++ [δ]) (by simp) (4 * (h * q) + 3) hW
      have h2 := pend L1 ([δ, b, b] ++ rb (4 * (4 * (h * q) + 3)) ++ W ++ rb (4 * (h * q) + 3) ++ [δ])
      refine (Reach.of_eq (by simp)).trans (h1.trans ((Reach.of_eq (by simp)).trans
        (h2.trans (Reach.of_eq (by simp)))))
  · have hem : em q h m = 4 * (4 * (m * q)) := by simp [em, hm]; omega
    have hph : phiE q h m = rb (4 * (m * q)) := by simp [phiE, hm]
    refine ⟨[δ, δ], rb (4 * (4 * (m * q))), EvenTok.rb4 _, ?_, ?_⟩
    · rw [hem]; simp [db, List.map_replicate]
    · rw [hem, hph]
      have h1 := pbs (L := L1 ++ [δ, δ]) (by simp) (4 * (m * q)) hW
      have h2 := pend (L1 ++ [δ]) (rb (4 * (4 * (m * q))) ++ W ++ rb (4 * (m * q)))
      exact h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq (by simp))))

theorem rb4m1 {i : Nat} (hi : 1 ≤ i) : rb (4 * i - 1) = b :: rb (4 * i - 2) := by
  rw [show 4 * i - 1 = 4 * i - 2 + 1 by omega]; rfl

/-- **サイクル 2**: 索引された規則の符号を右から読み、出力（先頭の b はサイクル 1 の終わりに
    印字済み）を右端へ書き、u3 でサイクル 3 に入る。 -/
theorem cyc2 (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) {W : List Sy} (hW : BX W) :
    ∃ pre Wp out, EvenTok Wp ∧ pre ++ Wp.map db = [δ] ++ encP q h p ∧ b :: out = outP q h p ∧
      Reach (K' u3 (P1 ++ [δ] ++ encP q h p) W) (K u3 (P1 ++ pre) (Wp ++ W ++ out)) := by
  match p, hp with
  | .rot i, hi =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp [Pc.ok] at hi; omega⟩
    have e16 : 16 * (i' + 1) - 6 = 4 * (4 * i' + 2) + 2 := by omega
    refine ⟨[δ, δ], [δ, b, b] ++ rb (4 * (4 * i' + 2)), rb (4 * i' + 2) ++ [δ],
      EvenTok.δ (EvenTok.bb (EvenTok.rb4 (4 * i' + 2))), ?_, ?_, ?_⟩
    · simp [encP, gp, flat, grp, e16, db, List.map_replicate, List.replicate_succ]
    · simp only [outP]; rw [show 4 * (i' + 1) - 1 = 4 * i' + 2 + 1 by omega]; rfl
    · have e : P1 ++ [δ] ++ encP q h (.rot (i' + 1)) = (P1 ++ [δ, δ]) ++ [δ] ++ rd (4 * (4 * i' + 2) + 2) := by
        simp [encP, gp, flat, grp, e16]
      rw [e]
      have h1 := pa (L := P1 ++ [δ, δ]) (by simp) (4 * i' + 2) hW
      have h2 := pend (P1 ++ [δ]) ([δ, b, b] ++ rb (4 * (4 * i' + 2)) ++ W ++ rb (4 * i' + 2) ++ [δ])
      exact h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq (by simp))))
  | .ae k m, hk =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hk; omega⟩
    have e16 : 16 * (k' + 1) - 6 = 4 * (4 * k' + 2) + 2 := by omega
    have hW1 : BX ([δ, b, b] ++ rb (4 * (4 * k' + 2)) ++ W ++ rb (4 * k' + 2) ++ [δ]) :=
      BX_append (BX_append (BX_append (BX_append (BX_cons (.inr rfl) (BX_rb 2)) (BX_rb _)) hW)
        (BX_rb _)) (BX_cons (.inr rfl) BX_nil)
    obtain ⟨pe, We, hWe, hpe, he⟩ := eprint q h m (P1 ++ [δ]) hW1
    refine ⟨[δ] ++ pe, We ++ ([δ, b, b] ++ rb (4 * (4 * k' + 2))), rb (4 * k' + 2) ++ [δ] ++ phiE q h m,
      hWe.append (EvenTok.δ (EvenTok.bb (EvenTok.rb4 (4 * k' + 2)))), ?_, ?_, ?_⟩
    · simp only [List.map_append, List.append_assoc]
      rw [← List.append_assoc pe, hpe]
      simp [encP, gp, flat, grp, e16, db, List.map_replicate, List.replicate_succ]
    · simp only [outP]; rw [show 4 * (k' + 1) - 1 = 4 * k' + 2 + 1 by omega]; rfl
    · have e : P1 ++ [δ] ++ encP q h (.ae (k' + 1) m) =
          (P1 ++ [δ] ++ [δ, δ] ++ rd (em q h m)) ++ [δ] ++ rd (4 * (4 * k' + 2) + 2) := by
        simp [encP, gp, flat, grp, e16]
      rw [e]
      have h1 := pa (L := P1 ++ [δ] ++ [δ, δ] ++ rd (em q h m)) (by simp) (4 * k' + 2) hW
      refine h1.trans (he.trans (Reach.of_eq (by simp)))
  | .aae v k m, hvk =>
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by simp [Pc.ok] at hvk; omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hvk; omega⟩
    have ev : 16 * (v' + 1) - 6 = 4 * (4 * v' + 2) + 2 := by omega
    have ek : 16 * (k' + 1) - 2 = 4 * (4 * k' + 3) + 2 := by omega
    have hW1 : BX ([δ, b, b] ++ rb (4 * (4 * v' + 2)) ++ W ++ rb (4 * v' + 2) ++ [δ]) :=
      BX_append (BX_append (BX_append (BX_append (BX_cons (.inr rfl) (BX_rb 2)) (BX_rb _)) hW)
        (BX_rb _)) (BX_cons (.inr rfl) BX_nil)
    have hW2 : BX ([δ, b, b] ++ rb (4 * (4 * k' + 3)) ++
        ([δ, b, b] ++ rb (4 * (4 * v' + 2)) ++ W ++ rb (4 * v' + 2) ++ [δ]) ++ rb (4 * k' + 3) ++ [δ]) :=
      BX_append (BX_append (BX_append (BX_append (BX_cons (.inr rfl) (BX_rb 2)) (BX_rb _)) hW1)
        (BX_rb _)) (BX_cons (.inr rfl) BX_nil)
    obtain ⟨pe, We, hWe, hpe, he⟩ := eprint q h m P1 hW2
    refine ⟨pe, We ++ (([δ, b, b] ++ rb (4 * (4 * k' + 3))) ++ ([δ, b, b] ++ rb (4 * (4 * v' + 2)))),
      rb (4 * v' + 2) ++ [δ] ++ rb (4 * k' + 3) ++ [δ] ++ phiE q h m,
      hWe.append ((EvenTok.δ (EvenTok.bb (EvenTok.rb4 (4 * k' + 3)))).append
        (EvenTok.δ (EvenTok.bb (EvenTok.rb4 (4 * v' + 2))))), ?_, ?_, ?_⟩
    · simp only [List.map_append, List.append_assoc]
      rw [← List.append_assoc pe, hpe]
      simp [encP, gp, flat, grp, ev, ek, db, List.map_replicate, List.replicate_succ]
    · simp only [outP]
      rw [show 4 * (v' + 1) - 1 = 4 * v' + 2 + 1 by omega, show 4 * (k' + 1) - 1 = 4 * k' + 3 by omega]
      rfl
    · have e : P1 ++ [δ] ++ encP q h (.aae (v' + 1) (k' + 1) m) =
          (P1 ++ [δ, δ] ++ rd (em q h m) ++ [δ] ++ rd (4 * (4 * k' + 3) + 2)) ++ [δ] ++
            rd (4 * (4 * v' + 2) + 2) := by
        simp [encP, gp, flat, grp, ev, ek]
      rw [e]
      have h1 := pa (L := P1 ++ [δ, δ] ++ rd (em q h m) ++ [δ] ++ rd (4 * (4 * k' + 3) + 2)) (by simp)
        (4 * v' + 2) hW
      have h2 := pa (L := P1 ++ [δ, δ] ++ rd (em q h m)) (by simp) (4 * k' + 3) hW1
      refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.of_eq (by simp)).trans
        (he.trans (Reach.of_eq (by simp))))))

/-! ## 2. 1 サイクル全体と停止 -/

theorem EvenTok_flat_bd : ∀ (G : List Nat), (∀ r ∈ G, r % 2 = 0) → EvenTok ((flat G).map bd)
  | [], _ => .nil
  | r :: G, h => by
    rw [flat_cons, List.map_append]
    refine EvenTok.append ?_ (EvenTok_flat_bd G (fun r' hr => h r' (List.mem_cons_of_mem _ hr)))
    have hr := h r (List.mem_cons_self ..)
    simp only [grp, List.map_cons, List.map_replicate, bd]
    rw [show r = 2 * (r / 2) by omega]
    exact .δ (EvenTok.rb2 _)

/-- **1 サイクル（停止しない場合）**。左の領域 P1 · δ · ⟨P⟩ · flat G の右端 |G| = 2t+1 群を
    語の左端の記号 b^{2t+1} δ で索引し、規則 p の出力を右端に書き、左の領域を復元して、
    読み終えた記号を d^{2t+2} に変える。 -/
theorem cycle (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) (G : List Nat)
    (hGe : ∀ r ∈ G, r % 2 = 0) (t : Nat) (hG : G.length = 2 * t + 1) {rest : List Sy}
    (hrest : BX rest) :
    Reach1 (K u1 (P1 ++ [δ] ++ encP q h p ++ flat G) (rb (2 * t + 1) ++ δ :: rest))
      (K u1 (P1 ++ [δ] ++ encP q h p ++ flat G ++ rd (2 * t + 2)) (rest ++ outP q h p)) := by
  have hX : P1 ++ [δ] ++ encP q h p ≠ [] := by simp
  have h1 := C1 rest G (P1 ++ [δ] ++ encP q h p) [] 0 0 XD_nil
  have h2 := end1 hX (XD_flat G) (2 * t + 1) hrest
  have hW : BX ((flat G).map bd ++ rb (2 * t + 1) ++ δ :: rest ++ [b]) :=
    BX_append (BX_append (BX_append (BX_bd_XD (XD_flat G)) (BX_rb _)) (BX_cons (.inr rfl) hrest))
      (BX_rb 1)
  obtain ⟨pre, Wp, out, hWp, hpre, hout, h3⟩ := cyc2 q h p hp P1 hW
  have hE : EvenTok (Wp ++ (flat G).map bd ++ rb (2 * t)) :=
    (hWp.append (EvenTok_flat_bd G hGe)).append (EvenTok.rb2 t)
  have h4 := restore hE (P1 ++ pre) (b :: δ :: (rest ++ [b] ++ out))
  have h5 := fin3 (P1 ++ pre ++ (Wp ++ (flat G).map bd ++ rb (2 * t)).map db) (rest ++ [b] ++ out)
  rw [hG] at h1
  simp only [List.append_nil, Nat.zero_add] at h1
  refine rtrans1 (Reach.of_eq ?_) (rtrans1 h1 (h2.trans (h3.trans ((Reach.of_eq ?_).trans
    (h4.trans (h5.trans (Reach.of_eq ?_)))))))
  · simp [Acfg]
  · congr 1; rw [rb_succ]; simp
  · congr 1
    · simp only [List.map_append, db_bd_XD (XD_flat G), List.map_replicate, List.append_assoc]
      rw [← List.append_assoc pre, hpre]
      rw [show 2 * t + 2 = 2 * t + 1 + 1 by omega, rd_succ, rd_succ]
      simp [db]
    · rw [← hout]; simp

/-- **停止**: 索引が左の領域の群をすべて使い切ると、u3 が H = c d δ の d を b にして u5 で c を読む。 -/
theorem haltcyc (G : List Nat) {rest : List Sy} (hrest : BX rest) :
    Reach1 (K u1 ([c, d] ++ flat G) (rb G.length ++ δ :: rest))
      (K u5 [] (c :: b :: ((flat G).map bd ++ rb G.length ++ δ :: rest ++ [b]))) := by
  have h1 := C1 rest G [c, d] [] 0 0 XD_nil
  have h2 := halt1 (XD_flat G) G.length hrest
  refine rtrans1 (Reach.of_eq ?_) (rtrans1 (h1.trans (Reach.of_eq ?_)) h2)
  · simp [Acfg]
  · simp

/-! ## 3. bi-tag 系の符号化（Def. 3.1、Table 1 の U_{5,5} の行） -/

/-- 記号の符号（Table 1）: ⟨a_i⟩N = b^{4i−1} δ、⟨e_j⟩ = b^{4jq}（j ≠ h）、⟨e_h⟩ = b^{4hq+3} δ。 -/
def phi (B : BTS) : BSym → List Sy
  | .a i => rb (4 * i - 1) ++ [δ]
  | .e j => if j = B.h then rb (4 * (B.h * B.q) + 3) ++ [δ] else rb (4 * (j * B.q))

def enc (B : BTS) (w : List BSym) : List Sy := w.flatMap (phi B)

theorem enc_cons (B : BTS) (x : BSym) (w : List BSym) : enc B (x :: w) = phi B x ++ enc B w := by
  simp [enc]
theorem enc_append (B : BTS) (w v : List BSym) : enc B (w ++ v) = enc B w ++ enc B v := by
  simp [enc]

theorem BX_enc (B : BTS) : ∀ w, BX (enc B w)
  | [] => BX_nil
  | x :: w => by
    rw [enc_cons]; refine BX_append ?_ (BX_enc B w)
    cases x with
    | a i => exact BX_append (BX_rb _) (BX_cons (.inr rfl) BX_nil)
    | e j =>
      by_cases hj : j = B.h
      · simp only [phi]; rw [if_pos hj]; exact BX_append (BX_rb _) (BX_cons (.inr rfl) BX_nil)
      · simp only [phi]; rw [if_neg hj]; exact BX_rb _

theorem outP_toPc (B : BTS) (p : Prod) : outP B.q B.h p.toPc = enc B p.out := by
  cases p <;> simp [outP, Prod.toPc, enc, phi, Prod.out, phiE]

theorem outP_rot (B : BTS) (i : Nat) : outP B.q B.h (.rot i) = enc B [.a i] := by
  simp [outP, enc, phi]

/-! ### 左の領域 ⟨B⟩ S*（群の並びとして） -/

/-- V² ⟨P(a_i)⟩ の群（4 個）。 -/
def gA (i : Nat) : List Nat := [0, 0, 0, 16 * i - 6]

/-- V ⟨P(e, a)⟩ の群（4 個）。 -/
def gV (B : BTS) (p : Prod) : List Nat := 0 :: gp B.q B.h p.toPc

/-- V³ S^s の群（3 個）。S = d²。 -/
def gTail (s : Nat) : List Nat := [0, 0, 2 * s]

def gsA : Nat → List Nat
  | 0 => []
  | i + 1 => gA (i + 1) ++ gsA i

def gsE (B : BTS) : Nat → List Nat
  | 0 => []
  | t + 1 => gV B (prodAt B t) ++ gsE B t

/-- H の δ、左端の ⟨P(e_{h−1}, a_q)⟩（V が無い）、残りの V⟨P(e, a)⟩、V²⟨P(a_i)⟩、V³ S^s。 -/
def allG (B : BTS) (s : Nat) : List Nat :=
  [0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ gsA B.q ++ gTail s

/-- ⟨B⟩（式 (4)）。先頭の c d は H = c d δ の最初の 2 記号（δ は `allG` の先頭の群）。 -/
def encB (B : BTS) : List Sy := [c, d] ++ flat (allG B 0)

/-- サイクルの始めの配置（式 (3)）: 状態 u1、テープ … c ⟨B⟩ S^s ⟨w⟩ c …、ヘッドは ⟨w⟩ の先頭。 -/
def rep (B : BTS) (w : List BSym) (s : Nat) : Cfg St Empty Sy :=
  K u1 (encB B ++ rd (2 * s)) (enc B w)

theorem flat_gTail (s : Nat) : flat (gTail s) = flat (gTail 0) ++ rd (2 * s) := by
  simp [gTail, flat, grp]

theorem region_eq (B : BTS) (s : Nat) : encB B ++ rd (2 * s) = [c, d] ++ flat (allG B s) := by
  simp only [encB, allG, flat_append, flat_gTail s, List.append_assoc]

theorem gp_len (q h : Nat) (p : Pc) : (gp q h p).length = match p with | .rot _ => 2 | _ => 3 := by
  cases p <;> rfl

theorem gsA_length : ∀ i, (gsA i).length = 4 * i
  | 0 => rfl
  | i + 1 => by simp [gsA, gA, gsA_length i]; omega

theorem gsE_length (B : BTS) : ∀ t, (gsE B t).length = 4 * t
  | 0 => rfl
  | t + 1 => by
    simp only [gsE, List.length_append, gsE_length B t, gV, List.length_cons]
    generalize prodAt B t = x
    cases x <;> simp [gp, Prod.toPc] <;> omega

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

theorem flat_gA (i : Nat) : flat (gA i) = [δ, δ] ++ encP 0 0 (.rot i) := by
  simp [gA, encP, gp, flat, grp]

theorem encP_rot (q h q' h' i : Nat) : encP q h (.rot i) = encP q' h' (.rot i) := rfl

/-- 回転 P(a_i) の索引: 左の領域の右端 4i − 1 群。 -/
theorem region_split_A (B : BTS) {i : Nat} (hi : okA B i) (s : Nat) :
    ∃ P1, encB B ++ rd (2 * s) = P1 ++ [δ] ++ encP B.q B.h (.rot i) ++ flat (gsA (i - 1) ++ gTail s) := by
  obtain ⟨X, hX⟩ := gsA_split hi.1 B.q hi.2
  refine ⟨[c, d] ++ flat ([0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ X) ++ [δ], ?_⟩
  rw [region_eq, allG, hX]
  simp only [flat_append, flat_gA i, List.append_assoc, encP_rot B.q B.h 0 0]
  simp

/-- P(e_j, a_i) の索引: 左の領域の右端 4jq + 4i − 1 群。 -/
theorem region_split_E {B : BTS} (hB : B.Valid) {J i : Nat} (hj : J + 1 < B.h) (hi : okA B i)
    (s : Nat) : ∃ P1, encB B ++ rd (2 * s) =
      P1 ++ [δ] ++ encP B.q B.h (B.P (J + 1) i).toPc ++
        flat (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s) := by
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
    refine ⟨[c, d] ++ flat ([0] ++ gp B.q B.h (firstP B).toPc ++ X), ?_⟩
    have hpa : prodAt B (J * B.q + (i - 1)) = B.P (J + 1) i := by simp [prodAt, hpair]
    rw [allG, hX, hpa]
    simp only [flat_append, gV, flat_cons, List.append_assoc]
    simp [encP, grp]
  · have hf : firstP B = B.P (J + 1) i := by simp [firstP, ← heq, hpair]
    refine ⟨[c, d], ?_⟩
    rw [allG, ← heq, hf]
    simp [flat_append, encP, flat, grp]

theorem gp_even (q h : Nat) (p : Pc) : ∀ r ∈ gp q h p, r % 2 = 0 := by
  have hem : ∀ m, em q h m % 2 = 0 := by intro m; unfold em; split <;> omega
  cases p <;> simp [gp] <;> first | omega | exact ⟨hem _, by omega, by omega⟩ | exact ⟨hem _, by omega⟩

theorem gsA_even : ∀ Q, ∀ r ∈ gsA Q, r % 2 = 0
  | 0 => by simp [gsA]
  | Q + 1 => by
    intro r hr; simp only [gsA, List.mem_append] at hr
    rcases hr with hr | hr
    · simp [gA] at hr; omega
    · exact gsA_even Q r hr

theorem gsE_even (B : BTS) : ∀ T, ∀ r ∈ gsE B T, r % 2 = 0
  | 0 => by simp [gsE]
  | T + 1 => by
    intro r hr; simp only [gsE, List.mem_append, gV, List.mem_cons] at hr
    rcases hr with (rfl | hr) | hr
    · rfl
    · exact gp_even _ _ _ r hr
    · exact gsE_even B T r hr

theorem allG_even (B : BTS) (s : Nat) : ∀ r ∈ allG B s, r % 2 = 0 := by
  intro r hr
  simp only [allG, List.mem_append] at hr
  rcases hr with (((h0 | hp) | he) | ha) | ht
  · simp at h0; omega
  · exact gp_even _ _ _ r hp
  · exact gsE_even B _ r he
  · exact gsA_even _ r ha
  · simp [gTail] at ht; rcases ht with rfl | rfl | rfl <;> omega

theorem allG_length {B : BTS} (hB : B.Valid) (s : Nat) :
    (allG B s).length = 4 * (B.h * B.q) + 3 := by
  obtain ⟨hq, hh, _⟩ := hB
  have hg : (gp B.q B.h (firstP B).toPc).length = 3 := by
    generalize firstP B = x; cases x <;> rfl
  simp only [allG, List.length_append, hg, gsE_length, gsA_length, gTail, List.length_cons,
    List.length_nil, List.length_singleton, NE]
  have e : B.h * B.q = (B.h - 1) * B.q + B.q := by
    rw [show B.h = B.h - 1 + 1 from by omega, Nat.add_mul, Nat.one_mul]; simp
  have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (by omega) hq
  omega

/-! ## 4. 1 ステップの模倣と停止 -/

theorem enc_ea {B : BTS} {j : Nat} (hj : j ≠ B.h) (i : Nat) (w0 : List BSym) :
    enc B (.e j :: .a i :: w0) = rb (4 * (j * B.q) + (4 * i - 1)) ++ δ :: enc B w0 := by
  simp only [enc_cons, phi, if_neg hj, rb_add, List.append_assoc]; simp

/-- **1 ステップの模倣**: bi-tag 系の 1 ステップ w ⊢ w′ を、U_{5,5} は表現 `rep w s` から
    表現 `rep w′ s′` へ 1 ステップ以上で模倣する（索引・印字・復元の 1 サイクル）。 -/
theorem step_sim {B : BTS} (hB : B.Valid) {w w' : List BSym} (hs : BStep B w w') (hw : WF1 B w)
    (s : Nat) : ∃ s', Reach1 (rep B w s) (rep B w' s') := by
  obtain ⟨hok, _, _⟩ := hw
  cases hs with
  | rot i w0 =>
    have hi : okA B i := hok (.a i) (by simp)
    obtain ⟨P1, hP1⟩ := region_split_A B hi s
    have hc := cycle B.q B.h (.rot i) hi.1 P1 (gsA (i - 1) ++ gTail s)
      (fun r hr => by
        rcases List.mem_append.mp hr with h | h
        · exact gsA_even _ r h
        · simp [gTail] at h; rcases h with rfl | rfl | rfl <;> omega)
      (2 * i - 1) (by simp [gsA_length, gTail]; have := hi.1; omega) (BX_enc B w0)
    refine ⟨s + 2 * i, ?_⟩
    simp only [rep]
    rw [hP1, enc_cons]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
    · simp only [phi]; rw [show 4 * i - 1 = 2 * (2 * i - 1) + 1 by have := hi.1; omega]; simp
    · rw [show 2 * (s + 2 * i) = 2 * s + (2 * (2 * i - 1) + 2) by have := hi.1; omega,
        rd_add (2 * s), ← List.append_assoc, hP1, enc_append, ← outP_rot]
  | prod j i w0 hj =>
    have hjok : okE B j := hok (.e j) (by simp)
    have hi : okA B i := hok (.a i) (by simp)
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by have := hjok.1; omega⟩
    have hJ : J + 1 < B.h := by have := hjok.2; omega
    obtain ⟨P1, hP1⟩ := region_split_E hB hJ hi s
    have hPok := toPc_ok (hB.2.2 (J + 1) i (by omega) hJ hi)
    have ht : 4 * ((J + 1) * B.q) + (4 * i - 1) =
        2 * (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]; have := hi.1; omega
    have hc := cycle B.q B.h (B.P (J + 1) i).toPc hPok P1
      (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s)
      (fun r hr => by
        simp only [List.mem_append] at hr
        rcases hr with (h | h) | h
        · exact gsE_even B _ r h
        · exact gsA_even _ r h
        · simp [gTail] at h; rcases h with rfl | rfl | rfl <;> omega)
      (2 * (J * B.q + (i - 1)) + 2 * B.q + 1)
      (by simp [gsE_length, gsA_length, gTail]; have := hi.1; omega) (BX_enc B w0)
    refine ⟨s + (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1, ?_⟩
    simp only [rep]
    rw [hP1, enc_ea hj, ht]
    refine rtrans1 (Reach.of_eq rfl) (hc.trans (Reach.of_eq ?_))
    rw [show 2 * (s + (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 1) =
        2 * s + (2 * (2 * (J * B.q + (i - 1)) + 2 * B.q + 1) + 2) by omega,
      rd_add (2 * s), ← List.append_assoc, hP1, enc_append, ← outP_toPc]

/-- 停止配置のテープ（原典 p. 118 の「u5, c b δ ⟨P(e_{h−1}, a_q)⟩′ δ … b^{4hq+3} δ (⟨A⟩δ)* b c c …」）。 -/
def finList (B : BTS) (s : Nat) (w0 : List BSym) : List Sy :=
  c :: b :: ((flat (allG B s)).map bd ++ rb (4 * (B.h * B.q) + 3) ++ δ :: enc B w0 ++ [b])

/-- **停止の模倣**: 停止語（左端が e_h）の表現から、U_{5,5} は 1 ステップ以上で (u5, c) に達して止まる。 -/
theorem halt_sim {B : BTS} (hB : B.Valid) (w0 : List BSym) (s : Nat) :
    Reach1 (rep B (.e B.h :: w0) s) (K u5 [] (finList B s w0)) := by
  have hc := haltcyc (allG B s) (BX_enc B w0)
  rw [allG_length hB] at hc
  simp only [rep, finList]
  rw [region_eq, enc_cons]
  refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq (by simp)))
  simp [phi]

/-! ## 5. 停止配置からの読み出し

  停止配置のテープは c b ⟨B⟩′ S′ b^{4hq+3} δ ⟨w₀⟩ b（⟨B⟩′・S′ は d を b にしたもの）。
  b の連を δ で区切った長さの列を右から見ると、⟨w₀⟩ の記号 b^{4i−1}（< 4q）が並び、
  その左に 4hq + 3 以上の連（S′ と ⟨e_h⟩）が来る。そこで止めれば停止語 e_h w₀ が戻る。 -/

/-- b の連の長さ（δ で区切る。c・d・g では数え直す）。 -/
def runs : Nat → List Sy → List Nat
  | n, [] => [n]
  | n, b :: L => runs (n + 1) L
  | n, δ :: L => n :: runs 0 L
  | _, _ :: L => runs 0 L

/-- 停止配置のテープから停止語を読み出す（右端の印字の b を除き、右から 4q 未満の連を a に戻す）。 -/
def readout (B : BTS) (L : List Sy) : List BSym :=
  .e B.h :: (((runs 0 L).dropLast.reverse.takeWhile (fun n => decide (n < 4 * B.q))).reverse.map
    (fun n => .a ((n + 1) / 4)))

theorem runs_rb (L : List Sy) : ∀ k n, runs n (rb k ++ L) = runs (n + k) L
  | 0, n => by simp
  | k + 1, n => by
    rw [show rb (k + 1) ++ L = b :: (rb k ++ L) from rfl, runs, runs_rb L k (n + 1)]
    congr 1; omega

theorem runs_pre (N : Nat) (T : List Sy) : ∀ (A : List Sy) (n : Nat),
    ∃ pre z, runs n (A ++ rb N ++ δ :: T) = pre ++ (z + N) :: runs 0 T
  | [], n => ⟨[], n, by simp [runs_rb, runs]⟩
  | y :: A, n => by
    cases y with
    | b => obtain ⟨pre, z, h⟩ := runs_pre N T A (n + 1); exact ⟨pre, z, by simpa [runs] using h⟩
    | δ =>
      obtain ⟨pre, z, h⟩ := runs_pre N T A 0
      exact ⟨n :: pre, z, by simp only [List.cons_append, runs]; rw [h]⟩
    | c => obtain ⟨pre, z, h⟩ := runs_pre N T A 0; exact ⟨pre, z, by simpa [runs] using h⟩
    | g => obtain ⟨pre, z, h⟩ := runs_pre N T A 0; exact ⟨pre, z, by simpa [runs] using h⟩
    | d => obtain ⟨pre, z, h⟩ := runs_pre N T A 0; exact ⟨pre, z, by simpa [runs] using h⟩

def alen : BSym → Nat
  | .a i => 4 * i - 1
  | .e _ => 0

theorem runs_enc (B : BTS) : ∀ w0 : List BSym, (∀ x ∈ w0, ∃ i, x = .a i ∧ 1 ≤ i) →
    runs 0 (enc B w0 ++ [b]) = w0.map alen ++ [1]
  | [], _ => rfl
  | x :: w0, h => by
    obtain ⟨i, rfl, hi⟩ := h x (by simp)
    rw [enc_cons, phi, List.append_assoc, List.append_assoc, runs_rb, List.singleton_append, runs,
      runs_enc B w0 (fun y hy => h y (by simp [hy]))]
    simp [alen]

theorem takeWhile_app {p : Nat → Bool} : ∀ (Z : List Nat) (z : Nat) (R : List Nat),
    (∀ y ∈ Z, p y = true) → p z = false → (Z ++ z :: R).takeWhile p = Z
  | [], z, R, _, hz => by simp [List.takeWhile, hz]
  | y :: Z, z, R, hZ, hz => by
    simp only [List.cons_append, List.takeWhile, hZ y (by simp)]
    rw [takeWhile_app Z z R (fun x hx => hZ x (by simp [hx])) hz]

/-- **読み出し**: 停止配置のテープから、停止語 e_h w₀ がそのまま戻る。 -/
theorem readout_fin {B : BTS} (hB : B.Valid) {s : Nat} {w0 : List BSym}
    (hw : WF1 B (.e B.h :: w0)) : readout B (finList B s w0) = .e B.h :: w0 := by
  obtain ⟨hok, h1, _⟩ := hw
  have h0 : ∀ x ∈ w0, ¬ (BSym.isE x = true) := by
    have : w0.countP BSym.isE = 0 := by
      have := h1; simp only [List.countP_cons, BSym.isE] at this; simpa using this
    exact List.countP_eq_zero.mp this
  have hA : ∀ x ∈ w0, ∃ i, x = .a i ∧ 1 ≤ i ∧ i ≤ B.q := by
    intro x hx
    have hx' := hok x (by simp [hx])
    cases x with
    | a i' => exact ⟨i', rfl, hx'.1, hx'.2⟩
    | e j' => exact absurd rfl (h0 _ hx)
  obtain ⟨pre, z, hpz⟩ := runs_pre (4 * (B.h * B.q) + 3) (enc B w0 ++ [b])
    (c :: b :: (flat (allG B s)).map bd) 0
  have hr := runs_enc B w0 (fun x hx => by obtain ⟨i, h, h', _⟩ := hA x hx; exact ⟨i, h, h'⟩)
  have hfin : finList B s w0 = c :: b :: (flat (allG B s)).map bd ++ rb (4 * (B.h * B.q) + 3) ++
      δ :: (enc B w0 ++ [b]) := by simp [finList]
  rw [readout, hfin, hpz, hr]
  have hdl : (pre ++ (z + (4 * (B.h * B.q) + 3)) :: (w0.map alen ++ [1])).dropLast =
      pre ++ (z + (4 * (B.h * B.q) + 3)) :: w0.map alen := by
    rw [show pre ++ (z + (4 * (B.h * B.q) + 3)) :: (w0.map alen ++ [1]) =
      (pre ++ (z + (4 * (B.h * B.q) + 3)) :: w0.map alen) ++ [1] by simp, List.dropLast_concat]
  rw [hdl, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    takeWhile_app]
  · simp only [List.reverse_reverse, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id w0]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, rfl, hi, _⟩ := hA x hx
    simp only [Function.comp, alen, id]
    congr 1; omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    obtain ⟨i, rfl, hi, hiq⟩ := hA x hx
    simp [alen]; omega
  · have : 1 ≤ B.h := by have := hB.2.1; omega
    have : B.q ≤ B.h * B.q := Nat.le_mul_of_pos_left _ (by omega)
    simp; omega

/-! ## 6. 主定理 -/

/-- 式 (3) の初期配置（S* は空）: … c ⟨B⟩ ⟨w⟩ c …、状態 u1、ヘッドは ⟨w⟩ の先頭。 -/
def init (B : BTS) (w : List BSym) : Cfg St Empty Sy := K u1 (encB B) (enc B w)

theorem init_eq (B : BTS) (w : List BSym) : init B w = rep B w 0 := by simp [init, rep]

/-- 出力の関係: 停止配置が `K u5 [] L` で、テープ L から `readout` で停止語が読み出せる。 -/
def Out (B : BTS) (wf : List BSym) (e : Cfg St Empty Sy) : Prop :=
  ∃ L, e = K u5 [] L ∧ readout B L = wf

theorem u55_simulates {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    (∀ n wf, BHaltsIn B n w wf → ∃ N e, n ≤ N ∧ HaltsIn U55 N (init B w) e ∧ Out B wf e) ∧
    (∀ N e, HaltsIn U55 N (init B w) e → ∃ n wf, BHaltsIn B n w wf ∧ Out B wf e) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U55 N (init B w) e)) := by
  refine simulates_rel (WF1 B) (fun w c => ∃ s, c = rep B w s) (Out B) U55_det
    (fun w w' h hw => WF1_step hB h hw) (fun w hw hh => progress1 hw hh) ?_ ?_ hw ⟨0, init_eq B w⟩
  · rintro w w' c hw hs ⟨s, rfl⟩
    obtain ⟨s', h⟩ := step_sim hB hs hw s
    exact ⟨_, h, s', rfl⟩
  · rintro w c hw ⟨w0, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, halt_sim hB w0 s, halted_u5 [] _, finList B s w0, rfl, readout_fin hB hw⟩

end UTM.NW55
