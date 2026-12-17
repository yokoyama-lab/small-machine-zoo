/-
  Neary–Woods の U_{6,4} が任意の bi-tag 系を模倣することの一般証明（主定理）。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126。
  * bi-tag 系: Def. 2.2・2.3（p. 110）。定義は `NW93.lean` のもの。
  * U_{6,4} の符号化: Def. 3.1 の式 (3)・(4)（p. 112）、式 (5)（p. 120）、Table 1–3 の U_{6,4} の行:
      ⟨a_i⟩ = b^{8i−5}、⟨e_j⟩ = b^{8jq}、⟨e_h⟩ = b^{8q(h+1)+5} δ、S = g²、G = ε、N = δ、D = b、V = δ、
      H = c g b V²⟨P(a_q)⟩ … V²⟨P(a_1)⟩ V³（式 (5)）、
      ⟨P(a_i)⟩ = δ⁵ g^{12i−10} δ、
      ⟨P(e_j, a_i)⟩ = δ⁴ g^{12mq} δδ g^{12k−10} δ（= a_k e_m）、δ⁴ g^{12q(h+1)+8} δδ g^{12k−10} δ（= a_k e_h）、
                     δ² g^{12mq} δδ g^{12hq+12k−4} δδ g^{12v−10} δ（= a_v a_k e_m）、
                     δ² g^{12q(h+1)+8} δδ g^{12hq+12k−4} δδ g^{12v−10} δ（= a_v a_k e_h）。
  * U_{6,4} の表: Table 12（p. 119）。機械語レベルの補題は `NW64Core.lean`。

  原典 p. 120 の「Special case」: 規則 a_v a_k e_m の模倣では a_k が通常の ⟨a_k⟩ = b^{8k−5} でなく
  b^{8hq+8k−3} と印字され、それが語の左端に来ると H の中の ⟨P(a_k)⟩ が索引されて通常の ⟨a_k⟩ が
  印字される。そこで表現には、印字の途中の形の記号 `a'`（射影すると a）を持つ細分した語を使う。
  a' は E の記号の直後には来ない（`GoodX`）。

  主定理 `u64_universal`（`NW64Paper.lean`）の仮定: `Valid`（q ≥ 1、h ≥ 2）と原典どおりの整形語（`WF1`）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.NW64Core
import UTM.BTSim
import UTM.NW93Paper

namespace UTM.NW64

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape
open UTM.NW93 (BSym BTS BStep BStepN BHalt BHaltsIn okA okE symOk BSym.isE Prod Prod.out Prod.ok
  Pc Pc.ok Prod.toPc pair prodAt NE firstP pair_eq toPc_ok eProds eProds_eq range_rev_flatMap)
open UTM.BTSim (WF1 WF1_step progress1 simulates_rel)
open Sy St

/-! ## 1. 規則の符号化と印字（サイクル 2） -/

/-- ⟨e_m⟩ の g の個数（Table 2・3）: m = h なら 12q(h+1) + 8、そうでなければ 12mq。 -/
def Gm (q h m : Nat) : Nat := if m = h then 12 * (q * (h + 1)) + 8 else 12 * (m * q)

/-- 規則の符号の群の並び（`flat` で ⟨P⟩ になる）。 -/
def gp (q h : Nat) : Pc → List Nat
  | .rot i => [0, 0, 0, 0, 12 * i - 10, 0]
  | .ae k m => [0, 0, 0, Gm q h m, 0, 12 * k - 10, 0]
  | .aae v k m => [0, Gm q h m, 0, 12 * (h * q) + 12 * k - 4, 0, 12 * v - 10, 0]

/-- 規則の符号 ⟨P⟩。 -/
def encP (q h : Nat) (p : Pc) : List Sy := flat (gp q h p)

/-- ⟨e_m⟩（Table 1）。 -/
def phiE (q h m : Nat) : List Sy :=
  if m = h then rb (8 * (q * (h + 1)) + 5) ++ [δ] else rb (8 * (m * q))

/-- 規則の模倣で右端（語の末尾の D = b の後）に印字される語（サイクル 1 の終わりの bb を含む）。 -/
def outP (q h : Nat) : Pc → List Sy
  | .rot i => rb (8 * i - 6) ++ [δ, b]
  | .ae k m => rb (8 * k - 6) ++ [δ] ++ phiE q h m ++ [b]
  | .aae v k m => rb (8 * v - 6) ++ [δ] ++ rb (8 * (h * q) + 8 * k - 3) ++ [δ] ++ phiE q h m ++ [b]

/-- δδ g^{3j+2} を読み、右端へ b^{2j} δ b を印字する（記号 a の符号の印字）。 -/
theorem pa (L : List Sy) (j : Nat) {V : List Sy} (hV : BX V) (hne : V ≠ []) :
    Reach (K u3 (L ++ [δ, δ] ++ rg (3 * j + 2)) V)
      (K u3 L ([δ, δ, b, b] ++ rb (3 * j) ++ V ++ rb (2 * j) ++ [δ, b])) := by
  have e : L ++ [δ, δ] ++ rg (3 * j + 2) = (L ++ [δ, δ, g, g]) ++ rg (3 * j) := by
    rw [rg32]; simp
  rw [e]
  have h1 := pbbs (L ++ [δ, δ, g, g]) j hV hne
  have hV1 : BX (rb (3 * j) ++ V ++ rb (2 * j)) := BX_append (BX_append (BX_rb _) hV) (BX_rb _)
  have h2 := pdb (L := L ++ [δ]) (by simp) hV1 (by simp [hne])
  refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq ?_)))
  rw [K'_snoc']; simp

/-- ⟨e_m⟩ の部分 δδδ g^{G} を印字する（左に δ がある）。 -/
theorem eprint (q h m : Nat) (L' : List Sy) {V : List Sy} (hV : BX V) (hne : V ≠ []) :
    ∃ pre Wp out, EvenTok Wp ∧ pre ++ Wp.map bg = [δ, δ, δ] ++ rg (Gm q h m) ∧
      b :: out = phiE q h m ++ [b] ∧
      Reach (K u3 (L' ++ [δ, δ, δ] ++ rg (Gm q h m)) V) (K u5 (L' ++ pre) (Wp ++ V ++ out)) := by
  by_cases hm : m = h
  · have hG : Gm q h m = 3 * (4 * (q * (h + 1)) + 2) + 2 := by simp [Gm, hm]; omega
    have hph : phiE q h m = rb (8 * (q * (h + 1)) + 5) ++ [δ] := by simp [phiE, hm]
    refine ⟨[δ], [δ, δ, b, b] ++ rb (3 * (4 * (q * (h + 1)) + 2)),
      rb (2 * (4 * (q * (h + 1)) + 2)) ++ [δ, b], ?_, ?_, ?_, ?_⟩
    · rw [show 3 * (4 * (q * (h + 1)) + 2) = 2 * (6 * (q * (h + 1)) + 3) by omega]
      exact EvenTok.δ (EvenTok.δ (EvenTok.bb (EvenTok.rb2 _)))
    · rw [hG, rg32]; simp [bg, List.map_replicate]
    · rw [hph, show 8 * (q * (h + 1)) + 5 = 2 * (4 * (q * (h + 1)) + 2) + 1 by omega, rb_cons]
      simp
    · rw [hG]
      have e : L' ++ [δ, δ, δ] ++ rg (3 * (4 * (q * (h + 1)) + 2) + 2) =
          (L' ++ [δ]) ++ [δ, δ] ++ rg (3 * (4 * (q * (h + 1)) + 2) + 2) := by simp
      rw [e]
      have h1 := pa (L' ++ [δ]) (4 * (q * (h + 1)) + 2) hV hne
      have h2 := pend L' (V := [δ, δ, b, b] ++ rb (3 * (4 * (q * (h + 1)) + 2)) ++ V ++
        rb (2 * (4 * (q * (h + 1)) + 2)) ++ [δ, b])
        (BX_append (BX_append (BX_append (BX_append (BX_cons (.inr rfl) (BX_cons (.inr rfl)
          (BX_rb 2))) (BX_rb _)) hV) (BX_rb _)) (BX_cons (.inr rfl) (BX_rb 1))) (by simp)
      exact h1.trans (h2.trans (Reach.of_eq (by simp)))
  · have hG : Gm q h m = 3 * (4 * (m * q)) := by simp [Gm, hm]; omega
    have hph : phiE q h m = rb (8 * (m * q)) := by simp [phiE, hm]
    refine ⟨[δ, δ, δ], rb (3 * (4 * (m * q))), rb (2 * (4 * (m * q))), ?_, ?_, ?_, ?_⟩
    · rw [show 3 * (4 * (m * q)) = 2 * (6 * (m * q)) by omega]; exact EvenTok.rb2 _
    · rw [hG]; simp [bg, List.map_replicate]
    · rw [hph, show 2 * (4 * (m * q)) = 8 * (m * q) by omega, ← rb_succ]; rfl
    · rw [hG]
      have h1 := pbbs (L' ++ [δ, δ, δ]) (4 * (m * q)) hV hne
      have h2 := pend (L' ++ [δ, δ]) (V := rb (3 * (4 * (m * q))) ++ V ++ rb (2 * (4 * (m * q))))
        (BX_append (BX_append (BX_rb _) hV) (BX_rb _)) (by simp [hne])
      exact h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq (by simp))))

theorem BX_pa {V : List Sy} (hV : BX V) (n j : Nat) :
    BX ([δ, δ, b, b] ++ rb n ++ V ++ rb j ++ [δ, b]) :=
  BX_append (BX_append (BX_append (BX_append (BX_cons (.inr rfl) (BX_cons (.inr rfl) (BX_rb 2)))
    (BX_rb _)) hV) (BX_rb _)) (BX_cons (.inr rfl) (BX_rb 1))

theorem EvenTok_pa (j : Nat) : EvenTok ([δ, δ, b, b] ++ rb (3 * (4 * j))) := by
  rw [show 3 * (4 * j) = 2 * (6 * j) by omega]
  exact EvenTok.δ (EvenTok.δ (EvenTok.bb (EvenTok.rb2 _)))

/-- **サイクル 2**: 索引された規則の符号を右から読み、出力（先頭の bb はサイクル 1 の終わりに
    印字済み）を右端へ書き、u5 でサイクル 3 に入る。 -/
theorem cyc2 (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) {W : List Sy} (hW : BX W) :
    ∃ pre Wp out, EvenTok Wp ∧ pre ++ Wp.map bg = [δ] ++ encP q h p ∧ [b, b] ++ out = outP q h p ∧
      Reach (K' u3 (P1 ++ [δ] ++ encP q h p) W) (K u5 (P1 ++ pre) (Wp ++ W ++ out)) := by
  have hV0 : BX (δ :: W) := BX_cons (.inr rfl) hW
  match p, hp with
  | .rot i, hi =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp [Pc.ok] at hi; omega⟩
    have e12 : 12 * (i' + 1) - 10 = 3 * (4 * i') + 2 := by omega
    refine ⟨[δ, δ, δ, δ], [δ, δ, b, b] ++ rb (3 * (4 * i')) ++ [δ], rb (2 * (4 * i')) ++ [δ, b],
      (EvenTok_pa i').append (.δ .nil), ?_, ?_, ?_⟩
    · simp [encP, gp, flat, grp, e12, bg, List.map_replicate, rg32]
    · simp only [outP]; rw [show 8 * (i' + 1) - 6 = 2 * (4 * i') + 1 + 1 by omega]; rfl
    · have e : P1 ++ [δ] ++ encP q h (.rot (i' + 1)) =
          ((P1 ++ [δ, δ, δ, δ]) ++ [δ, δ] ++ rg (3 * (4 * i') + 2)) ++ [δ] := by
        simp [encP, gp, flat, grp, e12]
      rw [e, K'_snoc']
      have h1 := pa (P1 ++ [δ, δ, δ, δ]) (4 * i') hV0 (by simp)
      have h2 := pend (P1 ++ [δ, δ, δ]) (BX_pa hV0 (3 * (4 * i')) (2 * (4 * i'))) (by simp)
      exact h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq (by simp))))
  | .ae k m, hk =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hk; omega⟩
    have e12 : 12 * (k' + 1) - 10 = 3 * (4 * k') + 2 := by omega
    have hV1 := BX_pa hV0 (3 * (4 * k')) (2 * (4 * k'))
    obtain ⟨pe, We, oe, hWe, hpe, hoe, he⟩ := eprint q h m (P1 ++ [δ, δ]) hV1 (by simp)
    refine ⟨[δ, δ] ++ pe, We ++ ([δ, δ, b, b] ++ rb (3 * (4 * k')) ++ [δ]),
      rb (2 * (4 * k')) ++ [δ, b] ++ oe, hWe.append ((EvenTok_pa k').append (.δ .nil)), ?_, ?_, ?_⟩
    · simp only [List.map_append, List.append_assoc]
      rw [← List.append_assoc pe, hpe]
      simp [encP, gp, flat, grp, e12, bg, List.map_replicate, rg32]
    · simp only [outP]
      rw [show 8 * (k' + 1) - 6 = 2 * (4 * k') + 1 + 1 by omega]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
      rw [hoe]; rfl
    · have e : P1 ++ [δ] ++ encP q h (.ae (k' + 1) m) =
          ((P1 ++ [δ, δ] ++ [δ, δ, δ] ++ rg (Gm q h m)) ++ [δ, δ] ++ rg (3 * (4 * k') + 2)) ++ [δ] := by
        simp [encP, gp, flat, grp, e12]
      rw [e, K'_snoc']
      have h1 := pa (P1 ++ [δ, δ] ++ [δ, δ, δ] ++ rg (Gm q h m)) (4 * k') hV0 (by simp)
      exact h1.trans ((Reach.of_eq (by simp)).trans (he.trans (Reach.of_eq (by simp))))
  | .aae v k m, hvk =>
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by simp [Pc.ok] at hvk; omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hvk; omega⟩
    have ev : 12 * (v' + 1) - 10 = 3 * (4 * v') + 2 := by omega
    have ek : 12 * (h * q) + 12 * (k' + 1) - 4 = 3 * (4 * (h * q) + 4 * k' + 2) + 2 := by omega
    have hV1 := BX_pa hV0 (3 * (4 * v')) (2 * (4 * v'))
    have hV2 := BX_pa hV1 (3 * (4 * (h * q) + 4 * k' + 2)) (2 * (4 * (h * q) + 4 * k' + 2))
    obtain ⟨pe, We, oe, hWe, hpe, hoe, he⟩ := eprint q h m P1 hV2 (by simp)
    have hEk : EvenTok ([δ, δ, b, b] ++ rb (3 * (4 * (h * q) + 4 * k' + 2))) := by
      rw [show 3 * (4 * (h * q) + 4 * k' + 2) = 2 * (6 * (h * q) + 6 * k' + 3) by omega]
      exact EvenTok.δ (EvenTok.δ (EvenTok.bb (EvenTok.rb2 _)))
    refine ⟨pe, We ++ (([δ, δ, b, b] ++ rb (3 * (4 * (h * q) + 4 * k' + 2))) ++
        ([δ, δ, b, b] ++ rb (3 * (4 * v')) ++ [δ])),
      rb (2 * (4 * v')) ++ [δ, b] ++ rb (2 * (4 * (h * q) + 4 * k' + 2)) ++ [δ, b] ++ oe,
      hWe.append (hEk.append ((EvenTok_pa v').append (.δ .nil))), ?_, ?_, ?_⟩
    · simp only [List.map_append, List.append_assoc]
      rw [← List.append_assoc pe, hpe]
      simp [encP, gp, flat, grp, ev, ek, bg, List.map_replicate, rg32]
    · simp only [outP]
      rw [show 8 * (v' + 1) - 6 = 2 * (4 * v') + 1 + 1 by omega,
        show 8 * (h * q) + 8 * (k' + 1) - 3 = 2 * (4 * (h * q) + 4 * k' + 2) + 1 by omega]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
      rw [hoe]; rfl
    · have e : P1 ++ [δ] ++ encP q h (.aae (v' + 1) (k' + 1) m) =
          ((P1 ++ [δ, δ, δ] ++ rg (Gm q h m) ++ [δ, δ] ++ rg (3 * (4 * (h * q) + 4 * k' + 2) + 2)) ++
            [δ, δ] ++ rg (3 * (4 * v') + 2)) ++ [δ] := by
        simp [encP, gp, flat, grp, ev, ek]
      rw [e, K'_snoc']
      have h1 := pa (P1 ++ [δ, δ, δ] ++ rg (Gm q h m) ++ [δ, δ] ++
        rg (3 * (4 * (h * q) + 4 * k' + 2) + 2)) (4 * v') hV0 (by simp)
      have h2 := pa (P1 ++ [δ, δ, δ] ++ rg (Gm q h m)) (4 * (h * q) + 4 * k' + 2) hV1 (by simp)
      refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.of_eq (by simp)).trans
        (he.trans (Reach.of_eq (by simp))))))

/-! ## 2. 1 サイクル全体と停止 -/

theorem EvenTok_flat_gb : ∀ (G : List Nat), (∀ r ∈ G, r % 2 = 0) → EvenTok ((flat G).map gb)
  | [], _ => .nil
  | r :: G, h => by
    rw [flat_cons, List.map_append]
    refine EvenTok.append ?_ (EvenTok_flat_gb G (fun r' hr => h r' (List.mem_cons_of_mem _ hr)))
    have hr := h r (List.mem_cons_self ..)
    simp only [grp, List.map_cons, List.map_replicate, gb]
    rw [show r = 2 * (r / 2) by omega]
    exact .δ (EvenTok.rb2 _)

/-- **1 サイクル（停止しない場合）**。 -/
theorem cycle (q h : Nat) (p : Pc) (hp : p.ok) (P1 : List Sy) (G : List Nat)
    (hGe : ∀ r ∈ G, r % 2 = 0) (t : Nat) (hG : G.length = 2 * t + 1) {rest : List Sy}
    (hrest : BX rest) :
    Reach1 (K u1 (P1 ++ [δ] ++ encP q h p ++ flat G) (rb (2 * t + 1) ++ δ :: rest))
      (K u1 (P1 ++ [δ] ++ encP q h p ++ flat G ++ rg (2 * t + 2)) (rest ++ outP q h p)) := by
  have hX : P1 ++ [δ] ++ encP q h p ≠ [] := by simp
  have h1 := C1 rest G (P1 ++ [δ] ++ encP q h p) [] 0 0 XG_nil
  have h2 := end1 hX (XG_flat G) (2 * t + 1) hrest
  have hW : BX ((flat G).map gb ++ rb (2 * t + 1) ++ δ :: rest ++ [b, b]) :=
    BX_append (BX_append (BX_append (BX_gb_XG (XG_flat G)) (BX_rb _)) (BX_cons (.inr rfl) hrest))
      (BX_rb 2)
  obtain ⟨pre, Wp, out, hWp, hpre, hout, h3⟩ := cyc2 q h p hp P1 hW
  have hE : EvenTok (Wp ++ (flat G).map gb ++ rb (2 * t)) :=
    (hWp.append (EvenTok_flat_gb G hGe)).append (EvenTok.rb2 t)
  have h4 := restore hE (P1 ++ pre) (b :: δ :: (rest ++ [b, b] ++ out))
  have h5 := fin3 (P1 ++ pre ++ (Wp ++ (flat G).map gb ++ rb (2 * t)).map bg) (rest ++ [b, b] ++ out)
  rw [hG] at h1
  simp only [List.append_nil, Nat.zero_add] at h1
  refine rtrans1 (Reach.of_eq ?_) (rtrans1 h1 (h2.trans (h3.trans ((Reach.of_eq ?_).trans
    (h4.trans (h5.trans (Reach.of_eq ?_)))))))
  · simp [Acfg]
  · congr 1; rw [rb_succ]; simp
  · congr 1
    · simp only [List.map_append, bg_gb_XG (XG_flat G), List.map_replicate, List.append_assoc]
      rw [← List.append_assoc pre, hpre]
      rw [show 2 * t + 2 = 2 * t + 1 + 1 by omega, rg_succ, rg_succ]
      simp [bg]
    · rw [← hout]; simp

/-- **停止**: 索引が左の領域の群をすべて使い切ると、H = c g b … の b・g を読み、u6 で c を読む。 -/
theorem haltcyc (G : List Nat) {rest : List Sy} (hrest : BX rest) :
    Reach1 (K u1 ([c, g, b] ++ flat G) (rb G.length ++ δ :: rest))
      (K u6 [] (c :: b :: b :: ((flat G).map gb ++ rb G.length ++ δ :: rest ++ [b, b]))) := by
  have h1 := C1 rest G [c, g, b] [] 0 0 XG_nil
  have h2 := halt1 (XG_flat G) G.length hrest
  refine rtrans1 (Reach.of_eq ?_) (rtrans1 (h1.trans (Reach.of_eq ?_)) h2)
  · simp [Acfg]
  · simp

/-! ## 3. 細分した語と符号化（Def. 3.1、Table 1 の U_{6,4} の行） -/

/-- 表現に使う語の記号: 通常の a_i、印字の途中の形の a'_i（b^{8hq+8i−3}、射影すると a_i）、e_j。 -/
inductive XSym where
  | a (i : Nat)
  | a' (i : Nat)
  | e (j : Nat)
  deriving DecidableEq, Repr

def proj : XSym → BSym
  | .a i => .a i
  | .a' i => .a i
  | .e j => .e j

/-- a' は E の記号の直後に来ない。 -/
def GoodX : List XSym → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => (∀ j k, ¬ (x = .e j ∧ y = .a' k)) ∧ GoodX (y :: l)

theorem GoodX_tail : ∀ {x : XSym} {l : List XSym}, GoodX (x :: l) → GoodX l
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

/-- 先頭が a' でない語を後ろにつないでも保たれる。 -/
theorem GoodX_append : ∀ {l m : List XSym}, GoodX l → GoodX m → (∀ k, m.head? ≠ some (.a' k)) →
    GoodX (l ++ m)
  | [], _, _, hm, _ => hm
  | [x], [], _, _, _ => trivial
  | [x], y :: m, _, hm, hh => ⟨fun j k ⟨_, hy⟩ => hh k (by simp [hy]), hm⟩
  | x :: y :: l, m, hl, hm, hh => ⟨hl.1, GoodX_append (l := y :: l) hl.2 hm hh⟩

/-- 記号の符号（Table 1）: ⟨a_i⟩N = b^{8i−5} δ、⟨e_j⟩ = b^{8jq}（j ≠ h）、⟨e_h⟩ = b^{8q(h+1)+5} δ、
    印字途中の a'_i は b^{8hq+8i−3} δ。 -/
def phiX (B : BTS) : XSym → List Sy
  | .a i => rb (8 * i - 5) ++ [δ]
  | .a' i => rb (8 * (B.h * B.q) + 8 * i - 3) ++ [δ]
  | .e j => phiE B.q B.h j

/-- 語の符号: 記号の符号の連結の後に D = b。 -/
def encX (B : BTS) (w : List XSym) : List Sy := w.flatMap (phiX B) ++ [b]

/-- 原典の符号化（細分していない語）。 -/
def enc (B : BTS) (w : List BSym) : List Sy :=
  encX B (w.map fun x => match x with | .a i => .a i | .e j => .e j)

theorem BX_phiE (q h m : Nat) : BX (phiE q h m) := by
  unfold phiE; split
  · exact BX_append (BX_rb _) BX_δ
  · exact BX_rb _

theorem BX_flatMap (B : BTS) : ∀ w : List XSym, BX (w.flatMap (phiX B))
  | [] => BX_nil
  | x :: w => by
    rw [List.flatMap_cons]; refine BX_append ?_ (BX_flatMap B w)
    cases x with
    | a i => exact BX_append (BX_rb _) BX_δ
    | a' i => exact BX_append (BX_rb _) BX_δ
    | e j => exact BX_phiE _ _ _

theorem BX_encX (B : BTS) (w : List XSym) : BX (encX B w) :=
  BX_append (BX_flatMap B w) (BX_rb 1)

def outX : Prod → List XSym
  | .ae k m => [.a k, .e m]
  | .aae v k m => [.a v, .a' k, .e m]

theorem proj_outX (p : Prod) : (outX p).map proj = p.out := by cases p <;> rfl

theorem GoodX_outX (p : Prod) : GoodX (outX p) := by
  cases p with
  | ae k m => exact ⟨by simp, trivial⟩
  | aae v k m => exact ⟨by simp, by simp, trivial⟩

theorem encX_out {B : BTS} (w : List XSym) (p : Prod) (hp : p.toPc.ok) :
    encX B (w ++ outX p) = encX B w ++ outP B.q B.h p.toPc := by
  cases p with
  | ae k m =>
    simp only [Prod.toPc, Pc.ok] at hp
    simp only [encX, outX, outP, Prod.toPc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      phiX, List.append_assoc, List.append_nil]
    rw [show 8 * k - 5 = 1 + (8 * k - 6) by omega, rb_add]; simp
  | aae v k m =>
    simp only [Prod.toPc, Pc.ok] at hp
    simp only [encX, outX, outP, Prod.toPc, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      phiX, List.append_assoc, List.append_nil]
    rw [show 8 * v - 5 = 1 + (8 * v - 6) by omega, rb_add]; simp

theorem encX_rot {B : BTS} (w : List XSym) {i : Nat} (hi : 1 ≤ i) :
    encX B (w ++ [.a i]) = encX B w ++ outP B.q B.h (.rot i) := by
  simp only [encX, outP, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, phiX,
    List.append_assoc, List.append_nil]
  rw [show 8 * i - 5 = 1 + (8 * i - 6) by omega, rb_add]; simp

/-! ### 左の領域 ⟨B⟩ S*（群の並びとして） -/

/-- V² ⟨P(a_i)⟩ の群（8 個）。 -/
def gA (i : Nat) : List Nat := [0, 0, 0, 0, 0, 0, 12 * i - 10, 0]

/-- V ⟨P(e, a)⟩ の群（8 個）。 -/
def gV (B : BTS) (p : Prod) : List Nat := 0 :: gp B.q B.h p.toPc

/-- V³ S^s の群（3 個）。S = g²。 -/
def gTail (s : Nat) : List Nat := [0, 0, 2 * s]

def gsA : Nat → List Nat
  | 0 => []
  | i + 1 => gA (i + 1) ++ gsA i

def gsE (B : BTS) : Nat → List Nat
  | 0 => []
  | t + 1 => gV B (prodAt B t) ++ gsE B t

/-- H（式 (5)）の V²⟨P(a_q)⟩ … V²⟨P(a_1)⟩ V³、左端の ⟨P(e_{h−1}, a_q)⟩、残りの V⟨P(e, a)⟩、
    V²⟨P(a_i)⟩、V³ S^s。 -/
def allG (B : BTS) (s : Nat) : List Nat :=
  gsA B.q ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ gsA B.q ++ gTail s

/-- ⟨B⟩（式 (4)(5)）。先頭の c g b は H の最初の 3 記号。 -/
def encB (B : BTS) : List Sy := [c, g, b] ++ flat (allG B 0)

/-- サイクルの始めの配置（式 (3)）。 -/
def rep (B : BTS) (w : List XSym) (s : Nat) : Cfg St Empty Sy :=
  K u1 (encB B ++ rg (2 * s)) (encX B w)

theorem flat_gTail (s : Nat) : flat (gTail s) = flat (gTail 0) ++ rg (2 * s) := by
  simp [gTail, flat, grp]

theorem region_eq (B : BTS) (s : Nat) : encB B ++ rg (2 * s) = [c, g, b] ++ flat (allG B s) := by
  simp only [encB, allG, flat_append, flat_gTail s, List.append_assoc]

theorem gsA_length : ∀ i, (gsA i).length = 8 * i
  | 0 => rfl
  | i + 1 => by simp [gsA, gA, gsA_length i]; omega

theorem gsE_length (B : BTS) : ∀ t, (gsE B t).length = 8 * t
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

/-- 回転 P(a_i) の索引（通常の ⟨a_i⟩）: 左の領域の右端 8i − 5 群。 -/
theorem region_split_A (B : BTS) {i : Nat} (hi : okA B i) (s : Nat) :
    ∃ P1, encB B ++ rg (2 * s) = P1 ++ [δ] ++ encP B.q B.h (.rot i) ++ flat (gsA (i - 1) ++ gTail s) := by
  obtain ⟨X, hX⟩ := gsA_split hi.1 B.q hi.2
  refine ⟨[c, g, b] ++ flat (gsA B.q ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ X) ++
    [δ], ?_⟩
  rw [region_eq, allG, hX]
  simp only [flat_append, flat_gA i, List.append_assoc, encP_rot B.q B.h 0 0]
  simp

/-- 印字途中の a'_k の索引: H の中の ⟨P(a_k)⟩（左の領域の右端 8hq + 8k − 3 群）。 -/
theorem region_split_A' (B : BTS) {k : Nat} (hk : okA B k) (s : Nat) :
    ∃ P1, encB B ++ rg (2 * s) = P1 ++ [δ] ++ encP B.q B.h (.rot k) ++
      flat (gsA (k - 1) ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ gsA B.q ++
        gTail s) := by
  obtain ⟨X, hX⟩ := gsA_split hk.1 B.q hk.2
  refine ⟨[c, g, b] ++ flat X ++ [δ], ?_⟩
  rw [region_eq, allG]
  rw (occs := .pos [1]) [hX]
  simp only [flat_append, flat_gA k, List.append_assoc, encP_rot B.q B.h 0 0]
  simp

/-- P(e_j, a_i) の索引: 左の領域の右端 8jq + 8i − 5 群。 -/
theorem region_split_E {B : BTS} (hB : B.Valid) {J i : Nat} (hj : J + 1 < B.h) (hi : okA B i)
    (s : Nat) : ∃ P1, encB B ++ rg (2 * s) =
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
    refine ⟨[c, g, b] ++ flat (gsA B.q ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ X), ?_⟩
    have hpa : prodAt B (J * B.q + (i - 1)) = B.P (J + 1) i := by simp [prodAt, hpair]
    rw [allG, hX, hpa]
    simp only [flat_append, gV, flat_cons, List.append_assoc]
    simp [encP, grp]
  · have hf : firstP B = B.P (J + 1) i := by simp [firstP, ← heq, hpair]
    refine ⟨[c, g, b] ++ flat (gsA B.q ++ [0, 0]), ?_⟩
    rw [allG, ← heq, hf]
    simp [flat_append, encP, flat, grp]

theorem gp_even (q h : Nat) (p : Pc) : ∀ r ∈ gp q h p, r % 2 = 0 := by
  have hG : ∀ m, Gm q h m % 2 = 0 := by intro m; unfold Gm; split <;> omega
  cases p with
  | rot i => simp [gp]; omega
  | ae k m => have := hG m; simp [gp]; omega
  | aae v k m => have := hG m; simp [gp]; omega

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

theorem tail_even (B : BTS) (s : Nat) (X : List Nat) (hX : ∀ r ∈ X, r % 2 = 0) :
    ∀ r ∈ X ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++ gsA B.q ++ gTail s,
      r % 2 = 0 := by
  intro r hr
  simp only [List.mem_append] at hr
  rcases hr with ((((h0 | h0) | hp) | he) | ha) | ht
  · exact hX r h0
  · simp at h0; omega
  · exact gp_even _ _ _ r hp
  · exact gsE_even B _ r he
  · exact gsA_even _ r ha
  · simp [gTail] at ht; rcases ht with rfl | rfl | rfl <;> omega

theorem gp_first_length (B : BTS) : (gp B.q B.h (firstP B).toPc).length = 7 := by
  generalize firstP B = x; cases x <;> rfl

theorem allG_length {B : BTS} (hB : B.Valid) (s : Nat) :
    (allG B s).length = 8 * (B.q * (B.h + 1)) + 5 := by
  obtain ⟨hq, hh, _⟩ := hB
  simp only [allG, List.length_append, gp_first_length, gsE_length, gsA_length, gTail,
    List.length_cons, List.length_nil, NE]
  have e : B.q * (B.h + 1) = (B.h - 1) * B.q + 2 * B.q := by
    rw [Nat.mul_comm, show B.h + 1 = B.h - 1 + 2 from by omega, Nat.add_mul]
  have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (by omega) hq
  omega

/-! ## 4. 1 ステップの模倣と停止 -/

theorem encX_cons (B : BTS) (x : XSym) (w : List XSym) : encX B (x :: w) = phiX B x ++ encX B w := by
  simp [encX]

theorem GoodX_snoc_a {l : List XSym} (hl : GoodX l) (i : Nat) : GoodX (l ++ [.a i]) :=
  GoodX_append hl trivial (by simp)

theorem gTail_even (s : Nat) : ∀ r ∈ gTail s, r % 2 = 0 := by
  intro r hr; simp [gTail] at hr; rcases hr with rfl | rfl | rfl <;> omega

/-- **1 ステップの模倣**（細分した語の上で）: bi-tag 系の 1 ステップ w ⊢ w₂ を、U_{6,4} は
    w を射影に持つ語 w′ の表現から、w₂ を射影に持つ語 w₂′ の表現へ 1 ステップ以上で模倣する。 -/
theorem step_sim {B : BTS} (hB : B.Valid) {w w₂ : List BSym} (hs : BStep B w w₂) (hw : WF1 B w)
    {w' : List XSym} (hpr : w'.map proj = w) (hg : GoodX w') (s : Nat) :
    ∃ w₂' s', w₂'.map proj = w₂ ∧ GoodX w₂' ∧ Reach1 (rep B w' s) (rep B w₂' s') := by
  obtain ⟨hok, _, _⟩ := hw
  cases hs with
  | rot i w0 =>
    have hi : okA B i := hok (.a i) (by simp)
    obtain ⟨x, w0', rfl⟩ : ∃ x w0', w' = x :: w0' := by
      cases w' with
      | nil => simp at hpr
      | cons x w0' => exact ⟨x, w0', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hpr
    obtain ⟨hx, hw0⟩ := hpr
    refine ⟨w0' ++ [.a i], ?_⟩
    have hproj : (w0' ++ [XSym.a i]).map proj = w0 ++ [BSym.a i] := by simp [hw0, proj]
    have hgood : GoodX (w0' ++ [XSym.a i]) := GoodX_snoc_a (GoodX_tail hg) i
    cases x with
    | e j => simp [proj] at hx
    | a i₀ =>
      simp only [proj, BSym.a.injEq] at hx; subst hx
      obtain ⟨P1, hP1⟩ := region_split_A B hi s
      have hc := cycle B.q B.h (.rot i₀) hi.1 P1 (gsA (i₀ - 1) ++ gTail s)
        (fun r hr => by
          rcases List.mem_append.mp hr with h | h
          · exact gsA_even _ r h
          · exact gTail_even s r h)
        (4 * i₀ - 3) (by simp [gsA_length, gTail]; have := hi.1; omega) (BX_encX B w0')
      refine ⟨s + (4 * i₀ - 2), hproj, hgood, ?_⟩
      simp only [rep]
      rw [hP1, encX_cons]
      refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
      · simp only [phiX]; rw [show 8 * i₀ - 5 = 2 * (4 * i₀ - 3) + 1 by have := hi.1; omega]; simp
      · rw [show 2 * (s + (4 * i₀ - 2)) = 2 * s + (2 * (4 * i₀ - 3) + 2) by have := hi.1; omega,
          rg_add (2 * s), ← List.append_assoc, hP1, encX_rot w0' hi.1]
    | a' i₀ =>
      simp only [proj, BSym.a.injEq] at hx; subst hx
      obtain ⟨P1, hP1⟩ := region_split_A' B hi s
      have hNE : 1 ≤ NE B := by
        have : 1 * 1 ≤ (B.h - 1) * B.q := Nat.mul_le_mul (show 1 ≤ B.h - 1 by have := hB.2.1; omega) hB.1
        simpa [NE] using this
      have hlen : (gsA (i₀ - 1) ++ [0, 0, 0] ++ gp B.q B.h (firstP B).toPc ++ gsE B (NE B - 1) ++
          gsA B.q ++ gTail s).length = 2 * (4 * (B.h * B.q) + 4 * i₀ - 2) + 1 := by
        simp only [List.length_append, gsA_length, gp_first_length, gsE_length, gTail,
          List.length_cons, List.length_nil, NE]
        have e : B.h * B.q = (B.h - 1) * B.q + B.q := by
          rw [show B.h = B.h - 1 + 1 from by have := hB.2.1; omega, Nat.add_mul, Nat.one_mul]; simp
        simp only [NE] at hNE
        have := hi.1; omega
      have hc := cycle B.q B.h (.rot i₀) hi.1 P1 _
        (tail_even B s (gsA (i₀ - 1)) (gsA_even _)) _ hlen (BX_encX B w0')
      refine ⟨s + (4 * (B.h * B.q) + 4 * i₀ - 1), hproj, hgood, ?_⟩
      simp only [rep]
      rw [hP1, encX_cons]
      refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
      · simp only [phiX]
        rw [show 8 * (B.h * B.q) + 8 * i₀ - 3 = 2 * (4 * (B.h * B.q) + 4 * i₀ - 2) + 1 by
          have := hi.1; omega]
        simp
      · rw [show 2 * (s + (4 * (B.h * B.q) + 4 * i₀ - 1)) =
            2 * s + (2 * (4 * (B.h * B.q) + 4 * i₀ - 2) + 2) by have := hi.1; omega,
          rg_add (2 * s), ← List.append_assoc, hP1, encX_rot w0' hi.1]
  | prod j i w0 hj =>
    have hjok : okE B j := hok (.e j) (by simp)
    have hi : okA B i := hok (.a i) (by simp)
    obtain ⟨x, y, w0', rfl⟩ : ∃ x y w0', w' = x :: y :: w0' := by
      match w', hpr with
      | [], h => simp at h
      | [_], h => simp at h
      | x :: y :: w0', _ => exact ⟨x, y, w0', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hpr
    obtain ⟨hx, hy, hw0⟩ := hpr
    have hxe : x = .e j := by cases x <;> simp_all [proj]
    subst hxe
    have hya : y = .a i := by
      cases y with
      | a i' => simp_all [proj]
      | a' i' => exact absurd ⟨rfl, rfl⟩ (hg.1 j i')
      | e j' => simp [proj] at hy
    subst hya
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by have := hjok.1; omega⟩
    have hJ : J + 1 < B.h := by have := hjok.2; omega
    obtain ⟨P1, hP1⟩ := region_split_E hB hJ hi s
    have hPv := hB.2.2 (J + 1) i (by omega) hJ hi
    have hPok := toPc_ok hPv
    have hc := cycle B.q B.h (B.P (J + 1) i).toPc hPok P1
      (gsE B (J * B.q + (i - 1)) ++ gsA B.q ++ gTail s)
      (fun r hr => by
        simp only [List.mem_append] at hr
        rcases hr with (h | h) | h
        · exact gsE_even B _ r h
        · exact gsA_even _ r h
        · exact gTail_even s r h)
      (4 * (J * B.q + (i - 1)) + 4 * B.q + 1)
      (by simp [gsE_length, gsA_length, gTail]; have := hi.1; omega) (BX_encX B w0')
    refine ⟨w0' ++ outX (B.P (J + 1) i), s + (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1,
      by simp [hw0, proj_outX], GoodX_append (GoodX_tail (GoodX_tail hg)) (GoodX_outX _)
        (by generalize B.P (J + 1) i = p; cases p <;> simp [outX]), ?_⟩
    simp only [rep]
    rw [hP1, encX_cons, encX_cons]
    refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq ?_))
    · simp only [phiX, phiE, if_neg hj, List.append_assoc, List.singleton_append]
      rw [← List.append_assoc (rb _) (rb _), ← rb_add,
        show 8 * ((J + 1) * B.q) + (8 * i - 5) = 2 * (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1 by
          rw [Nat.add_mul, Nat.one_mul]; have := hi.1; omega]
    · rw [show 2 * (s + (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 1) =
          2 * s + (2 * (4 * (J * B.q + (i - 1)) + 4 * B.q + 1) + 2) by omega,
        rg_add (2 * s), ← List.append_assoc, hP1, encX_out w0' _ hPok]

/-- 停止配置のテープ（原典 p. 120 の「u6 が H の左端の c を読んで止まる」配置）。 -/
def finList (B : BTS) (s : Nat) (w0 : List XSym) : List Sy :=
  c :: b :: b :: ((flat (allG B s)).map gb ++ rb (8 * (B.q * (B.h + 1)) + 5) ++ δ :: (encX B w0 ++ [b, b]))

/-- **停止の模倣**: 停止語（左端が e_h）の表現から、U_{6,4} は 1 ステップ以上で (u6, c) に達して止まる。 -/
theorem halt_sim {B : BTS} (hB : B.Valid) (w0 : List XSym) (s : Nat) :
    Reach1 (rep B (.e B.h :: w0) s) (K u6 [] (finList B s w0)) := by
  have hc := haltcyc (allG B s) (BX_encX B w0)
  rw [allG_length hB] at hc
  simp only [rep, finList]
  rw [region_eq, encX_cons]
  refine rtrans1 (Reach.of_eq ?_) (hc.trans (Reach.of_eq (by simp)))
  simp [phiX, phiE]

/-! ## 5. 停止配置からの読み出し

  停止配置のテープは c b b ⟨B⟩′ S′ b^{8q(h+1)+5} δ ⟨w₀⟩ b b b（′ は g を b にしたもの）。
  b の連を δ で区切った長さを右から見ると、⟨w₀⟩ の記号（通常の b^{8i−5} は 8q 未満、印字途中の
  b^{8hq+8i−3} は 8hq + 5 以上 8q(h+1) − 3 以下）が並び、その左に 8q(h+1) + 5 以上の連が来る。 -/

def runs : Nat → List Sy → List Nat
  | n, [] => [n]
  | n, b :: L => runs (n + 1) L
  | n, δ :: L => n :: runs 0 L
  | _, _ :: L => runs 0 L

/-- b の連の長さから A の記号へ（通常の形と印字途中の形の両方）。 -/
def decA (B : BTS) (n : Nat) : BSym :=
  if n < 8 * B.q then .a ((n + 5) / 8) else .a ((n + 3 - 8 * (B.h * B.q)) / 8)

/-- 停止配置のテープから停止語を読み出す。 -/
def readout (B : BTS) (L : List Sy) : List BSym :=
  .e B.h :: (((runs 0 L).dropLast.reverse.takeWhile
    (fun n => decide (n < 8 * (B.q * (B.h + 1)) + 5))).reverse.map (decA B))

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

def alen (B : BTS) : XSym → Nat
  | .a i => 8 * i - 5
  | .a' i => 8 * (B.h * B.q) + 8 * i - 3
  | .e _ => 0

theorem runs_encX (B : BTS) : ∀ w0 : List XSym, (∀ x ∈ w0, ∃ i, (x = .a i ∨ x = .a' i) ∧ 1 ≤ i) →
    runs 0 (encX B w0 ++ [b, b]) = w0.map (alen B) ++ [3]
  | [], _ => rfl
  | x :: w0, h => by
    obtain ⟨i, hx, hi⟩ := h x (by simp)
    rw [encX_cons, List.append_assoc]
    rcases hx with rfl | rfl
    · rw [phiX, List.append_assoc, runs_rb, List.singleton_append, runs,
        runs_encX B w0 (fun y hy => h y (by simp [hy]))]
      simp [alen]
    · rw [phiX, List.append_assoc, runs_rb, List.singleton_append, runs,
        runs_encX B w0 (fun y hy => h y (by simp [hy]))]
      simp [alen]

theorem takeWhile_app {p : Nat → Bool} : ∀ (Z : List Nat) (z : Nat) (R : List Nat),
    (∀ y ∈ Z, p y = true) → p z = false → (Z ++ z :: R).takeWhile p = Z
  | [], z, R, _, hz => by simp [hz]
  | y :: Z, z, R, hZ, hz => by
    simp only [List.cons_append, List.takeWhile, hZ y (by simp)]
    rw [takeWhile_app Z z R (fun x hx => hZ x (by simp [hx])) hz]

/-- **読み出し**: 停止配置のテープから、停止語 e_h w₀ がそのまま戻る（印字途中の a′ も a として）。 -/
theorem readout_fin {B : BTS} (hB : B.Valid) {s : Nat} {w0' : List XSym}
    (hw : WF1 B (.e B.h :: w0'.map proj)) : readout B (finList B s w0') = .e B.h :: w0'.map proj := by
  obtain ⟨hok, h1, _⟩ := hw
  have hA : ∀ x ∈ w0', ∃ i, (x = .a i ∨ x = .a' i) ∧ 1 ≤ i ∧ i ≤ B.q := by
    intro x hx
    have hx' := hok (proj x) (by simp; exact Or.inr ⟨x, hx, rfl⟩)
    have h0 : w0'.countP (fun x => BSym.isE (proj x)) = 0 := by
      have := h1; simp only [List.countP_cons, BSym.isE, List.countP_map] at this
      simpa [Function.comp_def] using this
    have hne := List.countP_eq_zero.mp h0 x hx
    cases x with
    | a i' => exact ⟨i', .inl rfl, hx'.1, hx'.2⟩
    | a' i' => exact ⟨i', .inr rfl, hx'.1, hx'.2⟩
    | e j' => simp [proj, BSym.isE] at hne
  obtain ⟨pre, z, hpz⟩ := runs_pre (8 * (B.q * (B.h + 1)) + 5) (encX B w0' ++ [b, b])
    (c :: b :: b :: (flat (allG B s)).map gb) 0
  have hr := runs_encX B w0' (fun x hx => by obtain ⟨i, h, h', _⟩ := hA x hx; exact ⟨i, h, h'⟩)
  have hfin : finList B s w0' = c :: b :: b :: (flat (allG B s)).map gb ++
      rb (8 * (B.q * (B.h + 1)) + 5) ++ δ :: (encX B w0' ++ [b, b]) := by simp [finList]
  rw [readout, hfin, hpz, hr]
  have hdl : (pre ++ (z + (8 * (B.q * (B.h + 1)) + 5)) :: (w0'.map (alen B) ++ [3])).dropLast =
      pre ++ (z + (8 * (B.q * (B.h + 1)) + 5)) :: w0'.map (alen B) := by
    rw [show pre ++ (z + (8 * (B.q * (B.h + 1)) + 5)) :: (w0'.map (alen B) ++ [3]) =
      (pre ++ (z + (8 * (B.q * (B.h + 1)) + 5)) :: w0'.map (alen B)) ++ [3] by simp,
      List.dropLast_concat]
  have hhq : B.q ≤ B.h * B.q := Nat.le_mul_of_pos_left _ (by have := hB.2.1; omega)
  rw [hdl, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    takeWhile_app]
  · simp only [List.reverse_reverse, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, hx', hi, hiq⟩ := hA x hx
    rcases hx' with rfl | rfl
    · simp only [Function.comp, alen, decA, proj]
      rw [if_pos (by omega)]; congr 1; omega
    · simp only [Function.comp, alen, decA, proj]
      rw [if_neg (by omega)]; congr 1; omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    obtain ⟨i, hx', hi, hiq⟩ := hA x hx
    have : B.q * (B.h + 1) = B.h * B.q + B.q := by rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]
    rcases hx' with rfl | rfl <;> simp [alen] <;> omega
  · simp

/-! ## 6. 主定理 -/

/-- 原典の語から細分した語へ（a は通常の形）。 -/
def inj : BSym → XSym
  | .a i => .a i
  | .e j => .e j

theorem proj_inj (w : List BSym) : (w.map inj).map proj = w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [inj, proj, ih]

theorem GoodX_inj : ∀ w : List BSym, GoodX (w.map inj)
  | [] => trivial
  | [_] => trivial
  | x :: y :: w => ⟨by cases x <;> cases y <;> simp [inj], GoodX_inj (y :: w)⟩

/-- 式 (3) の初期配置（S* は空）: … c ⟨B⟩ ⟨w⟩ D c …、状態 u1、ヘッドは ⟨w⟩ の先頭。 -/
def init (B : BTS) (w : List BSym) : Cfg St Empty Sy := K u1 (encB B) (enc B w)

theorem init_eq (B : BTS) (w : List BSym) : init B w = rep B (w.map inj) 0 := by
  simp [init, rep, enc]
  rfl

def Out (B : BTS) (wf : List BSym) (e : Cfg St Empty Sy) : Prop :=
  ∃ L, e = K u6 [] L ∧ readout B L = wf

theorem u64_simulates {B : BTS} (hB : B.Valid) {w : List BSym} (hw : WF1 B w) :
    (∀ n wf, BHaltsIn B n w wf → ∃ N e, n ≤ N ∧ HaltsIn U64 N (init B w) e ∧ Out B wf e) ∧
    (∀ N e, HaltsIn U64 N (init B w) e → ∃ n wf, BHaltsIn B n w wf ∧ Out B wf e) ∧
    ((∀ n wf, ¬ BHaltsIn B n w wf) ↔ (∀ N e, ¬ HaltsIn U64 N (init B w) e)) := by
  refine simulates_rel (WF1 B) (fun w c => ∃ w' s, w'.map proj = w ∧ GoodX w' ∧ c = rep B w' s)
    (Out B) U64_det (fun w w' h hw => WF1_step hB h hw) (fun w hw hh => progress1 hw hh) ?_ ?_ hw
    ⟨w.map inj, 0, proj_inj w, GoodX_inj w, init_eq B w⟩
  · rintro w w₂ c hw hs ⟨w', s, hpr, hg, rfl⟩
    obtain ⟨w₂', s', hpr', hg', h⟩ := step_sim hB hs hw hpr hg s
    exact ⟨_, h, w₂', s', hpr', hg', rfl⟩
  · rintro w c hw ⟨w0, rfl⟩ ⟨w', s, hpr, hg, rfl⟩
    obtain ⟨x, w0', rfl⟩ : ∃ x w0', w' = x :: w0' := by
      cases w' with
      | nil => simp at hpr
      | cons x w0' => exact ⟨x, w0', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hpr
    obtain ⟨hx, hw0⟩ := hpr
    have hxe : x = .e B.h := by cases x <;> simp_all [proj]
    subst hxe; subst hw0
    exact ⟨_, halt_sim hB w0' s, halted_u6 [] _, finList B s w0', rfl, readout_fin hB hw⟩

end UTM.NW64
