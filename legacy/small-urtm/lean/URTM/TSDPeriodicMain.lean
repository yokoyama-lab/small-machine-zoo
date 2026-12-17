/-
  2 状態 RTM の停止問題: **周期的な背景（弱い万能性）での決定可能性**。方向状態機械の層。**手書き**。
  （台帳 P-urtm-17・出口 X-urtm2state-04。docs/16 §3 の紙の証明の機械化。2026-10-24）

  初期配置は `… wL wL u wR wR …`: 窓 [a,b] の外は、左が周期 pL、右が周期 pR の語。
  `TSDMain` の `halt_time_bound` / `decideHalt_correct` は「窓の外 = 0」を仮定する。ここでは
  それを周期の背景へ置き換える（既存のファイルは変えない）:

    * §1 `InWinB` / `ccode_ltB` / `ccode_injB` / `zorb_inwinB` : 窓の配置の番号づけを
      「窓の外 = 背景 bg（初期の中身）」へ一般化（批判 M1: 旧版は符号化で「外 = 0」を使っていた）
    * §2 `central_bound_gen` : 補題 D（中央の上界）。背景は任意で、半直線の中で停止する枝の
      入場の上界（2·nsym+1）を仮定として受け取る形にした
    * §3 `inside_halt_bound_same_left` / `depth_bound_p_left` : 鏡像版（批判 M4）
    * §4 `aligned_right` / `aligned_left` : 停止セルと位相の揃った窓の端を選ぶ（docs/16 §3 の 1）
    * §5 `halt_time_bound_p` : **停止するなら歩数は `haltBoundP nsym a b pL pR` 未満**
      `decideHaltP_correct` : **停止問題は決定可能**（上界まで素朴に回す）
    * §6 `PInput` / `decideHaltFin_correct` : 入力を有限の表示（窓の中身 u・左右の周期語 wL, wR・
      ヘッドの位置）で与えた版（批判 L3）
    * §7 片側だけ周期（semi-weak）は pL = 1 の特別な場合

  上界の式（批判 L2）。w = b − a + 1、csize n W = n^W · (3W) として
      W₀ = w + pL + pR,   NB = csize nsym W₀ · (2·nsym + 3) + 1,
      H  = csize nsym (W₀ + NB · (pL + pR)).
  NB は位相を揃えた窓（幅 ≤ W₀）の両側の半直線への入場回数の上界、ヘッドは窓から
  左へ NB·pL・右へ NB·pR より遠くへは行かない（`depth_bound_p`）。
-/
import URTM.TSDPeriodic
import URTM.TSDMain

namespace URTM.TwoState

/-! ## 1. 窓の配置の番号づけ（窓の外 = 背景） -/

/-- 窓 [lo, lo+W) に収まった配置: ヘッドは窓の中、窓の外は背景 bg、記号は nsym 未満。 -/
def InWinB (nsym : Nat) (lo : Int) (W : Nat) (bg : Int → Nat) (z : Conf2) : Prop :=
  lo ≤ z.pos ∧ z.pos < lo + W ∧ (∀ x, (x < lo ∨ lo + W ≤ x) → z.tape x = bg x) ∧
    ∀ x, z.tape x < nsym

theorem InWinB.mono {nsym : Nat} {lo : Int} {W W' : Nat} {bg : Int → Nat} {z : Conf2}
    (h : InWinB nsym lo W bg z) (hW : W ≤ W') : InWinB nsym lo W' bg z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by omega, fun x hx => h3 x (by omega), h4⟩

theorem ccode_ltB {nsym : Nat} {lo : Int} {W : Nat} {bg : Int → Nat} {z : Conf2}
    (h : InWinB nsym lo W bg z) : ccode nsym lo W z < csize nsym W := by
  obtain ⟨h1, h2, _, h4⟩ := h
  have he := encW_lt nsym z.tape W lo (fun i _ => h4 _)
  have hp : (z.pos - lo).toNat * 3 + dcode z.dir < W * 3 := by
    have := dcode_lt z.dir
    have : (z.pos - lo).toNat < W := by omega
    omega
  unfold ccode csize
  have := lt_mul_of_digit hp he
  rw [Nat.mul_comm (nsym ^ W) (W * 3)]
  rw [Nat.mul_comm (encW nsym z.tape lo W) (W * 3)]
  omega

theorem ccode_injB {nsym : Nat} {lo : Int} {W : Nat} {bg : Int → Nat} {z₁ z₂ : Conf2}
    (h₁ : InWinB nsym lo W bg z₁) (h₂ : InWinB nsym lo W bg z₂)
    (h : ccode nsym lo W z₁ = ccode nsym lo W z₂) : z₁ = z₂ := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  have hW : 0 < W * 3 := by omega
  have hp1 : (z₁.pos - lo).toNat * 3 + dcode z₁.dir < W * 3 := by
    have := dcode_lt z₁.dir; have : (z₁.pos - lo).toNat < W := by omega
    omega
  have hp2 : (z₂.pos - lo).toNat * 3 + dcode z₂.dir < W * 3 := by
    have := dcode_lt z₂.dir; have : (z₂.pos - lo).toNat < W := by omega
    omega
  unfold ccode at h
  rw [Nat.mul_comm (encW nsym z₁.tape lo W), Nat.mul_comm (encW nsym z₂.tape lo W),
    Nat.add_comm, Nat.add_comm _ ((z₂.pos - lo).toNat * 3 + dcode z₂.dir)] at h
  obtain ⟨e1, e2⟩ := digit_eq hW hp1 hp2 h
  have hd1 := dcode_lt z₁.dir
  have hd2 := dcode_lt z₂.dir
  have e3 : dcode z₁.dir = dcode z₂.dir := by omega
  have e4 : (z₁.pos - lo).toNat = (z₂.pos - lo).toNat := by omega
  have hpos : z₁.pos = z₂.pos := by omega
  have hdir : z₁.dir = z₂.dir := dcode_inj e3
  have htape : z₁.tape = z₂.tape := by
    funext x
    by_cases hx : x < lo ∨ lo + W ≤ x
    · rw [a3 x hx, b3 x hx]
    · have := encW_inj nsym z₁.tape z₂.tape W lo (fun i _ => a4 _) (fun i _ => b4 _) e2
        (x - lo).toNat (by omega)
      rw [show lo + ((x - lo).toNat : Int) = x by omega] at this
      exact this
  cases z₁; cases z₂
  simp only at hpos hdir htape
  subst hpos; subst hdir; subst htape; rfl

/-- 窓の機械の軌道は窓の外に触れない: 窓の外は初期の中身のまま。 -/
theorem zorb_inwinB {π : Rule} {c : Conf2} {nsym : Nat} (hcl : Closed π nsym)
    (hinit : ∀ x, c.tape x < nsym) (a b : Int) (ha : a ≤ c.pos) (hb : c.pos ≤ b) :
    ∀ m z, zorb π a b c m = some z → InWinB nsym a (winW a b) c.tape z := by
  have hW : (winW a b : Int) = b - a + 1 := by unfold winW; omega
  intro m
  induction m with
  | zero =>
    intro z h
    have : c = z := Option.some.inj h
    subst this
    exact ⟨ha, by omega, fun x _ => rfl, hinit⟩
  | succ m ih =>
    intro z h
    change (zorb π a b c m).bind (stepZ π a b) = some z at h
    cases hm : zorb π a b c m with
    | none => rw [hm] at h; exact absurd h (by simp)
    | some y =>
      rw [hm] at h
      obtain ⟨y1, y2, y3, y4⟩ := ih y hm
      change stepZ π a b y = some z at h
      unfold stepZ at h
      cases hr : π y.dir (y.tape y.pos) with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some vd =>
        obtain ⟨v, d'⟩ := vd
        rw [hr] at h
        have hv : v < nsym := hcl _ _ _ _ (y4 _) hr
        have htape : ∀ x, (x < a ∨ a + (winW a b : Int) ≤ x) →
            write y.tape y.pos v x = c.tape x := by
          intro x hx
          have hne : x ≠ y.pos := by omega
          rw [write_off _ _ _ hne]; exact y3 x hx
        have hsym : ∀ x, write y.tape y.pos v x < nsym := by
          intro x; unfold write; split
          · exact hv
          · exact y4 x
        simp only at h
        split at h
        · rename_i hw
          have e := (Option.some.inj h).symm
          subst e
          exact ⟨hw.1, by show move d' y.pos < _; omega, htape, hsym⟩
        · have e := (Option.some.inj h).symm
          subst e
          exact ⟨y1, y2, htape, hsym⟩

/-! ## 2. 補題 D（中央の上界）を任意の背景で -/

section CentralGen
variable {π : Rule} {c : Conf2} {T : Nat}

/-- **中央の上界（背景は任意）**。窓 [a,b] の外の初期の中身には何も仮定しない。
    代わりに「右（左）の半直線の中で停止するなら、その半直線への入場は 2·nsym+1 回以下」を
    仮定 `hRside`・`hLside` として受け取る（空白なら `inside_halt_bound`、周期の背景なら
    位相を揃えた窓で `inside_halt_bound_same` が与える）。番号づけの窓の幅 W は winW a b 以上なら何でもよい。 -/
theorem HaltRun.central_bound_gen (hZ : NoZ π) (hR : HaltRun π c T) {nsym : Nat}
    (hcl : Closed π nsym) (hinit : ∀ x, c.tape x < nsym) (a b : Int) (hab : a ≤ b)
    (ha : a ≤ c.pos) (hb : c.pos ≤ b) (W : Nat) (hW : winW a b ≤ W)
    (hRside : b < P π c T → Ent π c (b + 1) T ≤ 2 * nsym + 1)
    (hLside : P π c T < a → EntL π c a T ≤ 2 * nsym + 1) :
    Ent π c (b + 1) T ≤ csize nsym W * (2 * nsym + 3) + 1 ∧
      EntL π c a T ≤ csize nsym W * (2 * nsym + 3) + 1 := by
  have hc0 : a ≤ P π c 0 ∧ P π c 0 ≤ b := ⟨ha, hb⟩
  obtain ⟨tl, _, htlT, htlc, htld⟩ :=
    exists_last (fun u => a ≤ P π c u ∧ P π c u ≤ b) T 0 hc0
  rw [Nat.zero_add] at htlT htld
  obtain ⟨zl, hzl, ⟨hzp, hzd, hzt⟩, hE, hL⟩ :=
    hR.sim hZ a b hab ha hb (tl + 1) tl (by omega) htlT htlc
  have hEle : Ent π c (b + 1) T ≤ Ent π c (b + 1) tl + 1 := by
    rcases Nat.eq_or_lt_of_le htlT with h | h
    · rw [h]; omega
    · have e : T = (tl + 1) + (T - (tl + 1)) := by omega
      rw [e, Ent_const π c (b + 1) (tl + 1) _ (fun u h1 h2 hs => by
        have := htld u (by omega) (by omega); have := hs.1; omega)]
      exact Ent_succ_le π c (b + 1) tl
  have hLle : EntL π c a T ≤ EntL π c a tl + 1 := by
    rcases Nat.eq_or_lt_of_le htlT with h | h
    · rw [h]; omega
    · have e : T = (tl + 1) + (T - (tl + 1)) := by omega
      rw [e, EntL_const π c a (tl + 1) _ (fun u h1 h2 hs => by
        have := htld u (by omega) (by omega); have := hs.1; omega)]
      show EntL π c a tl + (if LStep π c a tl then 1 else 0) ≤ _
      split <;> omega
  have hkey : Cnt π c a b tl < csize nsym W * (2 * nsym + 3) := by
    refine Classical.byContradiction fun hbig => ?_
    have hn : csize nsym W * (2 * nsym + 3) ≤ Cnt π c a b tl := by omega
    generalize hZs : csize nsym W = Zs at hn
    generalize hnn : Cnt π c a b tl = n at hn hzl hE hL
    have hZn : Zs ≤ n := by
      have : Zs * 1 ≤ Zs * (2 * nsym + 3) := Nat.mul_le_mul_left Zs (by omega)
      omega
    have hdef : ∀ m, m ≤ n → zorb π a b c m ≠ none := by
      intro m hm hnone
      have := oorb_none_mono (stepZ π a b) c m (n - m) hnone
      rw [show m + (n - m) = n by omega] at this
      change zorb π a b c n = none at this
      rw [hzl] at this; exact absurd this (by simp)
    have hinw : ∀ m z, zorb π a b c m = some z → InWinB nsym a W c.tape z :=
      fun m z h => (zorb_inwinB hcl hinit a b ha hb m z h).mono hW
    have hcodes : ∀ m, m ≤ Zs → ccode nsym a W ((zorb π a b c m).getD c) < Zs := by
      intro m hm
      cases hq : zorb π a b c m with
      | none => exact absurd hq (hdef m (by omega))
      | some q => rw [← hZs]; exact ccode_ltB (hinw m q hq)
    obtain ⟨i, j, hij, hjZ, hq⟩ := pigeon Zs _ hcodes
    have heq : zorb π a b c i = zorb π a b c j := by
      cases hqi : zorb π a b c i with
      | none => exact absurd hqi (hdef i (by omega))
      | some qi =>
        cases hqj : zorb π a b c j with
        | none => exact absurd hqj (hdef j (by omega))
        | some qj =>
          simp only [hqi, hqj, Option.getD] at hq
          rw [ccode_injB (hinw i qi hqi) (hinw j qj hqj) hq]
    have hper : ∀ m, j ≤ m → zorb π a b c (m - (j - i)) = zorb π a b c m := by
      intro m hm
      have := oorb_shift_eq (stepZ π a b) c i j heq (m - j)
      rw [show i + (m - j) = m - (j - i) by omega, show j + (m - j) = m by omega] at this
      exact this
    have hlam : 1 ≤ j - i := by omega
    have hiter : ∀ q, q * (j - i) + i ≤ n → zorb π a b c (n - q * (j - i)) = some zl := by
      intro q
      induction q with
      | zero => intro _; rw [Nat.zero_mul, Nat.sub_zero]; exact hzl
      | succ q ih =>
        intro hq
        rw [Nat.succ_mul] at hq ⊢
        rw [show n - (q * (j - i) + (j - i)) = (n - q * (j - i)) - (j - i) by omega,
          hper (n - q * (j - i)) (by omega)]
        exact ih (by omega)
    have hQ : (2 * nsym + 2) * (j - i) ≤ (2 * nsym + 2) * Zs :=
      Nat.mul_le_mul_left _ (by omega)
    have hn' : (2 * nsym + 2) * Zs + Zs ≤ n := by
      have : Zs * (2 * nsym + 3) = (2 * nsym + 2) * Zs + Zs := by
        rw [Nat.mul_comm, Nat.succ_mul]
      omega
    rcases Nat.eq_or_lt_of_le htlT with htT | htT
    · -- 窓の中で停止
      have hh := hR.halt
      rw [← htT] at hh
      have hsz : stepZ π a b zl = none := by
        unfold stepZ
        have hread : zl.tape zl.pos = (tr π c tl).tape (tr π c tl).pos := by
          rw [hzp]; exact hzt _ htlc.1 htlc.2
        rw [hread, hzd]
        unfold step2 at hh
        cases hr : π (tr π c tl).dir ((tr π c tl).tape (tr π c tl).pos) with
        | none => rfl
        | some r => rw [hr] at hh; exact absurd hh (by simp)
      have h1 : zorb π a b c (n + 1) = none := by
        show (zorb π a b c n).bind (stepZ π a b) = none; rw [hzl]; exact hsz
      have h2 := hper (n + 1) (by omega)
      rw [h1] at h2
      exact hdef (n + 1 - (j - i)) (by omega) h2
    · -- 半直線の中で停止
      have hout : ¬ (a ≤ P π c (tl + 1) ∧ P π c (tl + 1) ≤ b) := htld (tl + 1) (by omega) htT
      have hst := hR.step tl htT
      obtain ⟨v, d', hr, _, hps, _⟩ := step2_some π hst
      have hread : zl.tape zl.pos = (tr π c tl).tape (tr π c tl).pos := by
        rw [hzp]; exact hzt _ htlc.1 htlc.2
      have hrz : π zl.dir (zl.tape zl.pos) = some (v, d') := by rw [hread, hzd]; exact hr
      have hmv : move d' zl.pos = P π c (tl + 1) := by
        rw [hzp]; show _ = (tr π c (tl + 1)).pos; rw [hps]
      have hm1 := hR.move1 hZ tl htT
      by_cases hright : b < P π c (tl + 1)
      · have hgt : b < P π c T := by
          have := hR.outside_right hZ a b hab (tl + 1) (T - (tl + 1)) (by omega) hright
            (fun u h1 h2 => htld u (by omega) (by omega))
          rwa [show tl + 1 + (T - (tl + 1)) = T by omega] at this
        have hin := hRside hgt
        have hrefl : reflR π b zl = 1 := by
          unfold reflR; rw [hrz]; simp only; rw [if_pos (by rw [hmv]; exact hright)]
        have hge := RefR_ge π a b c (j - i) hlam (2 * nsym + 2) n (by omega)
          (fun q h1 h2 => ⟨zl, hiter q (by
            have : q * (j - i) ≤ (2 * nsym + 2) * (j - i) := Nat.mul_le_mul_right _ h2
            omega), hrefl⟩)
        have hstep : EntStep π c (b + 1) tl := ⟨by omega, by omega⟩
        have h3 := Ent_mono' π c (b + 1) (show tl + 1 ≤ T by omega)
        rw [Ent_succ_of π c (b + 1) tl hstep, hE] at h3
        omega
      · have hleft : P π c (tl + 1) < a := by omega
        have hlt : P π c T < a := by
          have := hR.outside_left hZ a b hab (tl + 1) (T - (tl + 1)) (by omega) hleft
            (fun u h1 h2 => htld u (by omega) (by omega))
          rwa [show tl + 1 + (T - (tl + 1)) = T by omega] at this
        have hin := hLside hlt
        have hrefl : reflL π a zl = 1 := by
          unfold reflL; rw [hrz]; simp only; rw [if_pos (by rw [hmv]; exact hleft)]
        have hge := RefL_ge π a b c (j - i) hlam (2 * nsym + 2) n (by omega)
          (fun q h1 h2 => ⟨zl, hiter q (by
            have : q * (j - i) ≤ (2 * nsym + 2) * (j - i) := Nat.mul_le_mul_right _ h2
            omega), hrefl⟩)
        have hstep : LStep π c a tl := ⟨by omega, by omega⟩
        have h3 : EntL π c a (tl + 1) ≤ EntL π c a T := by
          have e : T = (tl + 1) + (T - (tl + 1)) := by omega
          rw [e, EntL_const π c a (tl + 1) _ (fun u h1 h2 hs => by
            have := htld u (by omega) (by omega); have := hs.1; omega)]
          exact Nat.le_refl _
        have h4 : EntL π c a (tl + 1) = EntL π c a tl + 1 := by
          show EntL π c a tl + (if LStep π c a tl then 1 else 0) = _
          rw [if_pos hstep]
        rw [h4, hL] at h3
        omega
  have hr1 := RefR_le π a b c (Cnt π c a b tl)
  have hl1 := RefL_le π a b c (Cnt π c a b tl)
  constructor <;> omega

end CentralGen

/-! ## 3. 鏡像版（左の周期の半直線） -/

section LeftP
variable {π : Rule} {c : Conf2} {T : Nat}

/-- 左の半直線 (-∞, a-1] の中で停止し、停止セルと境界セル a-1 の初期記号が等しければ、
    左の半直線への入場は 2·nsym+1 回以下（`inside_halt_bound_same` の鏡像）。 -/
theorem HaltRun.inside_halt_bound_same_left (hZ : NoZ π) (hR : HaltRun π c T) {nsym : Nat}
    (hcl : Closed π nsym) (hinit : ∀ x, c.tape x < nsym) (a : Int)
    (h0 : a ≤ c.pos) (hin : P π c T ≤ a - 1) (hsame : c.tape (P π c T) = c.tape (a - 1)) :
    EntL π c a T ≤ 2 * nsym + 1 := by
  rw [EntL_eq_mir]
  refine hR.mir.inside_halt_bound_same (NoZ_mir hZ) (Closed_mir hcl)
    (fun x => by show c.tape (-x) < nsym; exact hinit (-x)) (1 - a)
    (by show -c.pos < 1 - a; omega) (by rw [P_mir]; omega) ?_
  rw [P_mir]
  show c.tape (-(-P π c T)) = c.tape (-(1 - a))
  rw [Int.neg_neg, show -(1 - a) = a - 1 by omega]
  exact hsame

/-- **左の深さの上界（周期 p）**: (-∞, a-1] の初期の中身が周期 p なら、ヘッドは
    a - 1 - p·(左への入場回数) より左へは行かない（`depth_bound_p` の鏡像）。 -/
theorem HaltRun.depth_bound_p_left (hZ : NoZ π) (hR : HaltRun π c T) (a : Int) (p : Nat)
    (hp : 1 ≤ p) (hper : ∀ x, x + p ≤ a - 1 → c.tape x = c.tape (x + p)) (h0 : a ≤ c.pos) :
    ∀ t, t ≤ T → a - 1 - ((EntL π c a T * p : Nat) : Int) < P π c t := by
  intro t ht
  have := hR.mir.depth_bound_p (NoZ_mir hZ) (1 - a) p hp
    (fun x hx => by
      show c.tape (-x) = c.tape (-(x - p))
      rw [show -(x - (p : Int)) = -x + p by omega]
      exact hper (-x) (by omega))
    (by show -c.pos < 1 - a; omega) t ht
  rw [P_mir, ← EntL_eq_mir] at this
  omega

end LeftP

/-! ## 4. 停止セルと位相の揃った窓の端 -/

theorem per_iter_right (c : Conf2) (b : Int) (p : Nat)
    (hper : ∀ x, b < x → c.tape (x + p) = c.tape x) :
    ∀ (n : Nat) (x : Int), b < x → c.tape (x + ((n * p : Nat) : Int)) = c.tape x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have e : x + (((n + 1) * p : Nat) : Int) = (x + ((n * p : Nat) : Int)) + p := by
      rw [Nat.succ_mul]; push_cast; omega
    have h0 : (0 : Int) ≤ ((n * p : Nat) : Int) := Int.natCast_nonneg _
    rw [e, hper _ (by omega), ih x hx]

theorem per_iter_left (c : Conf2) (a : Int) (p : Nat)
    (hper : ∀ x, x < a → c.tape (x - p) = c.tape x) :
    ∀ (n : Nat) (x : Int), x < a → c.tape (x - ((n * p : Nat) : Int)) = c.tape x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have e : x - (((n + 1) * p : Nat) : Int) = (x - ((n * p : Nat) : Int)) - p := by
      rw [Nat.succ_mul]; push_cast; omega
    have h0 : (0 : Int) ≤ ((n * p : Nat) : Int) := Int.natCast_nonneg _
    rw [e, hper _ (by omega), ih x hx]

/-- 右の周期の領域 (b, ∞) のセル y に対し、b' ∈ [b, b+p) で b'+1 ≡ y (mod p) となるものが
    あり、y は b' より右で、y と b'+1 の初期記号は等しい（docs/16 §3 の 1）。 -/
theorem aligned_right (c : Conf2) (b : Int) (p : Nat) (hp : 1 ≤ p)
    (hper : ∀ x, b < x → c.tape (x + p) = c.tape x) (y : Int) (hy : b < y) :
    ∃ b' : Int, b ≤ b' ∧ b' < b + p ∧ b' < y ∧ c.tape y = c.tape (b' + 1) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, (d : Int) = y - b - 1 := ⟨(y - b - 1).toNat, by omega⟩
  have hdm : d / p * p + d % p = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d p
  have hr : d % p < p := Nat.mod_lt d (by omega)
  have hit := per_iter_right c b p hper (d / p) (b + ((d % p : Nat) : Int) + 1) (by omega)
  generalize d / p * p = M at hdm hit
  generalize d % p = r at hdm hr hit
  refine ⟨b + (r : Int), by omega, by omega, by omega, ?_⟩
  rw [← hit]; congr 1; omega

/-- 左の周期の領域 (-∞, a) のセル y に対し、a' ∈ (a-p, a] で a'-1 ≡ y (mod p) となるものが
    あり、y は a' より左で、y と a'-1 の初期記号は等しい。 -/
theorem aligned_left (c : Conf2) (a : Int) (p : Nat) (hp : 1 ≤ p)
    (hper : ∀ x, x < a → c.tape (x - p) = c.tape x) (y : Int) (hy : y < a) :
    ∃ a' : Int, a - p < a' ∧ a' ≤ a ∧ y < a' ∧ c.tape y = c.tape (a' - 1) := by
  obtain ⟨d, hd⟩ : ∃ d : Nat, (d : Int) = a - 1 - y := ⟨(a - 1 - y).toNat, by omega⟩
  have hdm : d / p * p + d % p = d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d p
  have hr : d % p < p := Nat.mod_lt d (by omega)
  have hit := per_iter_left c a p hper (d / p) (a - ((d % p : Nat) : Int) - 1) (by omega)
  generalize d / p * p = M at hdm hit
  generalize d % p = r at hdm hr hit
  refine ⟨a - (r : Int), by omega, by omega, by omega, ?_⟩
  rw [← hit]; congr 1; omega

/-! ## 5. 主定理: 停止までの歩数の上界と決定手続き -/

/-- 位相を揃えた窓の幅の上界: (b - a + 1) + pL + pR。 -/
def wmaxP (a b : Int) (pL pR : Nat) : Nat := winW a b + pL + pR

/-- 両側の半直線への入場回数の上界。 -/
def entBoundP (nsym : Nat) (a b : Int) (pL pR : Nat) : Nat :=
  csize nsym (wmaxP a b pL pR) * (2 * nsym + 3) + 1

/-- **停止までの歩数の上界 H**（周期の背景）。 -/
def haltBoundP (nsym : Nat) (a b : Int) (pL pR : Nat) : Nat :=
  csize nsym (wmaxP a b pL pR + entBoundP nsym a b pL pR * (pL + pR))

section MainP
variable {π : Rule} {c : Conf2} {T : Nat}

/-- **停止までの歩数の上界（周期の背景）**。窓 [a,b] の外は、左が周期 pL、右が周期 pR。 -/
theorem HaltRun.halt_time_bound_p (hZ : NoZ π) (hR : HaltRun π c T) {nsym : Nat}
    (hcl : Closed π nsym) (hinit : ∀ x, c.tape x < nsym) (a b : Int) (pL pR : Nat)
    (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hperL : ∀ x, x < a → c.tape (x - pL) = c.tape x)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    T < haltBoundP nsym a b pL pR := by
  -- 1. 停止セルの位相に揃えた窓 [a', b']
  obtain ⟨a', b', ha'1, ha'2, hb'1, hb'2, hRal, hLal⟩ : ∃ a' b' : Int,
      a - pL < a' ∧ a' ≤ a ∧ b ≤ b' ∧ b' < b + pR ∧
      (b' < P π c T → c.tape (P π c T) = c.tape (b' + 1)) ∧
      (P π c T < a' → c.tape (P π c T) = c.tape (a' - 1)) := by
    by_cases hy1 : b < P π c T
    · obtain ⟨b', h1, h2, _, h4⟩ := aligned_right c b pR hpR hperR _ hy1
      exact ⟨a, b', by omega, Int.le_refl _, h1, h2, fun _ => h4, fun h => absurd h (by omega)⟩
    · by_cases hy2 : P π c T < a
      · obtain ⟨a', h1, h2, _, h4⟩ := aligned_left c a pL hpL hperL _ hy2
        exact ⟨a', b, h1, h2, Int.le_refl _, by omega, fun h => absurd h (by omega), fun _ => h4⟩
      · exact ⟨a, b, by omega, Int.le_refl _, Int.le_refl _, by omega,
          fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  -- 2. 中央の上界（位相が揃っているので半直線の中の停止は inside_halt_bound_same で抑わる）
  have hWle : winW a' b' ≤ wmaxP a b pL pR := by unfold wmaxP winW; omega
  obtain ⟨hER, hEL⟩ := hR.central_bound_gen hZ hcl hinit a' b' (by omega) (by omega) (by omega)
    (wmaxP a b pL pR) hWle
    (fun h => hR.inside_halt_bound_same hZ hcl hinit (b' + 1) (by omega) (by omega) (hRal h))
    (fun h => hR.inside_halt_bound_same_left hZ hcl hinit a' (by omega) (by omega) (hLal h))
  have hER' : Ent π c (b' + 1) T ≤ entBoundP nsym a b pL pR := hER
  have hEL' : EntL π c a' T ≤ entBoundP nsym a b pL pR := hEL
  generalize hNB : entBoundP nsym a b pL pR = NB at hER' hEL'
  -- 3. 深さ（ずらしは周期の倍数）
  have hposR := hR.depth_bound_p hZ (b' + 1) pR hpR
    (fun x hx => by
      have := hperR (x - pR) (by omega)
      rw [show x - (pR : Int) + pR = x by omega] at this; exact this) (by omega)
  have hposL := hR.depth_bound_p_left hZ a' pL hpL
    (fun x hx => by
      have := hperL (x + pL) (by omega)
      rw [show x + (pL : Int) - pL = x by omega] at this; exact this) (by omega)
  have hmR : Ent π c (b' + 1) T * pR ≤ NB * pR := Nat.mul_le_mul_right pR hER'
  have hmL : EntL π c a' T * pL ≤ NB * pL := Nat.mul_le_mul_right pL hEL'
  have hposR' : ∀ t, t ≤ T → P π c t ≤ b' + ((NB * pR : Nat) : Int) := by
    intro t ht
    have h1 := hposR t ht
    have h2 := hmR
    generalize Ent π c (b' + 1) T * pR = A at h1 h2
    generalize NB * pR = B at h2 ⊢
    omega
  have hposL' : ∀ t, t ≤ T → a' - ((NB * pL : Nat) : Int) ≤ P π c t := by
    intro t ht
    have h1 := hposL t ht
    have h2 := hmL
    generalize EntL π c a' T * pL = A at h1 h2
    generalize NB * pL = B at h2 ⊢
    omega
  -- 4. 窓の外は凍結、窓の中の配置は有限個、繰り返さない → 鳩の巣
  unfold haltBoundP
  rw [hNB, Nat.mul_add]
  have hWm : (wmaxP a b pL pR : Int) = b - a + 1 + pL + pR := by unfold wmaxP winW; omega
  generalize NB * pL = BL at hposL' ⊢
  generalize NB * pR = BR at hposR' ⊢
  generalize wmaxP a b pL pR = Wm at hWm ⊢
  obtain ⟨lo, hlo⟩ : ∃ lo : Int, lo = a' - BL := ⟨_, rfl⟩
  have hinw : ∀ t, t ≤ T → InWinB nsym lo (Wm + (BL + BR)) c.tape (tr π c t) := by
    intro t ht
    have h1 := hposL' t ht
    have h2 := hposR' t ht
    refine ⟨by show lo ≤ P π c t; omega, by show P π c t < lo + _; omega, ?_,
      hR.tape_lt hcl hinit t ht⟩
    intro x hx
    have hfz := hR.cell_frozen x 0 t (by omega) (fun u _ hu he => by
      have k1 := hposL' u (by omega); have k2 := hposR' u (by omega)
      rw [he] at k1 k2
      rcases hx with hx | hx <;> omega)
    rw [Nat.zero_add] at hfz
    rw [hfz]; rfl
  refine Classical.byContradiction fun hbig => ?_
  have hK : csize nsym (Wm + (BL + BR)) ≤ T := by omega
  obtain ⟨i, j, hij, hjK, hq⟩ := pigeon (csize nsym (Wm + (BL + BR)))
    (fun t => ccode nsym lo (Wm + (BL + BR)) (tr π c t))
    (fun t ht => ccode_ltB (hinw t (by omega)))
  exact hR.no_repeat i j hij (by omega)
    (ccode_injB (hinw i (by omega)) (hinw j (by omega)) hq)

end MainP

/-- **決定手続き（周期の背景）**: `haltBoundP` 歩だけ回して停止したかを返す。 -/
def decideHaltP (π : Rule) (nsym : Nat) (a b : Int) (pL pR : Nat) (c : Conf2) : Bool :=
  (run2 π (haltBoundP nsym a b pL pR) c).isNone

/-- **主定理（方向状態機械の停止問題は周期の背景の上で決定可能）**。
    窓 [a,b] の外は左が周期 pL・右が周期 pR、ヘッドは窓の中。可逆性は使わない。 -/
theorem decideHaltP_correct (π : Rule) (hZ : NoZ π) (nsym : Nat) (hcl : Closed π nsym)
    (a b : Int) (pL pR : Nat) (hpL : 1 ≤ pL) (hpR : 1 ≤ pR) (c : Conf2)
    (hinit : ∀ x, c.tape x < nsym) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hperL : ∀ x, x < a → c.tape (x - pL) = c.tape x)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decideHaltP π nsym a b pL pR c = true ↔ Halts π c := by
  constructor
  · intro h
    unfold decideHaltP at h
    cases hr : run2 π (haltBoundP nsym a b pL pR) c with
    | none => exact ⟨_, hr⟩
    | some x => rw [hr] at h; exact absurd h (by simp)
  · intro h
    obtain ⟨T, hR⟩ := halts_haltRun h
    have hT := hR.halt_time_bound_p hZ hcl hinit a b pL pR hpL hpR ha hb hperL hperR
    have := run2_none_mono π c (T + 1) (haltBoundP nsym a b pL pR) hR.dead (by omega)
    unfold decideHaltP; rw [this]; rfl

/-! ## 6. 有限の表示（窓の中身 u・左右の周期語 wL, wR・ヘッドの位置） -/

/-- リストの i 番目（範囲外は 0）。 -/
def lget : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lget xs n

theorem lget_lt {nsym : Nat} (h0 : 0 < nsym) :
    ∀ (l : List Nat) (i : Nat), (∀ s ∈ l, s < nsym) → lget l i < nsym := by
  intro l
  induction l with
  | nil => intro i _; exact h0
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => exact h x (by simp)
    | succ i => exact ih i (fun s hs => h s (by simp [hs]))

/-- 周期の背景つきの初期配置の有限の表示 `… wL wL u wR wR …`。セル 0 が u の先頭、
    ヘッドはセル `hd`。 -/
structure PInput where
  u : List Nat
  wL : List Nat
  wR : List Nat
  hd : Nat

/-- 表示が表すテープ。セル -1 は wL の末尾、セル |u| は wR の先頭。 -/
def PInput.tape (I : PInput) : Int → Nat := fun x =>
  if x < 0 then lget I.wL (I.wL.length - 1 - (-x - 1).toNat % I.wL.length)
  else if x < I.u.length then lget I.u x.toNat
  else lget I.wR ((x - I.u.length).toNat % I.wR.length)

/-- 表示が正しい: ヘッドは窓の中、周期語は空でない、記号は nsym 未満。 -/
def PInput.Valid (I : PInput) (nsym : Nat) : Prop :=
  I.hd < I.u.length ∧ 1 ≤ I.wL.length ∧ 1 ≤ I.wR.length ∧ ∀ s ∈ I.u ++ I.wL ++ I.wR, s < nsym

instance (I : PInput) (nsym : Nat) : Decidable (I.Valid nsym) :=
  inferInstanceAs (Decidable (I.hd < I.u.length ∧ 1 ≤ I.wL.length ∧ 1 ≤ I.wR.length ∧
    ∀ s ∈ I.u ++ I.wL ++ I.wR, s < nsym))

theorem PInput.tape_perL (I : PInput) (x : Int) (hx : x < 0) :
    I.tape (x - (I.wL.length : Int)) = I.tape x := by
  have h1 : x - (I.wL.length : Int) < 0 := by omega
  unfold PInput.tape
  rw [if_pos h1, if_pos hx]
  have e : (-(x - (I.wL.length : Int)) - 1).toNat = (-x - 1).toNat + I.wL.length := by omega
  rw [e, Nat.add_mod_right]

theorem PInput.tape_perR (I : PInput) (x : Int) (hx : (I.u.length : Int) - 1 < x) :
    I.tape (x + (I.wR.length : Int)) = I.tape x := by
  have h1 : ¬ (x + (I.wR.length : Int) < 0) := by omega
  have h2 : ¬ (x + (I.wR.length : Int) < (I.u.length : Int)) := by omega
  have h3 : ¬ (x < 0) := by omega
  have h4 : ¬ (x < (I.u.length : Int)) := by omega
  unfold PInput.tape
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  have e : (x + (I.wR.length : Int) - I.u.length).toNat
      = (x - I.u.length).toNat + I.wR.length := by omega
  rw [e, Nat.add_mod_right]

theorem PInput.nsym_pos {I : PInput} {nsym : Nat} (hV : I.Valid nsym) : 0 < nsym := by
  obtain ⟨hhd, _, _, hs⟩ := hV
  cases hu : I.u with
  | nil => rw [hu] at hhd; simp at hhd
  | cons s _ => exact Nat.lt_of_le_of_lt (Nat.zero_le s) (hs s (by simp [hu]))

theorem PInput.tape_lt {I : PInput} {nsym : Nat} (hV : I.Valid nsym) :
    ∀ x, I.tape x < nsym := by
  have h0 := PInput.nsym_pos hV
  obtain ⟨_, _, _, hs⟩ := hV
  intro x
  unfold PInput.tape
  split
  · exact lget_lt h0 _ _ (fun s h => hs s (by simp [h]))
  · split
    · exact lget_lt h0 _ _ (fun s h => hs s (by simp [h]))
    · exact lget_lt h0 _ _ (fun s h => hs s (by simp [h]))

/-- 表示から方向状態機械の配置へ（向き d）。 -/
def PInput.conf (I : PInput) (d : Dir) : Conf2 := ⟨I.tape, I.hd, d⟩

/-- **決定手続き（有限の表示から）**。窓は [0, |u|-1]、周期は |wL|・|wR|。 -/
def decideHaltFin (π : Rule) (nsym : Nat) (I : PInput) (d : Dir) : Bool :=
  decideHaltP π nsym 0 ((I.u.length : Int) - 1) I.wL.length I.wR.length (I.conf d)

/-- **主定理（有限の表示で与えた周期背景）**。 -/
theorem decideHaltFin_correct (π : Rule) (hZ : NoZ π) (nsym : Nat) (hcl : Closed π nsym)
    (I : PInput) (d : Dir) (hV : I.Valid nsym) :
    decideHaltFin π nsym I d = true ↔ Halts π (I.conf d) :=
  decideHaltP_correct π hZ nsym hcl 0 _ _ _ hV.2.1 hV.2.2.1 (I.conf d) (PInput.tape_lt hV)
    (by show (0 : Int) ≤ (I.hd : Int); omega)
    (by show (I.hd : Int) ≤ (I.u.length : Int) - 1; have := hV.1; omega)
    (fun x hx => I.tape_perL x hx) (fun x hx => I.tape_perR x hx)

/-! ## 7. 片側だけ周期（semi-weak）は特別な場合 -/

/-- **系（semi-weak）**: 窓の左が空白（有限）で右だけが周期なら、左の周期 1 の特別な場合。 -/
theorem decideHaltP_semiweak (π : Rule) (hZ : NoZ π) (nsym : Nat) (hcl : Closed π nsym)
    (a b : Int) (pR : Nat) (hpR : 1 ≤ pR) (c : Conf2) (hinit : ∀ x, c.tape x < nsym)
    (ha : a ≤ c.pos) (hb : c.pos ≤ b) (hblank : ∀ x, x < a → c.tape x = 0)
    (hperR : ∀ x, b < x → c.tape (x + pR) = c.tape x) :
    decideHaltP π nsym a b 1 pR c = true ↔ Halts π c :=
  decideHaltP_correct π hZ nsym hcl a b 1 pR (Nat.le_refl 1) hpR c hinit ha hb
    (fun x hx => by rw [hblank x hx, hblank _ (by omega)]) hperR

end URTM.TwoState
