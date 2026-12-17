/-
  2 状態 RTM の停止問題: 周期的な背景（弱い万能性）への拡張の 1 歩目。**手書き**。
  （台帳 P-urtm-17・2026-10-16。docs/16_periodic_background_2026-10-16.md）

  `TSDDepth` / `TSDClock` は「半直線 [k,∞) がはじめ空白」を仮定する。空白が効くのは
  「[k,∞) と [k+1,∞) の初期の中身が 1 つずらしで等しい」（平行移動不変性）と
  「境界セル k と停止セルの初期記号が等しい」の 2 点だけである。
  周期 p の背景では、ずらし幅を p にすれば前者が、停止セルと位相の揃った境界を取れば
  後者が成り立つ。このファイルはその置き換えを機械証明する（既存のファイルは変えない）:

    * `selfsim_never_halts_p` : 自己相似の逃走補題のずらし幅 p 版
    * `Chain_init_congr`      : 滞在の連鎖は [k,∞) の初期の中身だけで決まる
    * `entry_chain_gen`       : 補題 4.1（実行版）を任意の初期の中身へ（空白の仮定を外す）
    * `depth_step_p`          : 周期 p の半直線では、[k+p,∞) への入場は [k,∞) への入場より真に少ない
    * `depth_bound_p`         : ヘッドは k + p·(入場回数) より右へは行かない
    * `inside_halt_bound_same`: 停止セルと境界セル k の初期記号が等しければ、入場は 2·nsym+1 回以下
    * `inside_halt_depth_p`   : 上の 2 つの合成。位相の揃った周期半直線の中で停止するなら、
                                ヘッドは k + (2·nsym+1)·p より右へ行かない
-/
import URTM.TSDClock

namespace URTM.TwoState

/-! ## 自己相似の逃走（ずらし幅 p） -/

theorem selfsim_iter_p (π : Rule) (c c' : Conf2) (Δ p : Nat)
    (hrun : run2 π Δ c = some c')
    (hstay : ∀ j, j < Δ → ∀ cj, run2 π j c = some cj → c.pos ≤ cj.pos)
    (hpos : c'.pos = c.pos + p) (hdir : c'.dir = c.dir)
    (htape : ∀ x, c.pos + p ≤ x → c'.tape x = c.tape (x - p)) :
    ∀ (j m : Nat), m = j * p → ∃ cj, run2 π (j * Δ) c = some cj ∧
      AgreeFrom (c.pos + m) cj (shiftC c m) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    rw [Nat.zero_mul] at hm; subst hm
    refine ⟨c, by simp [run2_zero], ?_⟩
    refine ⟨fun i _ => ?_, by simp [shiftC], rfl⟩
    show c.tape i = shiftT c.tape ((0 : Nat) : Int) i
    simp [shiftT]
  | succ j ih =>
    intro m hm
    have hm' : m = j * p + p := by rw [hm, Nat.succ_mul]
    obtain ⟨cj, hcj, hag⟩ := ih (j * p) rfl
    generalize hq : j * p = q at hag hm'
    subst hm'
    have hsh : run2 π Δ (shiftC c q) = some (shiftC c' q) := by
      rw [run2_shift, hrun]; rfl
    have hstay' : ∀ i, i < Δ → ∀ ci, run2 π i (shiftC c q) = some ci →
        c.pos + q ≤ ci.pos := by
      intro i hi ci hci
      rw [run2_shift] at hci
      cases hr : run2 π i c with
      | none => rw [hr] at hci; exact absurd hci (by simp)
      | some x =>
        rw [hr] at hci
        have hx := hstay i hi x hr
        have : ci = shiftC x q := (Option.some.inj hci).symm
        rw [this]; show c.pos + q ≤ x.pos + q; omega
    rcases run_local_right π Δ (shiftC c q) cj hag.symm hstay' with ⟨h1, _⟩ | ⟨d₁, d₂, h1, h2, hag2⟩
    · rw [hsh] at h1; exact absurd h1 (by simp)
    · rw [hsh] at h1
      have hd1 : d₁ = shiftC c' q := (Option.some.inj h1).symm
      subst hd1
      refine ⟨d₂, ?_, ?_⟩
      · have e : (j + 1) * Δ = j * Δ + Δ := by rw [Nat.succ_mul]
        rw [e, run2_add, hcj]; exact h2
      · refine ⟨fun x hx => ?_, ?_, ?_⟩
        · have h3 := hag2.1 x (by push_cast at hx ⊢; omega)
          rw [← h3]
          show c'.tape (x - q) = c.tape (x - ((q + p : Nat) : Int))
          rw [htape (x - q) (by push_cast at hx; omega)]
          congr 1; push_cast; omega
        · rw [← hag2.2.1]; show c'.pos + q = c.pos + ((q + p : Nat) : Int)
          rw [hpos]; push_cast; omega
        · rw [← hag2.2.2]; show c'.dir = c.dir; exact hdir

/-- **自己相似の逃走補題（ずらし幅 p）**。位置 k・向き d から k 以上に留まったまま
    Δ ≥ 1 歩で位置 k+p・向き d に着き、そのとき [k+p,∞) の中身が出発時の [k,∞) の中身を
    p だけ右へずらしたものなら、実行は停止しない。 -/
theorem selfsim_never_halts_p (π : Rule) (c c' : Conf2) (Δ p : Nat) (hΔ : 1 ≤ Δ)
    (hrun : run2 π Δ c = some c')
    (hstay : ∀ j, j < Δ → ∀ cj, run2 π j c = some cj → c.pos ≤ cj.pos)
    (hpos : c'.pos = c.pos + p) (hdir : c'.dir = c.dir)
    (htape : ∀ x, c.pos + p ≤ x → c'.tape x = c.tape (x - p)) :
    ∀ n, run2 π n c ≠ none := by
  intro n hn
  obtain ⟨cj, hcj, _⟩ := selfsim_iter_p π c c' Δ p hrun hstay hpos hdir htape n (n * p) rfl
  have hle : n ≤ n * Δ := by
    have := Nat.mul_le_mul_left n hΔ; simpa using this
  rw [run2_none_mono π c n (n * Δ) hn hle] at hcj
  exact absurd hcj (by simp)

/-! ## 滞在の連鎖は [k,∞) の初期の中身だけで決まる -/

theorem Chain_init_congr (π : Rule) (k : Int) :
    ∀ (j : Nat) (u u' X : Int → Nat), (∀ x, k ≤ x → u' x = u x) →
      Chain π k j u X → Chain π k j u' X := by
  intro j
  cases j with
  | zero =>
    intro u u' X h hc x hx
    rw [hc x hx]; exact (h x hx).symm
  | succ j =>
    intro u u' X h hc
    obtain ⟨w, n, c', h1, h2, h3⟩ := hc
    exact ⟨w, n, c', Chain_init_congr π k j u u' w h h1, h2, h3⟩

section Periodic
variable {π : Rule} {c : Conf2} {T : Nat}

/-- **補題 4.1（実行版）、初期の中身は任意**。i 回目の入場時の [k,∞) の中身は、
    初期の中身から i-1 回の滞在を終えた中身に等しい（`entry_chain` から空白の仮定を外した）。 -/
theorem HaltRun.entry_chain_gen (hZ : NoZ π) (hR : HaltRun π c T) (k : Int)
    (h0 : c.pos < k) :
    ∀ (N s : Nat), s < N → s < T → EntStep π c k s →
      Chain π k (Ent π c k (s + 1) - 1) c.tape (tr π c (s + 1)).tape := by
  intro N
  induction N with
  | zero => intro s hs; omega
  | succ N ih =>
    intro s hsN hsT hE
    have hEs : Ent π c k (s + 1) = Ent π c k s + 1 := Ent_succ_of π c k s hE
    rw [hEs, Nat.add_sub_cancel]
    have hPs : P π c s = k - 1 := hE.1
    by_cases hz : Ent π c k s = 0
    · -- 最初の入場: それまでずっと k 未満なので [k,∞) は初期の中身のまま
      rw [hz]
      have hbelow := hR.stay_below hZ k 0 s (Nat.zero_le _) (by omega) h0
        (by rw [hz]; rfl)
      intro x hx
      have := hR.frozen_right k 0 (s + 1) (by omega) (by omega)
        (fun u _ hu => hbelow u (Nat.zero_le _) (by omega)) x hx
      rw [this]; rfl
    · obtain ⟨s₁, hs₁a, hs₁b, hs₁c⟩ :=
        Ent_grow π c k 0 s (Nat.zero_le _) (by show 0 < Ent π c k s; omega)
      obtain ⟨s', hs'a, hs'b, hs'E, hs'L⟩ :=
        exists_last (fun u => EntStep π c k u) (s - 1 - s₁) s₁ hs₁c
      have hs's : s' < s := by omega
      have hnoE : ∀ u, s' < u → u < s → ¬ EntStep π c k u :=
        fun u h1 h2 => hs'L u h1 (by omega)
      have hEs' : Ent π c k s = Ent π c k (s' + 1) := by
        have e : s = (s' + 1) + (s - (s' + 1)) := by omega
        rw [e, Ent_const π c k (s' + 1) (s - (s' + 1))
          (fun u h1 h2 => hnoE u (by omega) (by omega))]
      have IH := ih s' (by omega) (by omega) hs'E
      have hk1 : P π c (s' + 1) = k := hs'E.2
      have hd1 : (tr π c (s' + 1)).dir = Dir.R := hR.entry_dir hZ k s' (by omega) hs'E
      have hne : s ≠ s' + 1 := by intro h; rw [h] at hPs; omega
      obtain ⟨x₀, hx₀a, hx₀b, hx₀c, hx₀d, hx₀e⟩ :=
        hR.cross_down hZ k (s' + 1) s (by omega) (by omega) (by omega) (by omega)
      have hbelow : ∀ u, x₀ + 1 ≤ u → u ≤ s → P π c u < k := by
        apply hR.stay_below hZ k (x₀ + 1) s (by omega) (by omega) (by omega)
        have e : s = (x₀ + 1) + (s - (x₀ + 1)) := by omega
        rw [e, Ent_const π c k (x₀ + 1) (s - (x₀ + 1))
          (fun u h1 h2 => hnoE u (by omega) (by omega))]
      have hsoj := hR.soj_of k (s' + 1) (x₀ + 1) (by omega) (by omega)
        (fun u h1 h2 => hx₀e u h1 (by omega)) (by omega)
      have hk1' : (tr π c (s' + 1)).pos = k := hk1
      have heq : tr π c (s' + 1) = ⟨(tr π c (s' + 1)).tape, k, Dir.R⟩ := by
        rw [← hk1', ← hd1]
      rw [heq] at hsoj
      have hE1 : Ent π c k (s' + 1) = Ent π c k s' + 1 := Ent_succ_of π c k s' hs'E
      have hj : Ent π c k s = (Ent π c k (s' + 1) - 1) + 1 := by omega
      rw [hj]
      refine ⟨(tr π c (s' + 1)).tape, x₀ + 1 - (s' + 1), tr π c (x₀ + 1), ?_, hsoj, ?_⟩
      · exact IH
      · intro x hx
        exact hR.frozen_right k (x₀ + 1) (s + 1) (by omega) (by omega)
          (fun u h1 h2 => hbelow u h1 (by omega)) x hx

/-- **深さの 1 段（周期 p）**: [k,∞) の初期の中身が周期 p なら、[k+p,∞) への入場は
    [k,∞) への入場より真に少ない（0 でなければ）。 -/
theorem HaltRun.depth_step_p (hZ : NoZ π) (hR : HaltRun π c T) (k : Int) (p : Nat)
    (hp : 1 ≤ p) (hper : ∀ x, k + p ≤ x → c.tape x = c.tape (x - p)) (h0 : c.pos < k) :
    Ent π c (k + p) T < Ent π c k T ∨ Ent π c (k + p) T = 0 := by
  by_cases hc : Ent π c (k + p) T = 0
  · exact Or.inr hc
  left
  apply Nat.lt_of_not_le
  intro hge
  have hEk : 0 < Ent π c k T := by
    obtain ⟨s, hs1', hs2, hs3⟩ := Ent_grow π c (k + p) 0 T (Nat.zero_le _)
      (by show 0 < Ent π c (k + p) T; omega)
    have hPs : k ≤ P π c s := by have := hs3.1; omega
    obtain ⟨s₂, _, _, h3, h4, _⟩ :=
      hR.cross_up hZ k 0 s (by
        rcases Nat.eq_zero_or_pos s with h | h
        · rw [h] at hPs; exact absurd hPs (by show ¬ (k ≤ c.pos); omega)
        · exact h) (by omega) h0 hPs
    have := Ent_mono' π c k (show s₂ + 1 ≤ T by omega)
    rw [Ent_succ_of π c k s₂ ⟨h3, h4⟩] at this; omega
  obtain ⟨s₁, hs₁a, hs₁b, hs₁⟩ := Ent_grow π c k 0 T (Nat.zero_le _) hEk
  obtain ⟨e₁, he₁a, he₁b, he₁c, he₁d⟩ :=
    exists_first (fun u => EntStep π c k u) s₁ 0 (by simpa using hs₁)
  have hbel : ∀ u, u ≤ e₁ → P π c u < k := by
    have := hR.stay_below hZ k 0 e₁ (Nat.zero_le _) (by omega) h0 (by
      have e : e₁ = 0 + e₁ := by omega
      rw [e, Ent_const π c k 0 e₁ (fun u h1 h2 => he₁d u h1 (by omega))])
    exact fun u hu => this u (Nat.zero_le _) hu
  have hQ1 : Ent π c (k + p) (e₁ + 1) < Ent π c k (e₁ + 1) := by
    rw [Ent_succ_of π c k e₁ he₁c]
    have : Ent π c (k + p) (e₁ + 1) = 0 := by
      have e : e₁ + 1 = 0 + (e₁ + 1) := by omega
      rw [e, Ent_const π c (k + p) 0 (e₁ + 1) (fun u h1 h2 hs => by
        have := hbel u (by omega); have := hs.1; omega)]
      rfl
    omega
  have hle : e₁ + 1 ≤ T := by omega
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
    exists_first (fun u => Ent π c k u ≤ Ent π c (k + p) u) (T - (e₁ + 1)) (e₁ + 1)
      (by rw [show e₁ + 1 + (T - (e₁ + 1)) = T by omega]; exact hge)
  have ht0 : t ≠ e₁ + 1 := by intro h; rw [h] at ht3; omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hprev : ¬ (Ent π c k s ≤ Ent π c (k + p) s) := ht4 s (by omega) (by omega)
  have hsT : s < T := by omega
  have hA := Ent_succ_le π c k s
  have hB := Ent_succ_le π c (k + p) s
  have hmk := Ent_mono π c k s 1
  have hmk1 := Ent_mono π c (k + p) s 1
  have hstep : EntStep π c (k + p) s := by
    refine Classical.byContradiction fun hn => ?_
    rw [Ent_succ_not π c (k + p) s hn] at ht3; omega
  have hnotk : ¬ EntStep π c k s := by
    intro h; have := h.1; have := hstep.1; omega
  rw [Ent_succ_not π c k s hnotk, Ent_succ_of π c (k + p) s hstep] at ht3
  have hi : Ent π c k s = Ent π c (k + p) s + 1 := by omega
  have hPs : k ≤ P π c s := by have := hstep.1; omega
  obtain ⟨s₀, hs₀a, hs₀b, hs₀c, hs₀d⟩ := hR.last_entry hZ k s (by omega) h0 hPs
  have C1 := hR.entry_chain_gen hZ k h0 (s₀ + 1) s₀ (by omega) (by omega) hs₀b
  have C2 := hR.entry_chain_gen hZ (k + p) (by omega) (s + 1) s (by omega) hsT hstep
  rw [hs₀c] at C1
  rw [Ent_succ_of π c (k + p) s hstep, ← hi] at C2
  have C1' := Chain_shift π k p _ _ _ C1
  have C1'' := Chain_init_congr π (k + p) _ _ c.tape _ (fun x hx => hper x hx) C1'
  have hag := Chain_func π (k + p) _ _ _ _ C1'' C2
  have hd0 : (tr π c (s₀ + 1)).dir = Dir.R := hR.entry_dir hZ k s₀ (by omega) hs₀b
  have hd1 : (tr π c (s + 1)).dir = Dir.R := hR.entry_dir hZ (k + p) s hsT hstep
  have hp0 : P π c (s₀ + 1) = k := hs₀b.2
  have hp1 : P π c (s + 1) = k + p := hstep.2
  have hnever := selfsim_never_halts_p π (tr π c (s₀ + 1)) (tr π c (s + 1)) (s - s₀) p
    (by omega)
    (by have := hR.run_mid (s₀ + 1) (s - s₀) (by omega)
        rw [show s₀ + 1 + (s - s₀) = s + 1 by omega] at this; exact this)
    (by intro j hj cj hcj
        rw [hR.run_mid (s₀ + 1) j (by omega)] at hcj
        have : cj = tr π c (s₀ + 1 + j) := (Option.some.inj hcj).symm
        rw [this]
        show P π c (s₀ + 1) ≤ P π c (s₀ + 1 + j)
        rw [hp0]; exact hs₀d (s₀ + 1 + j) (by omega) (by omega))
    (by show P π c (s + 1) = P π c (s₀ + 1) + p; rw [hp0, hp1])
    (by rw [hd0, hd1])
    (by intro x hx
        have hx' : k + p ≤ x := by
          have : P π c (s₀ + 1) + p ≤ x := hx
          rw [hp0] at this; exact this
        rw [← hag x hx']
        rfl)
  exact hnever _ (hR.run_from (s₀ + 1) (by omega))

/-- **深さの上界（周期 p）**: ヘッドは k + p·(入場回数) より右へは行かない。 -/
theorem HaltRun.depth_bound_p (hZ : NoZ π) (hR : HaltRun π c T) (k : Int) (p : Nat)
    (hp : 1 ≤ p) (hper : ∀ x, k + p ≤ x → c.tape x = c.tape (x - p)) (h0 : c.pos < k) :
    ∀ t, t ≤ T → P π c t < k + ((Ent π c k T * p : Nat) : Int) := by
  have key : ∀ j m : Nat, m = j * p →
      Ent π c (k + m) T + j ≤ Ent π c k T ∨ Ent π c (k + m) T = 0 := by
    intro j
    induction j with
    | zero => intro m hm; rw [Nat.zero_mul] at hm; subst hm; left; simp
    | succ j ih =>
      intro m hm
      have hm' : m = j * p + p := by rw [hm, Nat.succ_mul]
      have ih' := ih (j * p) rfl
      generalize hq : j * p = q at ih' hm'
      subst hm'
      have hs := hR.depth_step_p hZ (k + q) p hp
        (fun x hx => hper x (by omega)) (by omega)
      have e : k + ((q + p : Nat) : Int) = k + q + p := by push_cast; omega
      rw [e]
      rcases hs with h | h
      · rcases ih' with h' | h'
        · left; omega
        · right; omega
      · right; exact h
  intro t ht
  have hz := key (Ent π c k T) (Ent π c k T * p) rfl
  generalize hM : Ent π c k T * p = M at hz ⊢
  refine Classical.byContradiction fun hc => ?_
  have hzero : Ent π c (k + (M : Int)) T = 0 := by rcases hz with h | h <;> omega
  have hz0 : P π c 0 < k + (M : Int) := by show c.pos < _; omega
  have := hR.stay_below hZ (k + (M : Int)) 0 t (Nat.zero_le _) ht hz0 (by
    have h1 := Ent_mono' π c (k + (M : Int)) ht
    rw [hzero] at h1
    have h2 : Ent π c (k + (M : Int)) 0 = 0 := rfl
    omega) t (Nat.zero_le _) (Nat.le_refl _)
  omega

/-- **半直線の中で停止するなら入場は 2·nsym + 1 回以下（初期記号が等しい版）**。
    `inside_halt_bound` の「[k,∞) は空白」を「停止セルと境界セル k の初期記号が等しい」へ
    弱めたもの。半直線の残りの中身には何も仮定しない。 -/
theorem HaltRun.inside_halt_bound_same (hZ : NoZ π) (hR : HaltRun π c T) {nsym : Nat}
    (hcl : Closed π nsym) (hinit : ∀ x, c.tape x < nsym) (k : Int)
    (h0 : c.pos < k) (hin : k ≤ P π c T) (hsame : c.tape (P π c T) = c.tape k) :
    Ent π c k T ≤ 2 * nsym + 1 := by
  have hval0 : QValid nsym (Dir.R, c.tape k) := ⟨by simp, hinit k⟩
  have hy := hR.clock hZ (P π c T) (by omega) (T + 1) T (by omega) (Nat.le_refl _) rfl
  rw [hsame] at hy
  have hundef : oorb (clk π) (Dir.R, c.tape k) (Vis π c (P π c T) T + 1) = none := by
    show (oorb (clk π) (Dir.R, c.tape k) (Vis π c (P π c T) T)).bind (clk π) = none
    rw [hy]
    show (π (tr π c T).dir ((tr π c T).tape (P π c T))).map _ = none
    have := hR.halt
    unfold step2 at this
    cases hr : π (tr π c T).dir ((tr π c T).tape (tr π c T).pos) with
    | none => rfl
    | some r => rw [hr] at this; exact absurd this (by simp)
  have hVk : Vis π c k T ≤ 2 * nsym := by
    refine Classical.byContradiction fun hbig => ?_
    have hbig' : 2 * nsym + 1 ≤ Vis π c k T := by omega
    obtain ⟨u₀, hu₀a, hu₀b⟩ : ∃ u, u < T ∧ P π c u = k := by
      refine Classical.byContradiction fun hn => ?_
      have := Vis_const π c k 0 T (fun u _ h2 he => hn ⟨u, by omega, he⟩)
      rw [Nat.zero_add] at this
      have : Vis π c k 0 = 0 := rfl
      omega
    obtain ⟨u, hua, hub, huc, hud⟩ := exists_last (fun u => P π c u = k) (T - 1 - u₀) u₀ hu₀b
    have huT : u < T := by omega
    have hVu : Vis π c k T = Vis π c k u + 1 := by
      have e : T = (u + 1) + (T - (u + 1)) := by omega
      rw [e, Vis_const π c k (u + 1) _ (fun w h1 h2 => hud w (by omega) (by omega)),
        Vis_succ_of π c k u huc]
    have hcu := hR.clock hZ k h0 (u + 1) u (by omega) (by omega) huc
    have hdefT : oorb (clk π) (Dir.R, c.tape k) (Vis π c k T) ≠ none := by
      rw [hVu]
      show (oorb (clk π) (Dir.R, c.tape k) (Vis π c k u)).bind (clk π) ≠ none
      rw [hcu]
      have hst := hR.step u huT
      unfold step2 at hst
      have hread : (tr π c u).tape (tr π c u).pos = (tr π c u).tape k := by
        show (tr π c u).tape (P π c u) = _; rw [huc]
      rw [hread] at hst
      show (π (tr π c u).dir ((tr π c u).tape k)).map _ ≠ none
      cases hr : π (tr π c u).dir ((tr π c u).tape k) with
      | none => rw [hr] at hst; exact absurd hst (by simp)
      | some r => simp
    have hdef : ∀ m, m ≤ 2 * nsym → oorb (clk π) (Dir.R, c.tape k) m ≠ none := by
      intro m hm hn
      have := oorb_none_mono (clk π) (Dir.R, c.tape k) m (Vis π c k T - m) hn
      rw [show m + (Vis π c k T - m) = Vis π c k T by omega] at this
      exact hdefT this
    have hcodes : ∀ i, i ≤ 2 * nsym →
        qcode ((oorb (clk π) (Dir.R, c.tape k) i).getD (Dir.R, c.tape k)) < 2 * nsym := by
      intro i hi
      cases hq : oorb (clk π) (Dir.R, c.tape k) i with
      | none => exact absurd hq (hdef i hi)
      | some q => exact qcode_lt (oorb_valid hZ hcl _ hval0 i q hq)
    obtain ⟨i, j, hij, hjN, hq⟩ := pigeon (2 * nsym)
      (fun i => qcode ((oorb (clk π) (Dir.R, c.tape k) i).getD (Dir.R, c.tape k))) hcodes
    have heq : oorb (clk π) (Dir.R, c.tape k) i = oorb (clk π) (Dir.R, c.tape k) j := by
      cases hqi : oorb (clk π) (Dir.R, c.tape k) i with
      | none => exact absurd hqi (hdef i (by omega))
      | some qi =>
        cases hqj : oorb (clk π) (Dir.R, c.tape k) j with
        | none => exact absurd hqj (hdef j hjN)
        | some qj =>
          simp only [hqi, hqj, Option.getD] at hq
          rw [qcode_inj (oorb_valid hZ hcl _ hval0 i qi hqi) (oorb_valid hZ hcl _ hval0 j qj hqj) hq]
    have htot := oorb_total_of_repeat (clk π) (Dir.R, c.tape k) i j hij heq
      (fun m hm => hdef m (by omega))
    exact htot _ hundef
  have h1 := Ent_le_Vis π c k T
  have h2 : Vis π c k (T + 1) ≤ Vis π c k T + 1 := by
    by_cases h : P π c T = k
    · rw [Vis_succ_of π c k T h]; omega
    · rw [Vis_succ_not π c k T h]; omega
  omega

/-- **合成**: [k,∞) の初期の中身が周期 p で、停止セルが k と同じ初期記号を持つなら、
    ヘッドは k + (2·nsym+1)·p より右へ行かない。位相の揃った境界 k を選べば、
    周期背景の半直線の中での停止が有限の窓に閉じ込められる。 -/
theorem HaltRun.inside_halt_depth_p (hZ : NoZ π) (hR : HaltRun π c T) {nsym : Nat}
    (hcl : Closed π nsym) (hinit : ∀ x, c.tape x < nsym) (k : Int) (p : Nat) (hp : 1 ≤ p)
    (hper : ∀ x, k + p ≤ x → c.tape x = c.tape (x - p)) (h0 : c.pos < k)
    (hin : k ≤ P π c T) (hsame : c.tape (P π c T) = c.tape k) :
    ∀ t, t ≤ T → P π c t < k + (((2 * nsym + 1) * p : Nat) : Int) := by
  intro t ht
  have hE := hR.inside_halt_bound_same hZ hcl hinit k h0 hin hsame
  have hD := hR.depth_bound_p hZ k p hp hper h0 t ht
  have hm : Ent π c k T * p ≤ (2 * nsym + 1) * p := Nat.mul_le_mul_right p hE
  generalize Ent π c k T * p = A at hD hm
  generalize (2 * nsym + 1) * p = B at hm ⊢
  omega

end Periodic

end URTM.TwoState
