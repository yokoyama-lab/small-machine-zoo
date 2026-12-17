/-
  2 状態 RTM の往復掃引（SWEEP）の深さ。**手書き**。研究台帳 P-urtm-10（2026-10-16）。

  `TSDDepth` の `depth_step`・`depth_bound` は**停止する実行**（`HaltRun`）についての定理で、
  証明の最後で「自己相似の逃走は停止しない」と矛盾させていた。ここではそれを
  **停止を仮定しない実行**（`AliveRun`: 時刻 T まで生きているだけ）に移し、矛盾の相手を
  「時刻 T にヘッドが k の左へ戻っている」に替える（`selfsim_stay`）。

  そのうえで、セル k の時計（`clock`）が可逆性から**純周期**になること（`oorb_back`）を使い、

    * `AliveRun.sweep_step` : ヘッドが k の左へ戻っている時刻 T では
        `Ent (k+1) T + Ent k T / (2·nsym) ≤ Ent k T`
      （境界を 1 つ奥へ進むごとに、入場回数は一定の割合 1/(2·nsym) 以上減る）
    * `AliveRun.sweep_depth` : さらに時刻 T までにヘッドが k + d に達していれば
        `2 ^ (d / (4·nsym)) ≤ Ent k T`
      （深さは入場回数の対数で抑えられる: d < 4·nsym·(log₂ m + 1)）

  を示す。docs/13 の T2 の言葉では、SWEEP の深さが入場回数 m について Θ(m) になる
  「線形型」（G = P）は**どの n でも起きない**。docs/13 §4.3 は n ≤ 4 の全数で 0 件を
  確かめていたが、一般には未解決（§7 の 4）だった。

  ⚠ ここに無いもの: docs/13 の T2（4 分類）そのものは紙のまま。ここで示したのは
  「戻ってきた時刻での深さの上界」で、T2 を経由しない（実行についての直接の主張）。
  下界（カウンタ型が実際に Θ(log m) まで潜ること）は T3（`TwoState.lean` の `ctr`）の側。
-/
import URTM.TSDClock

namespace URTM.TwoState

/-- 時刻 T まで生きている実行（停止は仮定しない）。 -/
structure AliveRun (π : Rule) (c : Conf2) (T : Nat) : Prop where
  alive : run2 π T c ≠ none

section ACopy
variable {π : Rule} {c : Conf2} {T : Nat}

/-! ## `HaltRun` の補題のうち停止を使わないものの写し（`dead` を使う 3 本は除いた） -/

theorem AliveRun.run (hR : AliveRun π c T) (t : Nat) (ht : t ≤ T) :
    run2 π t c = some (tr π c t) := by
  cases h : run2 π t c with
  | none => exact absurd (run2_none_mono π c t T h ht) hR.alive
  | some x => simp [tr, h]

theorem AliveRun.step (hR : AliveRun π c T) (t : Nat) (ht : t < T) :
    step2 π (tr π c t) = some (tr π c (t + 1)) := by
  have h1 := hR.run (t + 1) (by omega)
  rw [run2_succ_right, hR.run t (by omega)] at h1
  exact h1

theorem AliveRun.run_mid (hR : AliveRun π c T) (t n : Nat) (h : t + n ≤ T) :
    run2 π n (tr π c t) = some (tr π c (t + n)) := by
  have h1 := hR.run (t + n) h
  rw [run2_add, hR.run t (by omega)] at h1
  exact h1

theorem AliveRun.stepMove (hZ : NoZ π) (hR : AliveRun π c T) (t : Nat) (ht : t < T) :
    (P π c (t + 1) = P π c t + 1 ∧ (tr π c (t + 1)).dir = Dir.R) ∨
    (P π c (t + 1) = P π c t - 1 ∧ (tr π c (t + 1)).dir = Dir.L) :=
  step2_pos_dir π hZ (hR.step t ht)

theorem AliveRun.move1 (hZ : NoZ π) (hR : AliveRun π c T) (t : Nat) (ht : t < T) :
    P π c (t + 1) = P π c t + 1 ∨ P π c (t + 1) = P π c t - 1 := by
  rcases hR.stepMove hZ t ht with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

theorem AliveRun.tape_off (hR : AliveRun π c T) (t : Nat) (ht : t < T) (x : Int)
    (hx : x ≠ P π c t) : (tr π c (t + 1)).tape x = (tr π c t).tape x :=
  step2_tape_off π (hR.step t ht) x hx

/-- ヘッドが来ない間、そのセルは変わらない。 -/
theorem AliveRun.cell_frozen (hR : AliveRun π c T) (x : Int) :
    ∀ (t₁ n : Nat), t₁ + n ≤ T → (∀ u, t₁ ≤ u → u < t₁ + n → P π c u ≠ x) →
      (tr π c (t₁ + n)).tape x = (tr π c t₁).tape x := by
  intro t₁ n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro h hne
    have e : t₁ + (n + 1) = (t₁ + n) + 1 := by omega
    rw [e, hR.tape_off (t₁ + n) (by omega) x (fun he => hne (t₁ + n) (by omega) (by omega) he.symm)]
    exact ih (by omega) (fun u h1 h2 => hne u h1 (by omega))

/-- 半直線 [k,∞) の凍結: ヘッドが k 未満に居る間、k 以上は変わらない。 -/
theorem AliveRun.frozen_right (hR : AliveRun π c T) (k : Int) (t₁ t₂ : Nat) (h12 : t₁ ≤ t₂)
    (h2 : t₂ ≤ T) (hlt : ∀ u, t₁ ≤ u → u < t₂ → P π c u < k) :
    ∀ x, k ≤ x → (tr π c t₂).tape x = (tr π c t₁).tape x := by
  intro x hx
  have e : t₂ = t₁ + (t₂ - t₁) := by omega
  rw [e]
  exact hR.cell_frozen x t₁ (t₂ - t₁) (by omega)
    (fun u h1 h3 he => by have := hlt u h1 (by omega); omega)

theorem AliveRun.frozen_left (hR : AliveRun π c T) (k : Int) (t₁ t₂ : Nat) (h12 : t₁ ≤ t₂)
    (h2 : t₂ ≤ T) (hgt : ∀ u, t₁ ≤ u → u < t₂ → k < P π c u) :
    ∀ x, x ≤ k → (tr π c t₂).tape x = (tr π c t₁).tape x := by
  intro x hx
  have e : t₂ = t₁ + (t₂ - t₁) := by omega
  rw [e]
  exact hR.cell_frozen x t₁ (t₂ - t₁) (by omega)
    (fun u h1 h3 he => by have := hgt u h1 (by omega); omega)

/-- 位置が k 未満から k 以上へ上がるなら、途中で k-1 → k の 1 歩がある。 -/
theorem AliveRun.cross_up (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (t₁ t₂ : Nat)
    (h12 : t₁ < t₂) (h2 : t₂ ≤ T) (hlo : P π c t₁ < k) (hhi : k ≤ P π c t₂) :
    ∃ s, t₁ ≤ s ∧ s < t₂ ∧ P π c s = k - 1 ∧ P π c (s + 1) = k ∧
      ∀ u, t₁ ≤ u → u ≤ s → P π c u < k := by
  have e : t₂ = t₁ + (t₂ - t₁) := by omega
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ :=
    exists_first (fun u => k ≤ P π c u) (t₂ - t₁) t₁ (by rw [← e]; exact hhi)
  have hx0 : x ≠ t₁ := by intro h; rw [h] at hx3; omega
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  have hs : ¬ k ≤ P π c s := hx4 s (by omega) (by omega)
  rcases hR.move1 hZ s (by omega) with h | h
  · refine ⟨s, by omega, by omega, by omega, by omega, fun u h1 h2 => ?_⟩
    have := hx4 u h1 (by omega); omega
  · omega

/-- 位置が k 以上から k 未満へ下がるなら、途中で k → k-1 の 1 歩がある。 -/
theorem AliveRun.cross_down (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (t₁ t₂ : Nat)
    (h12 : t₁ < t₂) (h2 : t₂ ≤ T) (hhi : k ≤ P π c t₁) (hlo : P π c t₂ < k) :
    ∃ s, t₁ ≤ s ∧ s < t₂ ∧ P π c s = k ∧ P π c (s + 1) = k - 1 ∧
      ∀ u, t₁ ≤ u → u ≤ s → k ≤ P π c u := by
  have e : t₂ = t₁ + (t₂ - t₁) := by omega
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ :=
    exists_first (fun u => P π c u < k) (t₂ - t₁) t₁ (by rw [← e]; exact hlo)
  have hx0 : x ≠ t₁ := by intro h; rw [h] at hx3; omega
  obtain ⟨s, rfl⟩ : ∃ s, x = s + 1 := ⟨x - 1, by omega⟩
  have hs : ¬ P π c s < k := hx4 s (by omega) (by omega)
  rcases hR.move1 hZ s (by omega) with h | h
  · omega
  · refine ⟨s, by omega, by omega, by omega, by omega, fun u h1 h2 => ?_⟩
    have := hx4 u h1 (by omega); omega

/-- 入場回数が同じで、はじめ k 未満なら、ずっと k 未満。 -/
theorem AliveRun.stay_below (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (t₁ t₂ : Nat)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ T) (hlo : P π c t₁ < k)
    (hE : Ent π c k t₂ = Ent π c k t₁) : ∀ u, t₁ ≤ u → u ≤ t₂ → P π c u < k := by
  intro u h1 h3
  by_cases hu : P π c u < k
  · exact hu
  · have hne : t₁ ≠ u := by intro h; rw [h] at hlo; exact hu hlo
    obtain ⟨s, hs1, hs2, hs3, hs4, _⟩ :=
      hR.cross_up hZ k t₁ u (by omega) (by omega) hlo (by omega)
    have hs : EntStep π c k s := ⟨hs3, hs4⟩
    have hle1 := Ent_mono' π c k (show s + 1 ≤ t₂ by omega)
    have hle2 := Ent_mono' π c k (show t₁ ≤ s by omega)
    rw [Ent_succ_of π c k s hs] at hle1
    omega

/-- 入場の直後は向き R。 -/
theorem AliveRun.entry_dir (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (s : Nat) (hs : s < T)
    (h : EntStep π c k s) : (tr π c (s + 1)).dir = Dir.R := by
  rcases hR.stepMove hZ s hs with ⟨_, hd⟩ | ⟨hp, _⟩
  · exact hd
  · have := h.1; have := h.2; omega

/-- 最後の入場: ヘッドが k 以上に居るなら、直近の入場の 1 歩 s があり、
    そこから今までずっと k 以上で、入場回数は変わっていない。 -/
theorem AliveRun.last_entry (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (t : Nat)
    (ht : t ≤ T) (h0 : P π c 0 < k) (hk : k ≤ P π c t) :
    ∃ s, s < t ∧ EntStep π c k s ∧ Ent π c k (s + 1) = Ent π c k t ∧
      ∀ u, s < u → u ≤ t → k ≤ P π c u := by
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hk; omega
    · exact h
  obtain ⟨s0, _, hs0, hs1, hs2, _⟩ := hR.cross_up hZ k 0 t ht0 ht h0 hk
  obtain ⟨s, hsa, hsb, hsE, hsL⟩ :=
    exists_last (fun u => EntStep π c k u) (t - 1 - s0) s0 ⟨hs1, hs2⟩
  have hst : s < t := by omega
  refine ⟨s, hst, hsE, ?_, ?_⟩
  · have e : t = (s + 1) + (t - (s + 1)) := by omega
    rw [e, Ent_const π c k (s + 1) (t - (s + 1)) (fun u h1 h2 => hsL u (by omega) (by omega))]
  · intro u hu1 hu2
    by_cases hc : k ≤ P π c u
    · exact hc
    · exfalso
      -- 一度 k 未満へ下りたなら、t までにまた入場しているはず
      have hlo : P π c u < k := by omega
      have hne : u ≠ t := by intro h; rw [h] at hlo; omega
      obtain ⟨s', hs'1, hs'2, hs'3, hs'4, _⟩ :=
        hR.cross_up hZ k u t (by omega) ht hlo hk
      exact hsL s' (by omega) (by omega) ⟨hs'3, hs'4⟩

/-- 滞在を実行から切り出す。 -/
theorem AliveRun.soj_of (hR : AliveRun π c T) (k : Int) (e x : Nat) (hex : e ≤ x) (hx : x ≤ T)
    (hin : ∀ u, e ≤ u → u < x → k ≤ P π c u) (hout : P π c x < k) :
    Soj π k (tr π c e) (x - e) (tr π c x) := by
  refine ⟨?_, hout, ?_⟩
  · have := hR.run_mid e (x - e) (by omega)
    rw [show e + (x - e) = x by omega] at this; exact this
  · intro j hj cj hcj
    rw [hR.run_mid e j (by omega)] at hcj
    have : cj = tr π c (e + j) := (Option.some.inj hcj).symm
    rw [this]; exact hin (e + j) (by omega) (by omega)

/-- **補題 4.1（実行版）**。 -/
theorem AliveRun.entry_chain (hZ : NoZ π) (hR : AliveRun π c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) :
    ∀ (N s : Nat), s < N → s < T → EntStep π c k s →
      Chain π k (Ent π c k (s + 1) - 1) blankT (tr π c (s + 1)).tape := by
  intro N
  induction N with
  | zero => intro s hs; omega
  | succ N ih =>
    intro s hsN hsT hE
    have hEs : Ent π c k (s + 1) = Ent π c k s + 1 := Ent_succ_of π c k s hE
    rw [hEs, Nat.add_sub_cancel]
    have hPs : P π c s = k - 1 := hE.1
    by_cases hz : Ent π c k s = 0
    · -- 最初の入場: それまでずっと k 未満なので [k,∞) は空白のまま
      rw [hz]
      have hbelow := hR.stay_below hZ k 0 s (Nat.zero_le _) (by omega) h0
        (by rw [hz]; rfl)
      intro x hx
      have := hR.frozen_right k 0 (s + 1) (by omega) (by omega)
        (fun u _ hu => hbelow u (Nat.zero_le _) (by omega)) x hx
      rw [this]; exact hblank x hx
    · -- 直前の入場 s' を取り、そこからの滞在と退場後の凍結をつなぐ
      obtain ⟨s₁, hs₁a, hs₁b, hs₁c⟩ :=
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
      -- 退場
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

/-- セル x に来ない間、ヘッドは x の同じ側に留まる。 -/
theorem AliveRun.same_side (hZ : NoZ π) (hR : AliveRun π c T) (x : Int) :
    ∀ (t₁ n : Nat), t₁ + n ≤ T → (∀ u, t₁ ≤ u → u ≤ t₁ + n → P π c u ≠ x) →
      (P π c t₁ < x → P π c (t₁ + n) < x) ∧ (x < P π c t₁ → x < P π c (t₁ + n)) := by
  intro t₁ n
  induction n with
  | zero => intro _ _; exact ⟨id, id⟩
  | succ n ih =>
    intro h hne
    obtain ⟨ih1, ih2⟩ := ih (by omega) (fun u h1 h2 => hne u h1 (by omega))
    have hm := hR.move1 hZ (t₁ + n) (by omega)
    have hn1 := hne (t₁ + n + 1) (by omega) (by omega)
    have e : t₁ + (n + 1) = t₁ + n + 1 := by omega
    rw [e]
    constructor
    · intro hlt; have := ih1 hlt; omega
    · intro hgt; have := ih2 hgt; omega

/-- **セルの時計**。 -/
theorem AliveRun.clock (hZ : NoZ π) (hR : AliveRun π c T) (x : Int) (hx : c.pos < x) :
    ∀ (N t : Nat), t < N → t ≤ T → P π c t = x →
      oorb (clk π) (Dir.R, c.tape x) (Vis π c x t) = some ((tr π c t).dir, (tr π c t).tape x) := by
  intro N
  induction N with
  | zero => intro t ht; omega
  | succ N ih =>
    intro t htN htT hPt
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at hPt; exact absurd hPt (by show c.pos ≠ x; omega)
      · exact h
    by_cases hv : Vis π c x t = 0
    · -- 最初の訪問: 左から来る。セルはまだ触られていない
      rw [hv]
      have hnv : ∀ u, u < t → P π c u ≠ x := by
        intro u hu he
        have := Vis_mono π c x (u + 1) (t - (u + 1))
        rw [show u + 1 + (t - (u + 1)) = t by omega, Vis_succ_of π c x u he] at this
        omega
      have hside := (hR.same_side hZ x 0 (t - 1) (by omega)
        (fun u _ h2 => hnv u (by omega))).1 (by show c.pos < x; exact hx)
      rw [show 0 + (t - 1) = t - 1 by omega] at hside
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [show t' + 1 - 1 = t' by omega] at hside
      rcases hR.stepMove hZ t' (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
      · have htape := hR.cell_frozen x 0 (t' + 1) (by omega) (fun u _ h2 => hnv u (by omega))
        rw [Nat.zero_add] at htape
        rw [hd, htape]; rfl
      · omega
    · -- 直前の訪問 t'
      obtain ⟨u₀, hu₀a, hu₀b, hu₀c⟩ : ∃ u, u < t ∧ P π c u = x ∧ True := by
        refine Classical.byContradiction fun hn => hv ?_
        have := Vis_const π c x 0 t (fun u _ h2 he => hn ⟨u, by omega, he, trivial⟩)
        rw [Nat.zero_add] at this; rw [this]; rfl
      obtain ⟨t', ht'a, ht'b, ht'c, ht'd⟩ :=
        exists_last (fun u => P π c u = x) (t - 1 - u₀) u₀ hu₀b
      have ht't : t' < t := by omega
      have hnv : ∀ u, t' < u → u < t → P π c u ≠ x := fun u h1 h2 => ht'd u h1 (by omega)
      have IH := ih t' (by omega) (by omega) ht'c
      have hVis : Vis π c x t = Vis π c x t' + 1 := by
        have e : t = (t' + 1) + (t - (t' + 1)) := by omega
        rw [e, Vis_const π c x (t' + 1) _ (fun u h1 h2 => hnv u (by omega) (by omega)),
          Vis_succ_of π c x t' ht'c]
      rw [hVis]
      show (oorb (clk π) (Dir.R, c.tape x) (Vis π c x t')).bind (clk π) = _
      rw [IH]
      -- 1 歩目の中身
      have hst := hR.step t' (by omega)
      obtain ⟨v, d', hr, htp, hps, hdr⟩ := step2_some π hst
      have hread : (tr π c t').tape (tr π c t').pos = (tr π c t').tape x := by
        show (tr π c t').tape (P π c t') = _; rw [ht'c]
      rw [hread] at hr
      have hne1 : t' + 1 ≠ t := by
        intro h
        have := hR.move1 hZ t' (by omega)
        rw [h] at this; omega
      have htape : (tr π c t).tape x = v := by
        have e : t = (t' + 1) + (t - (t' + 1)) := by omega
        rw [e, hR.cell_frozen x (t' + 1) (t - (t' + 1)) (by omega)
          (fun u h1 h2 => hnv u (by omega) (by omega)), htp]
        show write (tr π c t').tape (tr π c t').pos v x = v
        rw [show (tr π c t').pos = x from ht'c]; exact write_at _ _ _
      have hz := hZ _ _ _ _ hr
      show (clk π ((tr π c t').dir, (tr π c t').tape x)) = _
      simp only [clk, hr, Option.map]
      rw [htape]
      -- 戻ってくる向き
      have hside := hR.same_side hZ x (t' + 1) (t - 1 - (t' + 1)) (by omega)
        (fun u h1 h2 => hnv u (by omega) (by omega))
      rw [show t' + 1 + (t - 1 - (t' + 1)) = t - 1 by omega] at hside
      obtain ⟨tm, htm⟩ : ∃ tm, t = tm + 1 := ⟨t - 1, by omega⟩
      rw [htm, show tm + 1 - 1 = tm by omega] at hside
      rw [htm] at hPt ⊢
      cases d' with
      | Z => exact absurd rfl hz
      | R =>
        have hp1 : P π c (t' + 1) = x + 1 := by show (tr π c (t' + 1)).pos = _; rw [hps, ← ht'c]; rfl
        have := hside.2 (by omega)
        rcases hR.stepMove hZ tm (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
        · omega
        · rw [hd]; rfl
      | L =>
        have hp1 : P π c (t' + 1) = x - 1 := by show (tr π c (t' + 1)).pos = _; rw [hps, ← ht'c]; rfl
        have := hside.1 (by omega)
        rcases hR.stepMove hZ tm (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
        · rw [hd]; rfl
        · omega


end ACopy

/-! ## 自己相似の配置からの実行は出発点より左へ出ない -/

theorem selfsim_stay (π : Rule) (c c' : Conf2) (Δ : Nat) (hΔ : 1 ≤ Δ)
    (hrun : run2 π Δ c = some c')
    (hstay : ∀ j, j < Δ → ∀ cj, run2 π j c = some cj → c.pos ≤ cj.pos)
    (hpos : c'.pos = c.pos + 1) (hdir : c'.dir = c.dir)
    (htape : ∀ x, c.pos + 1 ≤ x → c'.tape x = c.tape (x - 1)) :
    ∀ n cn, run2 π n c = some cn → c.pos ≤ cn.pos := by
  intro n cn hn
  obtain ⟨cq, hcq, hag⟩ := selfsim_iter π c c' Δ hrun hstay hpos hdir htape (n / Δ)
  have hdiv : n / Δ * Δ + n % Δ = n := by
    have := Nat.div_add_mod n Δ
    rw [Nat.mul_comm] at this; exact this
  have hr : n % Δ < Δ := Nat.mod_lt n (by omega)
  obtain ⟨cr, hcr⟩ : ∃ cr, run2 π (n % Δ) c = some cr := by
    cases h : run2 π (n % Δ) c with
    | none =>
      have := run2_none_mono π c _ Δ h (by omega)
      rw [hrun] at this; exact absurd this (by simp)
    | some x => exact ⟨x, rfl⟩
  have hstay' : ∀ i, i < n % Δ → ∀ ci, run2 π i (shiftC c ((n / Δ : Nat) : Int)) = some ci →
      c.pos + ((n / Δ : Nat) : Int) ≤ ci.pos := by
    intro i hi ci hci
    rw [run2_shift] at hci
    cases hr2 : run2 π i c with
    | none => rw [hr2] at hci; exact absurd hci (by simp)
    | some x =>
      rw [hr2] at hci
      have hx := hstay i (by omega) x hr2
      have : ci = shiftC x ((n / Δ : Nat) : Int) := (Option.some.inj hci).symm
      rw [this]; show c.pos + ((n / Δ : Nat) : Int) ≤ x.pos + ((n / Δ : Nat) : Int); omega
  have e : run2 π n c = run2 π (n % Δ) cq := by
    have h := run2_add π (n / Δ * Δ) (n % Δ) c
    rw [hdiv, hcq] at h; exact h
  rcases run_local_right π (n % Δ) (shiftC c ((n / Δ : Nat) : Int)) cq hag.symm hstay' with
    ⟨h1, _⟩ | ⟨d₁, d₂, h1, h2, hag2⟩
  · rw [run2_shift, hcr] at h1; exact absurd h1 (by simp)
  · rw [e, h2] at hn
    have hd2 : d₂ = cn := Option.some.inj hn
    rw [run2_shift, hcr] at h1
    have hd1 : d₁ = shiftC cr ((n / Δ : Nat) : Int) := (Option.some.inj h1).symm
    have hp : d₁.pos = d₂.pos := hag2.2.1
    rw [← hd2, ← hp, hd1]
    have := hstay (n % Δ) hr cr hcr
    have hq : (0 : Int) ≤ ((n / Δ : Nat) : Int) := by exact_mod_cast Nat.zero_le _
    show c.pos ≤ cr.pos + ((n / Δ : Nat) : Int)
    omega

section ADepth
variable {π : Rule} {c : Conf2} {T : Nat}

/-- **深さの 1 段（停止を仮定しない版）**: 時刻 T にヘッドが k の左に居れば、
    [k+1,∞) への入場は [k,∞) への入場より真に少ない（0 でなければ）。 -/
theorem AliveRun.depth_step (hZ : NoZ π) (hR : AliveRun π c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k) :
    Ent π c (k + 1) T < Ent π c k T ∨ Ent π c (k + 1) T = 0 := by
  by_cases hc : Ent π c (k + 1) T = 0
  · exact Or.inr hc
  left
  apply Nat.lt_of_not_le
  intro hge
  -- [k,∞) に一度は入っている
  have hEk : 0 < Ent π c k T := by
    obtain ⟨s, hs1', hs2, hs3⟩ := Ent_grow π c (k + 1) 0 T (Nat.zero_le _)
      (by show 0 < Ent π c (k + 1) T; omega)
    have hPs : P π c s = k := by have := hs3.1; omega
    obtain ⟨s₂, _, _, h3, h4, _⟩ :=
      hR.cross_up hZ k 0 s (by
        rcases Nat.eq_zero_or_pos s with h | h
        · rw [h] at hPs; exact absurd hPs (by show c.pos ≠ k; omega)
        · exact h) (by omega) h0 (by omega)
    have := Ent_mono' π c k (show s₂ + 1 ≤ T by omega)
    rw [Ent_succ_of π c k s₂ ⟨h3, h4⟩] at this; omega
  -- 最初の [k,∞) 入場
  obtain ⟨s₁, hs₁a, hs₁b, hs₁⟩ := Ent_grow π c k 0 T (Nat.zero_le _) hEk
  obtain ⟨e₁, he₁a, he₁b, he₁c, he₁d⟩ :=
    exists_first (fun u => EntStep π c k u) s₁ 0 (by simpa using hs₁)
  have hbel : ∀ u, u ≤ e₁ → P π c u < k := by
    have := hR.stay_below hZ k 0 e₁ (Nat.zero_le _) (by omega) h0 (by
      have e : e₁ = 0 + e₁ := by omega
      rw [e, Ent_const π c k 0 e₁ (fun u h1 h2 => he₁d u h1 (by omega))])
    exact fun u hu => this u (Nat.zero_le _) hu
  have hQ1 : Ent π c (k + 1) (e₁ + 1) < Ent π c k (e₁ + 1) := by
    rw [Ent_succ_of π c k e₁ he₁c]
    have : Ent π c (k + 1) (e₁ + 1) = 0 := by
      have e : e₁ + 1 = 0 + (e₁ + 1) := by omega
      rw [e, Ent_const π c (k + 1) 0 (e₁ + 1) (fun u h1 h2 hs => by
        have := hbel u (by omega); have := hs.1; omega)]
      rfl
    omega
  -- 最初に追いつく時刻
  have hle : e₁ + 1 ≤ T := by omega
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
    exists_first (fun u => Ent π c k u ≤ Ent π c (k + 1) u) (T - (e₁ + 1)) (e₁ + 1)
      (by rw [show e₁ + 1 + (T - (e₁ + 1)) = T by omega]; exact hge)
  have ht0 : t ≠ e₁ + 1 := by intro h; rw [h] at ht3; omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hprev : ¬ (Ent π c k s ≤ Ent π c (k + 1) s) := ht4 s (by omega) (by omega)
  have hsT : s < T := by omega
  have hA := Ent_succ_le π c k s
  have hB := Ent_succ_le π c (k + 1) s
  have hmk := Ent_mono π c k s 1
  have hmk1 := Ent_mono π c (k + 1) s 1
  have hstep : EntStep π c (k + 1) s := by
    refine Classical.byContradiction fun hn => ?_
    rw [Ent_succ_not π c (k + 1) s hn] at ht3; omega
  have hnotk : ¬ EntStep π c k s := by
    intro h; have := h.1; have := hstep.1; omega
  rw [Ent_succ_not π c k s hnotk, Ent_succ_of π c (k + 1) s hstep] at ht3
  have hi : Ent π c k s = Ent π c (k + 1) s + 1 := by omega
  -- s で位置 k。直近の [k,∞) 入場 s₀
  have hPs : P π c s = k := by have := hstep.1; omega
  obtain ⟨s₀, hs₀a, hs₀b, hs₀c, hs₀d⟩ := hR.last_entry hZ k s (by omega) h0 (by omega)
  have C1 := hR.entry_chain hZ k hblank h0 (s₀ + 1) s₀ (by omega) (by omega) hs₀b
  have C2 := hR.entry_chain hZ (k + 1) (fun x hx => hblank x (by omega)) (by omega)
    (s + 1) s (by omega) hsT hstep
  rw [hs₀c] at C1
  rw [Ent_succ_of π c (k + 1) s hstep, ← hi] at C2
  have C1' := Chain_shift π k 1 _ _ _ C1
  have hag := Chain_func π (k + 1) _ _ _ _ C1' C2
  -- 自己相似の逃走補題
  have hd0 : (tr π c (s₀ + 1)).dir = Dir.R := hR.entry_dir hZ k s₀ (by omega) hs₀b
  have hd1 : (tr π c (s + 1)).dir = Dir.R := hR.entry_dir hZ (k + 1) s hsT hstep
  have hp0 : P π c (s₀ + 1) = k := hs₀b.2
  have hp1 : P π c (s + 1) = k + 1 := hstep.2
  have hnever := selfsim_stay π (tr π c (s₀ + 1)) (tr π c (s + 1)) (s - s₀)
    (by omega)
    (by have := hR.run_mid (s₀ + 1) (s - s₀) (by omega)
        rw [show s₀ + 1 + (s - s₀) = s + 1 by omega] at this; exact this)
    (by intro j hj cj hcj
        rw [hR.run_mid (s₀ + 1) j (by omega)] at hcj
        have : cj = tr π c (s₀ + 1 + j) := (Option.some.inj hcj).symm
        rw [this]
        show P π c (s₀ + 1) ≤ P π c (s₀ + 1 + j)
        rw [hp0]; exact hs₀d (s₀ + 1 + j) (by omega) (by omega))
    (by show P π c (s + 1) = P π c (s₀ + 1) + 1; rw [hp0, hp1])
    (by rw [hd0, hd1])
    (by intro x hx
        have hx' : k + 1 ≤ x := by
          have : P π c (s₀ + 1) + 1 ≤ x := hx
          rw [hp0] at this; exact this
        rw [← hag x hx']
        rfl)
  have hfin := hnever (T - (s₀ + 1)) (tr π c T)
    (by have := hR.run_mid (s₀ + 1) (T - (s₀ + 1)) (by omega)
        rw [show s₀ + 1 + (T - (s₀ + 1)) = T by omega] at this; exact this)
  have : P π c (s₀ + 1) ≤ P π c T := hfin
  rw [hp0] at this; omega

end ADepth

/-! ## 数え上げ: 入場の差 ＝ セル k の時計の重みの和 -/

/-- 向きの重み（R が +1、L が −1）。 -/
def wDir : Dir → Int
  | Dir.R => 1
  | Dir.L => -1
  | Dir.Z => 0

/-- 時計の状態の重み。 -/
def wq : Option (Dir × Nat) → Int
  | some q => wDir q.1
  | none => 0

/-- 時計の軌道の最初の N 項の重みの和。 -/
def wsum (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) : Nat → Int
  | 0 => 0
  | N + 1 => wsum G q₀ N + wq (oorb G q₀ N)

/-- 右から k へ戻る 1 歩（位置 k+1 → k）。 -/
def RetStep (π : Rule) (c : Conf2) (k : Int) (t : Nat) : Prop :=
  P π c t = k + 1 ∧ P π c (t + 1) = k

instance (π : Rule) (c : Conf2) (k : Int) (t : Nat) : Decidable (RetStep π c k t) := by
  unfold RetStep; infer_instance

/-- 時刻 t までの k への戻りの回数。 -/
def Ret (π : Rule) (c : Conf2) (k : Int) : Nat → Nat
  | 0 => 0
  | t + 1 => Ret π c k t + if RetStep π c k t then 1 else 0

/-- 時刻 t より前のセル k の訪問の、到着した向きの重みの和。 -/
def Wv (π : Rule) (c : Conf2) (k : Int) : Nat → Int
  | 0 => 0
  | t + 1 => Wv π c k t + if P π c t = k then wDir (tr π c t).dir else 0

section Count
variable {π : Rule} {c : Conf2} {T : Nat}

theorem AliveRun.Wv_Ent_Ret (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k) :
    ∀ t, t ≤ T → Wv π c k (t + 1) = (Ent π c k t : Int) - (Ret π c k t : Int) := by
  intro t
  induction t with
  | zero =>
    intro _
    have : ¬ P π c 0 = k := by show ¬ c.pos = k; omega
    simp [Wv, Ent, Ret, this]
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have e1 : Wv π c k (t + 1 + 1) = Wv π c k (t + 1)
        + (if P π c (t + 1) = k then wDir (tr π c (t + 1)).dir else 0) := rfl
    have e2 : Ent π c k (t + 1) = Ent π c k t + (if EntStep π c k t then 1 else 0) := rfl
    have e3 : Ret π c k (t + 1) = Ret π c k t + (if RetStep π c k t then 1 else 0) := rfl
    rw [e1, e2, e3, IH]
    rcases hR.stepMove hZ t (by omega) with ⟨hp, hd⟩ | ⟨hp, hd⟩
    · rw [hd]
      have hnr : ¬ RetStep π c k t := fun h => by have := h.1; have := h.2; omega
      rw [if_neg hnr]
      by_cases hk : P π c (t + 1) = k
      · have he : EntStep π c k t := ⟨by omega, hk⟩
        rw [if_pos hk, if_pos he]; simp [wDir]; omega
      · have he : ¬ EntStep π c k t := fun h => hk h.2
        rw [if_neg hk, if_neg he]; simp
    · rw [hd]
      have hne : ¬ EntStep π c k t := fun h => by have := h.1; have := h.2; omega
      rw [if_neg hne]
      by_cases hk : P π c (t + 1) = k
      · have he : RetStep π c k t := ⟨by omega, hk⟩
        rw [if_pos hk, if_pos he]; simp [wDir]; omega
      · have he : ¬ RetStep π c k t := fun h => hk h.2
        rw [if_neg hk, if_neg he]; simp

theorem AliveRun.Ent_succ_Ret (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k) :
    ∀ t, t ≤ T → (Ent π c (k + 1) t : Int)
      = (Ret π c k t : Int) + (if k + 1 ≤ P π c t then 1 else 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    have : ¬ k + 1 ≤ P π c 0 := by show ¬ k + 1 ≤ c.pos; omega
    simp [Ent, Ret, this]
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have e2 : Ent π c (k + 1) (t + 1) = Ent π c (k + 1) t
        + (if EntStep π c (k + 1) t then 1 else 0) := rfl
    have e3 : Ret π c k (t + 1) = Ret π c k t + (if RetStep π c k t then 1 else 0) := rfl
    rw [e2, e3]
    push_cast
    rcases hR.move1 hZ t (by omega) with hp | hp
    · have hnr : ¬ RetStep π c k t := fun h => by have := h.1; have := h.2; omega
      rw [if_neg hnr]
      by_cases hk : P π c t = k
      · have he : EntStep π c (k + 1) t := ⟨by omega, by omega⟩
        have h1 : ¬ k + 1 ≤ P π c t := by omega
        have h2 : k + 1 ≤ P π c (t + 1) := by omega
        rw [if_pos he, if_neg h1] at *
        rw [if_pos h2]
        omega
      · have he : ¬ EntStep π c (k + 1) t := fun h => by have := h.1; omega
        rw [if_neg he]
        by_cases h1 : k + 1 ≤ P π c t
        · have h2 : k + 1 ≤ P π c (t + 1) := by omega
          rw [if_pos h1] at IH; rw [if_pos h2]; omega
        · have h2 : ¬ k + 1 ≤ P π c (t + 1) := by omega
          rw [if_neg h1] at IH; rw [if_neg h2]; omega
    · have hne : ¬ EntStep π c (k + 1) t := fun h => by have := h.1; have := h.2; omega
      rw [if_neg hne]
      by_cases hk : P π c t = k + 1
      · have he : RetStep π c k t := ⟨hk, by omega⟩
        have h1 : k + 1 ≤ P π c t := by omega
        have h2 : ¬ k + 1 ≤ P π c (t + 1) := by omega
        rw [if_pos h1] at IH; rw [if_pos he, if_neg h2]; omega
      · have he : ¬ RetStep π c k t := fun h => hk h.1
        rw [if_neg he]
        by_cases h1 : k + 1 ≤ P π c t
        · have h2 : k + 1 ≤ P π c (t + 1) := by omega
          rw [if_pos h1] at IH; rw [if_pos h2]; omega
        · have h2 : ¬ k + 1 ≤ P π c (t + 1) := by omega
          rw [if_neg h1] at IH; rw [if_neg h2]; omega

theorem AliveRun.Wv_wsum (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (hk0 : c.tape k = 0) :
    ∀ t, t ≤ T + 1 → Wv π c k t = wsum (clk π) (Dir.R, 0) (Vis π c k t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have IH := ih (by omega)
    have e1 : Wv π c k (t + 1) = Wv π c k t
        + (if P π c t = k then wDir (tr π c t).dir else 0) := rfl
    rw [e1, IH]
    by_cases hk : P π c t = k
    · rw [if_pos hk, Vis_succ_of π c k t hk]
      have hcl := hR.clock hZ k h0 (t + 1) t (by omega) (by omega) hk
      rw [hk0] at hcl
      show _ = wsum (clk π) (Dir.R, 0) (Vis π c k t) + wq (oorb (clk π) (Dir.R, 0) (Vis π c k t))
      rw [hcl]; rfl
    · rw [if_neg hk, Vis_succ_not π c k t hk]; simp

/-- **入場の差 ＝ 時計の重みの和**（ヘッドが k の左に居る時刻で）。 -/
theorem AliveRun.Ent_diff (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (hk0 : c.tape k = 0) (t : Nat) (ht : t ≤ T) (hlt : P π c t < k) :
    (Ent π c k t : Int) - (Ent π c (k + 1) t : Int)
      = wsum (clk π) (Dir.R, 0) (Vis π c k t) := by
  have g1 := hR.Wv_Ent_Ret hZ k h0 t ht
  have g3 := hR.Ent_succ_Ret hZ k h0 t ht
  have h1 : ¬ k + 1 ≤ P π c t := by omega
  rw [if_neg h1] at g3
  have hne : ¬ P π c t = k := by omega
  have e1 : Wv π c k (t + 1) = Wv π c k t := by
    show Wv π c k t + (if P π c t = k then wDir (tr π c t).dir else 0) = _
    rw [if_neg hne]; simp
  have g2 := hR.Wv_wsum hZ k h0 hk0 t (by omega)
  rw [e1, g2] at g1
  rw [g1, g3]; omega

/-- 生きている実行の手前も生きている。 -/
theorem AliveRun.prefix (hR : AliveRun π c T) (t : Nat) (ht : t ≤ T) : AliveRun π c t :=
  ⟨by rw [hR.run t ht]; simp⟩

/-- セル k を一度でも訪れていれば、[k,∞) へ一度は入場している。 -/
theorem AliveRun.Ent_pos_of_Vis (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (t : Nat) (ht : t ≤ T) (hv : 1 ≤ Vis π c k t) : 1 ≤ Ent π c k t := by
  obtain ⟨u, hu1, hu2⟩ : ∃ u, u < t ∧ P π c u = k := by
    refine Classical.byContradiction fun hn => ?_
    have := Vis_const π c k 0 t (fun u _ h2 he => hn ⟨u, by omega, he⟩)
    rw [Nat.zero_add] at this
    have h00 : Vis π c k 0 = 0 := rfl
    omega
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu2; exact absurd hu2 (by show c.pos ≠ k; omega)
    · exact h
  obtain ⟨s, _, hs2, hs3, hs4, _⟩ :=
    hR.cross_up hZ k 0 u hu0 (by omega) (by show c.pos < k; exact h0) (by omega)
  have h1 := Ent_mono' π c k (show s + 1 ≤ t by omega)
  rw [Ent_succ_of π c k s ⟨hs3, hs4⟩] at h1
  omega

/-- **戻った時刻では重みの和は正**（`depth_step` の言い換え）。 -/
theorem AliveRun.wsum_pos (hZ : NoZ π) (hR : AliveRun π c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k)
    (t : Nat) (ht : t ≤ T) (hlt : P π c t < k) (hv : 1 ≤ Vis π c k t) :
    1 ≤ wsum (clk π) (Dir.R, 0) (Vis π c k t) := by
  have hR' := hR.prefix t ht
  have hd := hR'.depth_step hZ k hblank h0 hlt
  have hE := hR.Ent_pos_of_Vis hZ k h0 t ht hv
  rw [← hR.Ent_diff hZ k h0 (hblank k (Int.le_refl _)) t ht hlt]
  rcases hd with h | h <;> omega

end Count

/-! ## セルの時計は可逆性から純周期 -/

theorem flipD_inj {d e : Dir} (h : flipD d = flipD e) : d = e := by
  cases d <;> cases e <;> first | rfl | (simp [flipD] at h)

/-- **時計の 1 歩は単射**（Morita Def. 5.4 の可逆性 `Rev` から）。 -/
theorem clk_inj {π : Rule} (hrev : Rev π) {a a' b : Dir × Nat}
    (h1 : clk π a = some b) (h2 : clk π a' = some b) : a = a' := by
  obtain ⟨d, s⟩ := a
  obtain ⟨d', s'⟩ := a'
  change (π d s).map (fun r => (flipD r.2, r.1)) = some b at h1
  change (π d' s').map (fun r => (flipD r.2, r.1)) = some b at h2
  cases hr1 : π d s with
  | none => rw [hr1] at h1; exact absurd h1 (by simp)
  | some r1 =>
    cases hr2 : π d' s' with
    | none => rw [hr2] at h2; exact absurd h2 (by simp)
    | some r2 =>
      rw [hr1] at h1
      rw [hr2] at h2
      obtain ⟨v1, e1⟩ := r1
      obtain ⟨v2, e2⟩ := r2
      have k1 : (flipD e1, v1) = b := Option.some.inj h1
      have k2 : (flipD e2, v2) = b := Option.some.inj h2
      rw [← k2] at k1
      have hv : v1 = v2 := (Prod.mk.inj k1).2
      have he : e1 = e2 := flipD_inj (Prod.mk.inj k1).1
      subst hv
      subst he
      obtain ⟨hd, hs⟩ := hrev d s d' s' v1 e1 hr1 hr2
      subst hd
      subst hs
      rfl

/-- **単射な部分写像の軌道は純周期**: 重複したら出発点に戻る。 -/
theorem oorb_back {α : Type} {G : α → Option α}
    (hinj : ∀ a a' b, G a = some b → G a' = some b → a = a') (a : α) :
    ∀ i j, i < j → oorb G a i = oorb G a j → oorb G a j ≠ none →
      oorb G a 0 = oorb G a (j - i) := by
  intro i
  induction i with
  | zero => intro j _ h _; rw [Nat.sub_zero]; exact h
  | succ i ih =>
    intro j hij heq hne
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases hi : oorb G a i with
    | none =>
      exfalso; apply hne; rw [← heq]; show (oorb G a i).bind G = none; rw [hi]; rfl
    | some x =>
      cases hj : oorb G a j' with
      | none =>
        exfalso; apply hne; show (oorb G a j').bind G = none; rw [hj]; rfl
      | some y =>
        have hx : oorb G a (i + 1) = G x := by show (oorb G a i).bind G = _; rw [hi]; rfl
        have hy : oorb G a (j' + 1) = G y := by show (oorb G a j').bind G = _; rw [hj]; rfl
        cases hb : G y with
        | none => exfalso; apply hne; rw [hy, hb]
        | some b =>
          have hxb : G x = some b := by rw [← hx, heq, hy, hb]
          have hxy := hinj x y b hxb hb
          have := ih j' (by omega) (by rw [hi, hj, hxy]) (by rw [hj]; simp)
          rw [this, show j' + 1 - (i + 1) = j' - i by omega]

/-- 周期 p で出発点に戻るなら、軌道は 0 から周期 p。 -/
theorem oorb_per {α : Type} (G : α → Option α) (a : α) (p : Nat) (hp : oorb G a p = some a) :
    ∀ m r, oorb G a (m * p + r) = oorb G a r := by
  have hsh := oorb_shift_eq G a 0 p (by rw [hp]; rfl)
  intro m
  induction m with
  | zero => intro r; rw [Nat.zero_mul, Nat.zero_add]
  | succ m ih =>
    intro r
    rw [show (m + 1) * p + r = p + (m * p + r) by rw [Nat.add_mul, Nat.one_mul]; omega,
      ← hsh, Nat.zero_add, ih]

theorem wsum_shift (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (p : Nat)
    (hp : oorb G q₀ p = some q₀) :
    ∀ b, wsum G q₀ (p + b) = wsum G q₀ p + wsum G q₀ b := by
  have hsh := oorb_shift_eq G q₀ 0 p (by rw [hp]; rfl)
  have hsh' : ∀ r, oorb G q₀ (p + r) = oorb G q₀ r := fun r => by rw [← hsh r, Nat.zero_add]
  intro b
  induction b with
  | zero => show wsum G q₀ p = wsum G q₀ p + 0; omega
  | succ b ih =>
    show wsum G q₀ (p + b) + wq (oorb G q₀ (p + b))
      = wsum G q₀ p + (wsum G q₀ b + wq (oorb G q₀ b))
    rw [ih, hsh' b]; omega

/-- 1 周期の重みが 1 以上なら、m 周期で m 以上積み上がる。 -/
theorem wsum_ge_mul (G : Dir × Nat → Option (Dir × Nat)) (q₀ : Dir × Nat) (p : Nat)
    (hp : oorb G q₀ p = some q₀) (hw : 1 ≤ wsum G q₀ p) :
    ∀ (m s : Nat), (m : Int) + wsum G q₀ s ≤ wsum G q₀ (m * p + s) := by
  intro m
  induction m with
  | zero => intro s; rw [Nat.zero_mul, Nat.zero_add]; push_cast; omega
  | succ m ih =>
    intro s
    rw [show (m + 1) * p + s = p + (m * p + s) by rw [Nat.add_mul, Nat.one_mul]; omega,
      wsum_shift G q₀ p hp]
    have := ih s
    push_cast; omega

/-- **周期の存在**: 時計の軌道が 2·nsym 歩まで定義されていれば、2·nsym 以下の周期で
    出発点 (R, 空白) に戻る。 -/
theorem clock_period {π : Rule} (hZ : NoZ π) (hrev : Rev π) {nsym : Nat} (hcl : Closed π nsym)
    (hpos : 0 < nsym) (hdef : ∀ m, m ≤ 2 * nsym → oorb (clk π) (Dir.R, 0) m ≠ none) :
    ∃ p, 1 ≤ p ∧ p ≤ 2 * nsym ∧ oorb (clk π) (Dir.R, 0) p = some (Dir.R, 0) := by
  have hval0 : QValid nsym (Dir.R, 0) := ⟨by simp, hpos⟩
  have hcodes : ∀ i, i ≤ 2 * nsym →
      qcode ((oorb (clk π) (Dir.R, 0) i).getD (Dir.R, 0)) < 2 * nsym := by
    intro i hi
    cases hq : oorb (clk π) (Dir.R, 0) i with
    | none => exact absurd hq (hdef i hi)
    | some q => exact qcode_lt (oorb_valid hZ hcl _ hval0 i q hq)
  obtain ⟨i, j, hij, hjN, hq⟩ := pigeon (2 * nsym)
    (fun i => qcode ((oorb (clk π) (Dir.R, 0) i).getD (Dir.R, 0))) hcodes
  have heq : oorb (clk π) (Dir.R, 0) i = oorb (clk π) (Dir.R, 0) j := by
    cases hqi : oorb (clk π) (Dir.R, 0) i with
    | none => exact absurd hqi (hdef i (by omega))
    | some qi =>
      cases hqj : oorb (clk π) (Dir.R, 0) j with
      | none => exact absurd hqj (hdef j hjN)
      | some qj =>
        simp only [hqi, hqj, Option.getD] at hq
        rw [qcode_inj (oorb_valid hZ hcl _ hval0 i qi hqi) (oorb_valid hZ hcl _ hval0 j qj hqj) hq]
  have hb := oorb_back (fun a a' b h1 h2 => clk_inj hrev h1 h2) (Dir.R, 0) i j hij heq (hdef j hjN)
  exact ⟨j - i, by omega, by omega, hb.symm⟩

section Sweep
variable {π : Rule} {c : Conf2} {T : Nat}

/-- 時刻 T にヘッドが k の左に居れば、セル k の次の訪問は左から（時計の向きは R）。 -/
theorem AliveRun.clock_next (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (hk0 : c.tape k = 0) (hT : P π c T < k) (hv : 1 ≤ Vis π c k T) :
    ∃ v, oorb (clk π) (Dir.R, 0) (Vis π c k T) = some (Dir.R, v) := by
  obtain ⟨u₀, hu₀a, hu₀b⟩ : ∃ u, u < T ∧ P π c u = k := by
    refine Classical.byContradiction fun hn => ?_
    have := Vis_const π c k 0 T (fun u _ h2 he => hn ⟨u, by omega, he⟩)
    rw [Nat.zero_add] at this
    have h00 : Vis π c k 0 = 0 := rfl
    omega
  obtain ⟨u, hua, hub, huc, hud⟩ := exists_last (fun u => P π c u = k) (T - 1 - u₀) u₀ hu₀b
  have huT : u < T := by omega
  have hVu : Vis π c k T = Vis π c k u + 1 := by
    have e : T = (u + 1) + (T - (u + 1)) := by omega
    rw [e, Vis_const π c k (u + 1) _ (fun w h1 h2 => hud w (by omega) (by omega)),
      Vis_succ_of π c k u huc]
  have hcu := hR.clock hZ k h0 (u + 1) u (by omega) (by omega) huc
  rw [hk0] at hcu
  have hst := hR.step u huT
  obtain ⟨v, d', hr, _, hps, _⟩ := step2_some π hst
  have hread : (tr π c u).tape (tr π c u).pos = (tr π c u).tape k := by
    show (tr π c u).tape (P π c u) = _; rw [huc]
  rw [hread] at hr
  have hz := hZ _ _ _ _ hr
  refine ⟨v, ?_⟩
  rw [hVu]
  show (oorb (clk π) (Dir.R, 0) (Vis π c k u)).bind (clk π) = _
  rw [hcu]
  show (π (tr π c u).dir ((tr π c u).tape k)).map (fun r => (flipD r.2, r.1)) = _
  rw [hr]
  cases d' with
  | Z => exact absurd rfl hz
  | L => rfl
  | R =>
    exfalso
    have hp1 : P π c (u + 1) = k + 1 := by
      show (tr π c (u + 1)).pos = _; rw [hps, ← huc]; rfl
    have hne : u + 1 ≠ T := by intro h; rw [h] at hp1; omega
    obtain ⟨s, hs1, hs2, hs3, _⟩ :=
      hR.cross_down hZ k (u + 1) T (by omega) (Nat.le_refl _) (by omega) hT
    exact hud s (by omega) (by omega) hs3

/-- 左から来る訪問（時計の向き R）の直前でも重みの和は正。 -/
theorem AliveRun.wsum_pos_at (hZ : NoZ π) (hR : AliveRun π c T) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k)
    (i : Nat) (hi1 : 1 ≤ i) (hiN : i < Vis π c k T) (v : Nat)
    (hx : oorb (clk π) (Dir.R, 0) i = some (Dir.R, v)) :
    1 ≤ wsum (clk π) (Dir.R, 0) i := by
  obtain ⟨t', _, ht'2, ht'3, ht'4⟩ :=
    exists_first (fun t => i + 1 ≤ Vis π c k t) T 0 (by rw [Nat.zero_add]; omega)
  have ht'0 : t' ≠ 0 := by
    intro h; rw [h] at ht'3; have : Vis π c k 0 = 0 := rfl; omega
  obtain ⟨u, rfl⟩ : ∃ u, t' = u + 1 := ⟨t' - 1, by omega⟩
  have hprev : ¬ (i + 1 ≤ Vis π c k u) := ht'4 u (by omega) (by omega)
  have hPu : P π c u = k := by
    refine Classical.byContradiction fun hn => ?_
    rw [Vis_succ_not π c k u hn] at ht'3; omega
  have hVu : Vis π c k u = i := by rw [Vis_succ_of π c k u hPu] at ht'3; omega
  have hcu := hR.clock hZ k h0 (u + 1) u (by omega) (by omega) hPu
  rw [hblank k (Int.le_refl _), hVu, hx] at hcu
  have hdir : (tr π c u).dir = Dir.R := (Prod.mk.inj (Option.some.inj hcu)).1.symm
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hPu; exact absurd hPu (by show c.pos ≠ k; omega)
    · exact h
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  have hPw : P π c w = k - 1 := by
    rcases hR.stepMove hZ w (by omega) with ⟨hp, _⟩ | ⟨_, hd⟩
    · omega
    · rw [hd] at hdir; exact Dir.noConfusion hdir
  have hVw : Vis π c k w = i := by
    rw [Vis_succ_not π c k w (by omega)] at hVu; exact hVu
  have := hR.wsum_pos hZ k hblank h0 w (by omega) (by omega) (by omega)
  rw [hVw] at this; exact this

/-- **主定理（重みの形）**: ヘッドが k の左へ戻っている時刻 T では、セル k の訪問回数 V について
    時計の重みの和は V / (2·nsym) 以上。 -/
theorem AliveRun.sweep_wsum (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k) :
    ((Vis π c k T / (2 * nsym) : Nat) : Int) ≤ wsum (clk π) (Dir.R, 0) (Vis π c k T) := by
  have hk0 := hblank k (Int.le_refl _)
  by_cases hN0 : Vis π c k T = 0
  · rw [hN0]; show ((0 / (2 * nsym) : Nat) : Int) ≤ 0; simp
  have hN1 : 1 ≤ Vis π c k T := by omega
  have hposN := hR.wsum_pos hZ k hblank h0 T (Nat.le_refl _) hT hN1
  by_cases hsmall : Vis π c k T < 2 * nsym
  · have : Vis π c k T / (2 * nsym) = 0 := Nat.div_eq_of_lt hsmall
    rw [this]; push_cast; omega
  obtain ⟨v, hxN⟩ := hR.clock_next hZ k h0 hk0 hT hN1
  have hdefN : oorb (clk π) (Dir.R, 0) (Vis π c k T) ≠ none := by rw [hxN]; simp
  have hdef : ∀ m, m ≤ 2 * nsym → oorb (clk π) (Dir.R, 0) m ≠ none := by
    intro m hm hn
    have := oorb_none_mono (clk π) (Dir.R, 0) m (Vis π c k T - m) hn
    rw [show m + (Vis π c k T - m) = Vis π c k T by omega] at this
    exact hdefN this
  obtain ⟨p, hp1, hp2, hp⟩ := clock_period hZ hrev hcl hpos hdef
  have hwp : 1 ≤ wsum (clk π) (Dir.R, 0) p := by
    by_cases hpN : p < Vis π c k T
    · exact hR.wsum_pos_at hZ k hblank h0 p hp1 hpN 0 hp
    · have : p = Vis π c k T := by omega
      rw [this]; exact hposN
  have hdm : Vis π c k T / p * p + Vis π c k T % p = Vis π c k T := by
    have := Nat.div_add_mod (Vis π c k T) p
    rw [Nat.mul_comm] at this; exact this
  have hmodlt : Vis π c k T % p < p := Nat.mod_lt _ (by omega)
  have hs : 0 ≤ wsum (clk π) (Dir.R, 0) (Vis π c k T % p) := by
    by_cases hs0 : Vis π c k T % p = 0
    · rw [hs0]; show (0 : Int) ≤ 0; omega
    · have hxs : oorb (clk π) (Dir.R, 0) (Vis π c k T % p) = some (Dir.R, v) := by
        rw [← oorb_per (clk π) (Dir.R, 0) p hp (Vis π c k T / p) (Vis π c k T % p), hdm]
        exact hxN
      have := hR.wsum_pos_at hZ k hblank h0 (Vis π c k T % p) (by omega) (by omega) v hxs
      omega
  have hmain := wsum_ge_mul (clk π) (Dir.R, 0) p hp hwp (Vis π c k T / p) (Vis π c k T % p)
  rw [hdm] at hmain
  have hdiv : Vis π c k T / (2 * nsym) ≤ Vis π c k T / p := Nat.div_le_div_left hp2 (by omega)
  have : ((Vis π c k T / (2 * nsym) : Nat) : Int) ≤ ((Vis π c k T / p : Nat) : Int) := by
    exact_mod_cast hdiv
  omega

/-- **主定理**: ヘッドが k の左へ戻っている時刻 T では、境界を 1 つ奥へ進むと入場回数は
    少なくとも `Ent k T / (2·nsym)` 減る（さらに `depth_step` により 0 でなければ真に減る）。
    docs/13 の言葉では G < P（線形型 SWEEP は無い）。 -/
theorem AliveRun.sweep_step (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k) :
    Ent π c (k + 1) T + Ent π c k T / (2 * nsym) ≤ Ent π c k T := by
  have hw := hR.sweep_wsum hZ hrev hcl hpos k hblank h0 hT
  have hd := hR.Ent_diff hZ k h0 (hblank k (Int.le_refl _)) T (Nat.le_refl _) hT
  have hEV : Ent π c k T ≤ Vis π c k T := by
    have := Ent_le_Vis π c k T
    rw [Vis_succ_not π c k T (by omega)] at this; exact this
  have h1 : Ent π c k T / (2 * nsym) ≤ Vis π c k T / (2 * nsym) := Nat.div_le_div_right hEV
  have h2 : ((Ent π c k T / (2 * nsym) : Nat) : Int) ≤ ((Vis π c k T / (2 * nsym) : Nat) : Int) := by
    exact_mod_cast h1
  rw [← hd] at hw
  omega

end Sweep

/-! ## 深さは入場回数の対数で抑えられる -/

/-- 下界の列: g 0 = 1、g (j+1) = g j + max 1 (g j / M)。 -/
def gseq (M : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 => gseq M j + max 1 (gseq M j / M)

theorem gseq_mono (M : Nat) : ∀ j i, gseq M j ≤ gseq M (j + i) := by
  intro j i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    show gseq M j ≤ gseq M (j + i) + max 1 (gseq M (j + i) / M)
    omega

theorem max_one_mono {x y : Nat} (h : x ≤ y) : max 1 x ≤ max 1 y := by
  rcases Nat.le_total 1 x with hx | hx
  · rw [Nat.max_eq_right hx, Nat.max_eq_right (Nat.le_trans hx h)]; exact h
  · rw [Nat.max_eq_left hx]; exact Nat.le_max_left 1 y

theorem gseq_lin (M : Nat) (j : Nat) :
    ∀ i, gseq M j + i * max 1 (gseq M j / M) ≤ gseq M (j + i) := by
  intro i
  induction i with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | succ i ih =>
    have hm := gseq_mono M j i
    have h1 : max 1 (gseq M j / M) ≤ max 1 (gseq M (j + i) / M) :=
      max_one_mono (Nat.div_le_div_right hm)
    show gseq M j + (i + 1) * max 1 (gseq M j / M)
      ≤ gseq M (j + i) + max 1 (gseq M (j + i) / M)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem two_le_max (M b : Nat) (hM : 1 ≤ M) : 2 * b ≤ b + 2 * M * max 1 (b / M) := by
  have hdm := Nat.div_add_mod b M
  have hr := Nat.mod_lt b (show 0 < M by omega)
  by_cases hq : 1 ≤ b / M
  · rw [Nat.max_eq_right hq]
    have h2 : 2 * M * (b / M) = 2 * (M * (b / M)) := Nat.mul_assoc 2 M (b / M)
    have h3 : M ≤ M * (b / M) := Nat.le_mul_of_pos_right M hq
    omega
  · have hq0 : b / M = 0 := by
      rcases Nat.eq_zero_or_pos (b / M) with h | h
      · exact h
      · exact absurd h hq
    rw [Nat.max_eq_left (by omega)]
    rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
    omega

theorem gseq_double (M : Nat) (hM : 1 ≤ M) (j : Nat) : 2 * gseq M j ≤ gseq M (j + 2 * M) := by
  have h1 := gseq_lin M j (2 * M)
  have h2 := two_le_max M (gseq M j) hM
  omega

theorem gseq_pow (M : Nat) (hM : 1 ≤ M) : ∀ q, 2 ^ q ≤ gseq M (2 * M * q) := by
  intro q
  induction q with
  | zero => show 1 ≤ gseq M (2 * M * 0); rw [Nat.mul_zero]; exact Nat.le_refl _
  | succ q ih =>
    have h := gseq_double M hM (2 * M * q)
    rw [show 2 * M * (q + 1) = 2 * M * q + 2 * M by rw [Nat.mul_add, Nat.mul_one], Nat.pow_succ]
    omega

section Depth2
variable {π : Rule} {c : Conf2} {T : Nat}

/-- ヘッドが時刻 t に k + d 以上に居たなら、d 以下のどの段にも入場している。 -/
theorem AliveRun.reached (hZ : NoZ π) (hR : AliveRun π c T) (k : Int) (h0 : c.pos < k)
    (d t : Nat) (ht : t ≤ T) (hd : k + d ≤ P π c t) :
    ∀ j, j ≤ d → 1 ≤ Ent π c (k + j) T := by
  intro j hj
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h] at hd; exact absurd hd (by show ¬ k + d ≤ c.pos; omega)
    · exact h
  obtain ⟨s, _, hs2, hs3, hs4, _⟩ :=
    hR.cross_up hZ (k + j) 0 t ht0 ht (by show c.pos < k + j; omega) (by omega)
  have h1 := Ent_mono' π c (k + j) (show s + 1 ≤ T by omega)
  rw [Ent_succ_of π c (k + j) s ⟨hs3, hs4⟩] at h1
  omega

/-- **深さの上界**: ヘッドが k の左へ戻っている時刻 T までに k + d へ達していれば、
    `2 ^ (d / (4·nsym)) ≤ Ent k T`。すなわち深さ d は入場回数 m について
    d < 4·nsym·(log₂ m + 1)。線形型（深さ Θ(m)）の往復は起きない。 -/
theorem AliveRun.sweep_depth (hZ : NoZ π) (hrev : Rev π) (hR : AliveRun π c T)
    {nsym : Nat} (hcl : Closed π nsym) (hpos : 0 < nsym) (k : Int)
    (hblank : ∀ x, k ≤ x → c.tape x = 0) (h0 : c.pos < k) (hT : P π c T < k)
    (d t : Nat) (ht : t ≤ T) (hd : k + d ≤ P π c t) :
    2 ^ (d / (4 * nsym)) ≤ Ent π c k T := by
  have hreach := hR.reached hZ k h0 d t ht hd
  -- 各段の 1 歩
  have hlvl : ∀ L : Nat,
      Ent π c (k + L + 1) T + Ent π c (k + L) T / (2 * nsym) ≤ Ent π c (k + L) T ∧
      (Ent π c (k + L + 1) T < Ent π c (k + L) T ∨ Ent π c (k + L + 1) T = 0) := by
    intro L
    have hb : ∀ x, k + L ≤ x → c.tape x = 0 := fun x hx => hblank x (by omega)
    exact ⟨hR.sweep_step hZ hrev hcl hpos (k + L) hb (by omega) (by omega),
      hR.depth_step hZ (k + L) hb (by omega) (by omega)⟩
  -- g j ≤ Ent (k + (d - j))
  have key : ∀ j, j ≤ d → gseq (2 * nsym) j ≤ Ent π c (k + ((d - j : Nat) : Int)) T := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero]; exact hreach d (Nat.le_refl _)
    | succ j ih =>
      intro hj
      have IH := ih (by omega)
      have e : k + ((d - j : Nat) : Int) = k + ((d - (j + 1) : Nat) : Int) + 1 := by
        push_cast [show j ≤ d by omega, show j + 1 ≤ d by omega]; omega
      rw [e] at IH
      obtain ⟨h1, h2⟩ := hlvl (d - (j + 1))
      have hb1 : 1 ≤ Ent π c (k + ((d - (j + 1) : Nat) : Int) + 1) T := by
        have := hreach (d - j) (by omega)
        rw [e] at this; exact this
      generalize Ent π c (k + ((d - (j + 1) : Nat) : Int) + 1) T = b at IH h1 h2 hb1
      generalize Ent π c (k + ((d - (j + 1) : Nat) : Int)) T = a at h1 h2 ⊢
      have hba : b < a := by omega
      have hdiv1 : gseq (2 * nsym) j / (2 * nsym) ≤ b / (2 * nsym) := Nat.div_le_div_right IH
      have hdiv2 : b / (2 * nsym) ≤ a / (2 * nsym) := Nat.div_le_div_right (Nat.le_of_lt hba)
      show gseq (2 * nsym) j + max 1 (gseq (2 * nsym) j / (2 * nsym)) ≤ a
      rcases Nat.le_total 1 (gseq (2 * nsym) j / (2 * nsym)) with hx | hx
      · rw [Nat.max_eq_right hx]; omega
      · rw [Nat.max_eq_left hx]; omega
  have hk := key d (Nat.le_refl _)
  rw [Nat.sub_self] at hk
  rw [show k + ((0 : Nat) : Int) = k by omega] at hk
  have hp := gseq_pow (2 * nsym) (by omega) (d / (4 * nsym))
  have hmono := gseq_mono (2 * nsym) (2 * (2 * nsym) * (d / (4 * nsym)))
    (d - 2 * (2 * nsym) * (d / (4 * nsym)))
  have hle : 2 * (2 * nsym) * (d / (4 * nsym)) ≤ d := by
    rw [show 2 * (2 * nsym) = 4 * nsym by omega]
    exact Nat.mul_div_le d (4 * nsym)
  rw [show 2 * (2 * nsym) * (d / (4 * nsym)) + (d - 2 * (2 * nsym) * (d / (4 * nsym))) = d by omega]
    at hmono
  omega

end Depth2

end URTM.TwoState
