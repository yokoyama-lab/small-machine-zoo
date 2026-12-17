/-
  4 状態 2 記号の URTM の非存在 その 2: **2 つの塊への分解**（地図 `docs/LOWER_BOUND_4_2_MAP.md` のつなぎ G_scc）。**手書き**。

  決定的な表 V の状態を 2 つの塊に分ける。Q は「Q から出る規則は Q へ入る」（閉じている）塊で、P はその残り。
    * `blockQ V Q` : Q から出る規則だけ。Q の状態から始めた実行は V の実行と一致する（`zrun_blockQ`）。
    * `blockP V Q` : Q へ入らない規則だけ。V の実行は、`blockP` が止まる所までは `blockP` の実行と一致し
      （`zrun_filter_eq`）、そこで V は止まるか、Q の状態へ 1 歩で出る（`exit_blockP`）。
  どちらの塊も 3 状態 2 記号の RTM（`RTM32`）なら、(3,2) の停止の判定器（`three_halting_computable_all`）を両方に当て、
  P で止まった配置（出口）を**有界でない探索**（`Nat.rfindOpt`）で求めて Q の判定器へ渡せる。探索は、P の判定器が
  「止まる」と答えたときだけ走らせるので、2 記号のテープの上では必ず終わる。2 記号でない入力は先に 2 記号に写す
  （`san`。2 記号の入力は変えない）ので、関数は全域で計算可能になる。

    * `two_block_halting_computable` : 上の条件の表の停止は、U の ID（記号は 0 と σ）の上で計算可能
-/
import URTMMeta.FourA
import URTMMeta.Uniform

namespace URTM.Meta
open URTM URTM.TwoState URTM.Three

/-! ### 表の絞り込みと表引き -/

theorem find?_filter_some {V : List Quint} {P : Quint → Bool} {p s : Nat} {r : Quint}
    (h : find? V p s = some r) (hP : P r = true) : find? (V.filter P) p s = some r := by
  unfold find? at h ⊢
  induction V with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    by_cases hx : (x.p == p && x.s == s) = true
    · rw [hx] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [List.filter_cons_of_pos hP]
      simp [List.find?_cons, hx]
    · rw [Bool.not_eq_true] at hx
      rw [hx] at h
      by_cases hPx : P x = true
      · rw [List.filter_cons_of_pos hPx, List.find?_cons, hx]; exact ih h
      · rw [List.filter_cons_of_neg hPx]; exact ih h

theorem zstep_filter_sub {V : List Quint} (hdet : deterministic V = true) {P : Quint → Bool}
    {z z' : ZID} (h : zstep (V.filter P) z = some z') : zstep V z = some z' := by
  rw [zstep_eq] at h ⊢
  cases hf : find? (V.filter P) z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    obtain ⟨hm, hp, hs⟩ := find?_spec hf
    have hV := find?_of_mem_det' hdet (List.mem_filter.mp hm).1
    rw [hp, hs] at hV
    rw [hV]
    exact h

/-- `V.filter P` が止まらない間は、V の実行と一致する。 -/
theorem zrun_filter_eq {V : List Quint} (hdet : deterministic V = true) (P : Quint → Bool) :
    ∀ n (x : ZID), zrun (V.filter P) n x ≠ none → zrun V n x = zrun (V.filter P) n x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    simp only [zrun] at hx ⊢
    cases h : zstep (V.filter P) x with
    | none => rw [h] at hx; exact absurd rfl hx
    | some y =>
      rw [h] at hx
      rw [zstep_filter_sub hdet h]
      exact ih y hx

/-! ### 実行の継ぎ足し -/

theorem zrun_add (T : List Quint) : ∀ n m (z : ZID), zrun T (n + m) z = (zrun T n z).bind (zrun T m) := by
  intro n
  induction n with
  | zero => intro m z; simp [zrun]
  | succ n ih =>
    intro m z
    rw [Nat.succ_add]
    simp only [zrun]
    cases zstep T z with
    | none => rfl
    | some y => exact ih m y

theorem ZHalts_of_zrun {T : List Quint} {n : Nat} {z w : ZID} (h : zrun T n z = some w) :
    ZHalts T z ↔ ZHalts T w := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 := zrun_add T m n z
    rw [hm] at h1
    have h2 := zrun_add T n m z
    rw [h, Nat.add_comm] at h2
    rw [h1] at h2
    exact h2.symm
  · rintro ⟨m, hm⟩
    exact ⟨n + m, by rw [zrun_add, h]; exact hm⟩

theorem zrun_sym {T : List Quint} {Γ : List Nat} (ht : ∀ r ∈ T, r.t = 0 ∨ r.t ∈ Γ) :
    ∀ n (z z' : ZID), (∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ Γ) → zrun T n z = some z' →
      ∀ a ∈ z'.2.1 ++ z'.2.2, a = 0 ∨ a ∈ Γ := by
  intro n
  induction n with
  | zero => intro z z' hz h; simp only [zrun, Option.some.injEq] at h; subst h; exact hz
  | succ n ih =>
    intro z z' hz h
    simp only [zrun] at h
    cases hs : zstep T z with
    | none => rw [hs] at h; simp at h
    | some y => rw [hs] at h; exact ih y z' (zstep_sym ht hz hs) h

/-! ### 2 つの塊 -/

section
variable (V : List Quint) (Q : List Nat)

/-- Q から出る規則。 -/
def blockQ : List Quint := V.filter fun r => decide (r.p ∈ Q)

/-- Q へ入らない規則。 -/
def blockP : List Quint := V.filter fun r => decide (r.q ∉ Q)

end

section
variable {V : List Quint} {Q : List Nat}

theorem zstep_blockQ (hQ : ∀ r ∈ V, r.p ∈ Q → r.q ∈ Q) {z : ZID} (hz : z.1 ∈ Q) :
    zstep (blockQ V Q) z = zstep V z := by
  rw [zstep_eq, zstep_eq]
  cases hf : find? V z.1 (z.2.2.headD 0) with
  | none =>
    have : find? (blockQ V Q) z.1 (z.2.2.headD 0) = none := by
      unfold blockQ find?
      unfold find? at hf
      rw [List.find?_eq_none] at hf ⊢
      intro x hx
      exact hf x (List.mem_filter.mp hx).1
    rw [this]
  | some r =>
    obtain ⟨_, hp, _⟩ := find?_spec hf
    have : find? (blockQ V Q) z.1 (z.2.2.headD 0) = some r :=
      find?_filter_some hf (by simp [hp, hz])
    rw [this]

/-- Q の状態から始めた実行は、`blockQ` の実行と一致する。 -/
theorem zrun_blockQ (hQ : ∀ r ∈ V, r.p ∈ Q → r.q ∈ Q) :
    ∀ n (z : ZID), z.1 ∈ Q → zrun (blockQ V Q) n z = zrun V n z := by
  intro n
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    simp only [zrun]
    rw [zstep_blockQ hQ hz]
    cases h : zstep V z with
    | none => rfl
    | some y =>
      obtain ⟨r, hr, hp, hq⟩ := zstep_st h
      exact ih y (by rw [hq]; exact hQ r hr (by rw [hp]; exact hz))

/-- `blockP` が止まる配置で V が動くなら、Q の状態へ出る。 -/
theorem exit_blockP {w w' : ZID} (hP : zstep (blockP V Q) w = none) (hV : zstep V w = some w') :
    w'.1 ∈ Q := by
  rw [zstep_eq] at hP hV
  cases hf : find? V w.1 (w.2.2.headD 0) with
  | none => rw [hf] at hV; simp at hV
  | some r =>
    rw [hf] at hV
    simp only [Option.map_some, Option.some.injEq] at hV
    rw [← hV, mv_st]
    show r.q ∈ Q
    by_contra hq
    have : find? (blockP V Q) w.1 (w.2.2.headD 0) = some r :=
      find?_filter_some hf (by simp [hq])
    rw [this] at hP
    simp at hP

end

/-! ### 2 記号への写し -/

/-- 記号を 0 と σ に写す（0 はそのまま、それ以外は σ）。 -/
def sanS (σ a : Nat) : Nat := (1 - (1 - a)) * σ

def san (σ : Nat) (z : ZID) : ZID := (z.1, z.2.1.map (sanS σ), z.2.2.map (sanS σ))

theorem sanS_eq (σ a : Nat) : sanS σ a = if a = 0 then 0 else σ := by
  unfold sanS
  by_cases h : a = 0
  · simp [h]
  · have : 1 - a = 0 := by omega
    simp [h, this]

theorem san_primrec (σ : Nat) : Primrec (san σ) := by
  have hc : Primrec (sanS σ) :=
    Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.const 1)
      (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)) (Primrec.const σ)
  exact Primrec.pair Primrec.fst (Primrec.pair
    (Primrec.list_map (Primrec.fst.comp Primrec.snd) (hc.comp Primrec.snd).to₂)
    (Primrec.list_map (Primrec.snd.comp Primrec.snd) (hc.comp Primrec.snd).to₂))

theorem san_sym (σ : Nat) (z : ZID) : ∀ a ∈ (san σ z).2.1 ++ (san σ z).2.2, a = 0 ∨ a ∈ [σ] := by
  intro a ha
  simp only [san, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨b, _, rfl⟩ | ⟨b, _, rfl⟩ <;> rw [sanS_eq] <;> split <;> simp

theorem san_id {σ : Nat} (hσ : σ ≠ 0) {z : ZID} (hz : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ [σ]) :
    san σ z = z := by
  obtain ⟨st, L, R⟩ := z
  have hfix : ∀ l : List Nat, (∀ a ∈ l, a = 0 ∨ a ∈ [σ]) → l.map (sanS σ) = l := by
    intro l hl
    conv => rhs; rw [← List.map_id l]
    apply List.map_congr_left
    intro a ha
    rw [sanS_eq]
    rcases hl a ha with h | h
    · simp [h]
    · simp only [List.mem_singleton] at h; subst h; simp [hσ]
  simp only [san]
  rw [hfix L (fun a ha => hz a (List.mem_append_left _ ha)),
    hfix R (fun a ha => hz a (List.mem_append_right _ ha))]

/-! ### 2 つの塊の判定器 -/

/-- **2 つの塊に分かれる表の停止は、U の ID（記号は 0 と σ）の上で計算可能**。
    Q から出る規則は Q へ入り、Q から出る規則の表と Q へ入らない規則の表がどちらも `RTM32`。 -/
theorem two_block_halting_computable {V : List Quint} {Q : List Nat} {σ p₀ p₁ p₂ q₀ q₁ q₂ : Nat}
    (hdet : deterministic V = true) (hQ : ∀ r ∈ V, r.p ∈ Q → r.q ∈ Q)
    (ht : ∀ r ∈ V, r.t = 0 ∨ r.t ∈ [σ]) (hσ : σ ≠ 0)
    (HP : RTM32 (blockP V Q) p₀ p₁ p₂ σ) (HQ : RTM32 (blockQ V Q) q₀ q₁ q₂ σ) :
    ∃ f : ZID → Bool, Computable f ∧
      ∀ z, (∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ [σ]) → (ZHalts V z ↔ f z = true) := by
  classical
  obtain ⟨fP, hfPc, hfP⟩ := three_halting_computable_all HP
  obtain ⟨fQ, hfQc, hfQ⟩ := three_halting_computable_all HQ
  have htP : ∀ r ∈ (blockP V Q), r.t = 0 ∨ r.t ∈ [σ] := fun r hr => ht r (List.mem_filter.mp hr).1
  -- 探索の関数と、出口からの答え
  let hh : ZID → ℕ → Option ZID := fun y n =>
    bif fP y then (bif !(zrun (blockP V Q) (n + 1) y).isSome then zrun (blockP V Q) n y else none) else some y
  let kk : ZID → ZID → Bool := fun y w => bif fP y then (zstep V w).elim true fQ else false
  -- 2 記号の配置で、P で止まった配置からの答えは V の停止と一致する
  have key : ∀ y : ZID, (∀ a ∈ y.2.1 ++ y.2.2, a = 0 ∨ a ∈ [σ]) → ∀ (n : ℕ) (w : ZID),
      zrun (blockP V Q) n y = some w → zstep (blockP V Q) w = none →
      (ZHalts V y ↔ (zstep V w).elim true fQ = true) := by
    intro y hy n w hn hw
    have hVn : zrun V n y = some w := by
      have hne : zrun (blockP V Q) n y ≠ none := by rw [hn]; simp
      rw [zrun_filter_eq hdet _ n y hne]; exact hn
    rw [ZHalts_of_zrun hVn, ZHalts_step]
    have hwsym := zrun_sym htP n y w hy hn
    cases h : zstep V w with
    | none => simp
    | some w' =>
      simp only [Option.elim]
      have hq := exit_blockP hw h
      rw [← hfQ w' (zstep_sym ht hwsym h)]
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m, by rw [zrun_blockQ hQ m w' hq]; exact hm⟩
      · rintro ⟨m, hm⟩; exact ⟨m, by rw [← zrun_blockQ hQ m w' hq]; exact hm⟩
  -- 判定の関数（2 記号に写してから）
  refine ⟨fun x => decide (ZHalts V (san σ x)), ?_, ?_⟩
  · -- 計算可能性: 部分関数 F は全域で、値は上の関数に等しい
    have hzr : Primrec fun p : ZID × ℕ => zrun (blockP V Q) p.2 p.1 :=
      zrun_primrec_uniform.comp (Primrec.pair (Primrec.const (blockP V Q)) (Primrec.pair Primrec.snd Primrec.fst))
    have hzr1 : Primrec fun p : ZID × ℕ => zrun (blockP V Q) (p.2 + 1) p.1 :=
      zrun_primrec_uniform.comp (Primrec.pair (Primrec.const (blockP V Q))
        (Primrec.pair (Primrec.succ.comp Primrec.snd) Primrec.fst))
    have hin : Primrec fun p : ZID × ℕ =>
        bif !(zrun (blockP V Q) (p.2 + 1) p.1).isSome then zrun (blockP V Q) p.2 p.1 else none :=
      Primrec.cond (Primrec.not.comp (Primrec.option_isSome.comp hzr1)) hzr (Primrec.const none)
    have hs := (san_primrec σ).to_comp
    have hhC : Computable₂ fun x n => hh (san σ x) n := by
      have := Computable.cond (hfPc.comp (hs.comp Computable.fst))
        (hin.to_comp.comp (Computable.pair (hs.comp Computable.fst) Computable.snd))
        (Computable.option_some.comp (hs.comp Computable.fst))
      exact this.to₂
    have hkC : Computable₂ fun x w => kk (san σ x) w := by
      have he : Computable fun p : ZID × ZID => (zstep V p.2).elim true fQ := by
        have := Computable.option_casesOn ((zstep_primrec V).to_comp.comp Computable.snd)
          (Computable.const true)
          (show Computable fun q : (ZID × ZID) × ZID => fQ q.2 from hfQc.comp Computable.snd).to₂
        exact this.of_eq fun p => by cases zstep V p.2 <;> rfl
      have := Computable.cond (hfPc.comp (hs.comp Computable.fst)) he (Computable.const false)
      exact this.to₂
    have hF := Partrec.map (Partrec.rfindOpt hhC) hkC
    -- 2 記号の配置 y では、探索して出口から答えた値は V の停止に等しい
    have main : ∀ y : ZID, (∀ a ∈ y.2.1 ++ y.2.2, a = 0 ∨ a ∈ [σ]) →
        (Nat.rfindOpt (hh y)).map (kk y) = Part.some (decide (ZHalts V y)) := by
      intro y hysym
      apply Part.eq_some_iff.mpr
      rw [Part.mem_map_iff]
      cases hfy : fP y with
      | false =>
        have hdom : (Nat.rfindOpt (hh y)).Dom :=
          Nat.rfindOpt_dom.mpr ⟨0, y, by simp [hh, hfy]⟩
        refine ⟨_, Part.get_mem hdom, ?_⟩
        have hno : ¬ ZHalts V y := by
          rintro ⟨m, hm⟩
          have hPn : ¬ ZHalts (blockP V Q) y := fun h => by
            have := (hfP y hysym).mp h; rw [hfy] at this; exact Bool.false_ne_true this
          have hne : zrun (blockP V Q) m y ≠ none := fun h0 => hPn ⟨m, h0⟩
          have := zrun_filter_eq hdet _ m y hne
          rw [this] at hm
          exact hne hm
        simp [kk, hfy, hno]
      | true =>
        have hPh : ZHalts (blockP V Q) y := (hfP y hysym).mpr hfy
        obtain ⟨n0, hn0⟩ := hPh
        obtain ⟨m, b, hm, hb⟩ := zrun_none_last (blockP V Q) n0 y hn0
        have hdom : (Nat.rfindOpt (hh y)).Dom := by
          refine Nat.rfindOpt_dom.mpr ⟨m, b, ?_⟩
          have h1 : zrun (blockP V Q) (m + 1) y = none := zrun_stop (blockP V Q) m y b hm hb
          simp [hh, hfy, h1, hm]
        refine ⟨_, Part.get_mem hdom, ?_⟩
        obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
        set w := (Nat.rfindOpt (hh y)).get hdom
        have hn' : hh y n = some w := hn
        simp only [hh, hfy, cond_true] at hn'
        cases h1 : (zrun (blockP V Q) (n + 1) y).isSome with
        | true => rw [h1] at hn'; simp at hn'
        | false =>
          rw [h1] at hn'
          simp only [Bool.not_false, cond_true] at hn'
          have h3 : zrun (blockP V Q) (n + 1) y = none := by
            cases h4 : zrun (blockP V Q) (n + 1) y with
            | none => rfl
            | some _ => rw [h4] at h1; simp at h1
          have hw : zstep (blockP V Q) w = none := by
            have h2 := zrun_add (blockP V Q) n 1 y
            rw [hn', h3] at h2
            simp only [Option.bind_some, zrun] at h2
            cases h5 : zstep (blockP V Q) w with
            | none => rfl
            | some _ => rw [h5] at h2; simp at h2
          have hk := key y hysym n w hn' hw
          simp only [kk, hfy, cond_true]
          cases hv : (zstep V w).elim true fQ with
          | true => simp [hk.mpr hv]
          | false =>
            have : ¬ ZHalts V y := fun h => by
              have := hk.mp h; rw [hv] at this; exact Bool.false_ne_true this
            simp [this]
    refine hF.of_eq fun x => ?_
    show _ = Part.some (decide (ZHalts V (san σ x)))
    exact main _ (san_sym σ x)
  · intro z hz
    show ZHalts V z ↔ decide (ZHalts V (san σ z)) = true
    rw [san_id hσ hz]
    simp

end URTM.Meta

#print axioms URTM.Meta.two_block_halting_computable
