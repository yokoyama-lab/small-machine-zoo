/-
  4 状態 2 記号の URTM の非存在 その 1: **群 A（入る規則の無い状態がある表）を (3,2) へ帰着する**。**手書き**。

  4 状態 2 記号の決定的・可逆な表 `RTMMN tbl qs [0, σ]`（qs.length = 4）に、入る規則が 1 本も無い状態 e が
  あるとする。1 歩進めた後は e に居ないので、以後は e から出る規則を除いた表 `dropFrom e tbl` として動く。
  `dropFrom e tbl` は残りの 3 状態の RTM（`RTM32`）なので、**(3,2) の停止問題の計算可能性**
  （`three_halting_computable_all`。(3,2) の非存在の本体で、例外なし）がそのまま使える。

    * `ZHalts_step`    : 止まる ⟺ 1 歩で止まるか、1 歩後の ID から止まる（zipper の上）
    * `zrun_dropFrom`  : e へ入る規則が無ければ、e 以外の状態から始めた実行は `dropFrom e tbl` と一致する
    * `rtm32_dropFrom` : 4 状態の表から入る規則の無い状態を除くと `RTM32`
    * `four_halting_computable_A` / `no_four_two_URTM_A` : 群 A の表の停止は U の ID の上で計算可能、よって万能でない
    * `noEntry_of_normTM` : 正規形の表で状態 e に入る規則が無ければ、元の表で qs[e] に入る規則が無い
      （全数検査で群 A を正規形の上の Bool の述語 `grpA42` として判定するための橋）
-/
import URTMMeta.ThreeA
import URTMMeta.ThreeM
import URTM.SmallNorm

namespace URTM.Meta
open URTM URTM.TwoState URTM.Three URTM.Small

/-! ### (3,2) の停止問題の計算可能性（例外なし） -/

/-- **3 状態 2 記号の RTM の停止問題は、U の ID（記号は 0 と sg）の上で計算可能**（例外なし）。 -/
theorem three_halting_computable_all {tbl : List Quint} {q₀ q₁ q₂ sg : Nat} (H : RTM32 tbl q₀ q₁ q₂ sg) :
    ∃ f : ZID → Bool, Computable f ∧
      ∀ z, (∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ [sg]) → (ZHalts tbl z ↔ f z = true) :=
  three_halting_computable_M H (isExcM_false (absKey_valid H))

/-! ### zipper の 1 歩 -/

theorem mv_st (o : Nat × Nat × Nat) (z : ZID) : (mv o z).1 = o.2.2 := by
  unfold mv; split
  · rfl
  · split <;> rfl

theorem zstep_st {tbl : List Quint} {z z' : ZID} (h : zstep tbl z = some z') :
    ∃ r ∈ tbl, r.p = z.1 ∧ z'.1 = r.q := by
  rw [zstep_eq] at h
  cases hf : find? tbl z.1 (z.2.2.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨hm, hp, _⟩ := find?_spec hf
    exact ⟨r, hm, hp, by rw [← h, mv_st]; rfl⟩

/-- 止まる ⟺ 1 歩で止まるか、1 歩後の ID から止まる。 -/
theorem ZHalts_step (tbl : List Quint) (z : ZID) :
    ZHalts tbl z ↔ (match zstep tbl z with | none => True | some z' => ZHalts tbl z') := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp [zrun] at hn
    | succ n =>
      cases h : zstep tbl z with
      | none => trivial
      | some z' =>
        simp only [zrun, h] at hn
        exact ⟨n, hn⟩
  · intro hh
    cases h : zstep tbl z with
    | none => exact ⟨1, by simp [zrun, h]⟩
    | some z' =>
      rw [h] at hh
      obtain ⟨n, hn⟩ := hh
      exact ⟨n + 1, by simp [zrun, h, hn]⟩

/-- 1 歩で記号の範囲（0 か Γ の元）は保たれる。 -/
theorem zstep_sym {tbl : List Quint} {Γ : List Nat} (ht : ∀ r ∈ tbl, r.t = 0 ∨ r.t ∈ Γ)
    {z z' : ZID} (hz : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ Γ) (h : zstep tbl z = some z') :
    ∀ a ∈ z'.2.1 ++ z'.2.2, a = 0 ∨ a ∈ Γ := by
  obtain ⟨st, L, R⟩ := z
  have hL : ∀ a ∈ L, a = 0 ∨ a ∈ Γ := fun a ha => hz a (List.mem_append_left _ ha)
  have hR : ∀ a ∈ R, a = 0 ∨ a ∈ Γ := fun a ha => hz a (List.mem_append_right _ ha)
  have tl : ∀ (l : List Nat), (∀ a ∈ l, a = 0 ∨ a ∈ Γ) → ∀ a ∈ l.tail, a = 0 ∨ a ∈ Γ :=
    fun l hl a ha => hl a (List.mem_of_mem_tail ha)
  have hd : ∀ (l : List Nat), (∀ a ∈ l, a = 0 ∨ a ∈ Γ) → (l.headD 0 = 0 ∨ l.headD 0 ∈ Γ) := by
    intro l hl; cases l with
    | nil => exact Or.inl rfl
    | cons x l => exact hl x (by simp)
  rw [zstep_eq] at h
  cases hf : find? tbl st (R.headD 0) with
  | none => rw [hf] at h; simp at h
  | some r =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hr := ht r (find?_spec hf).1
    cases hdr : r.d with
    | L =>
      have key : mv (rhs r) (st, L, R) = (r.q, L.tail, L.headD 0 :: r.t :: R.tail) := by
        simp [mv, rhs, dnum, hdr]
      rw [key]
      show ∀ a ∈ L.tail ++ (L.headD 0 :: r.t :: R.tail), a = 0 ∨ a ∈ Γ
      rw [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨tl L hL, hd L hL, hr, tl R hR⟩
    | Z =>
      have key : mv (rhs r) (st, L, R) = (r.q, L, r.t :: R.tail) := by
        simp [mv, rhs, dnum, hdr]
      rw [key]
      show ∀ a ∈ L ++ (r.t :: R.tail), a = 0 ∨ a ∈ Γ
      rw [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨hL, hr, tl R hR⟩
    | R =>
      have key : mv (rhs r) (st, L, R) = (r.q, r.t :: L, R.tail) := by
        simp [mv, rhs, dnum, hdr]
      rw [key]
      show ∀ a ∈ (r.t :: L) ++ R.tail, a = 0 ∨ a ∈ Γ
      rw [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨hr, hL⟩, tl R hR⟩

/-! ### 入る規則の無い状態を除く -/

theorem zstep_dropFrom (tbl : List Quint) {e : Nat} {z : ZID} (hz : z.1 ≠ e) :
    zstep (dropFrom e tbl) z = zstep tbl z := by
  rw [zstep_eq, zstep_eq, find?_dropFrom tbl _ hz]

/-- e へ入る規則が無ければ、e 以外の状態から始めた実行は `dropFrom e tbl` の実行と一致する。 -/
theorem zrun_dropFrom {tbl : List Quint} {e : Nat} (hno : ∀ r ∈ tbl, r.q ≠ e) :
    ∀ n (z : ZID), z.1 ≠ e → zrun (dropFrom e tbl) n z = zrun tbl n z := by
  intro n
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    simp only [zrun]
    rw [zstep_dropFrom tbl hz]
    cases h : zstep tbl z with
    | none => rfl
    | some z' =>
      obtain ⟨r, hr, _, hq⟩ := zstep_st h
      exact ih z' (by rw [hq]; exact hno r hr)

/-- 4 状態 2 記号の表から、入る規則の無い状態 e を除くと 3 状態 2 記号の RTM。 -/
theorem rtm32_dropFrom {tbl : List Quint} {qs : List Nat} {σ : Nat} (H : RTMMN tbl qs [0, σ])
    (hlen : qs.length = 4) {e : Nat} (he : e ∈ qs) :
    ∃ a b c, RTM32 (dropFrom e tbl) a b c σ := by
  have h3 : (qs.erase e).length = 3 := by rw [List.length_erase_of_mem he, hlen]
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp h3
  have hnd : (qs.erase e).Nodup := H.qnd.erase e
  rw [habc] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hab, hac⟩, hbc⟩ := hnd
  have hσ : σ ≠ 0 := by
    have := H.snd
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at this
    exact fun h => this h.symm
  refine ⟨a, b, c, ⟨allPairs_filter _ _ _ H.det, allPairs_filter _ _ _ H.rev, hab, hac, hbc,
    fun r hr => ?_, hσ, fun r hr => ?_⟩⟩
  · obtain ⟨hm, hp⟩ := List.mem_filter.mp hr
    have hne : r.p ≠ e := by simpa using hp
    have := (List.mem_erase_of_ne hne).mpr (H.src r hm)
    rw [habc] at this
    simpa using this
  · have := H.sym r (List.mem_filter.mp hr).1
    simpa using this

/-! ### 群 A -/

/-- **4 状態 2 記号の RTM で、入る規則の無い状態がある表の停止問題は、U の ID の上で計算可能**。 -/
theorem four_halting_computable_A {tbl : List Quint} {qs : List Nat} {σ : Nat} (H : RTMMN tbl qs [0, σ])
    (hlen : qs.length = 4) {e : Nat} (he : e ∈ qs) (hno : ∀ r ∈ tbl, r.q ≠ e) :
    ∃ f : ZID → Bool, Computable f ∧
      ∀ z, (∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ [σ]) → (ZHalts tbl z ↔ f z = true) := by
  obtain ⟨a, b, c, H3⟩ := rtm32_dropFrom H hlen he
  obtain ⟨f3, hf3c, hf3⟩ := three_halting_computable_all H3
  refine ⟨fun z => match zstep tbl z with | none => true | some z' => f3 z', ?_, ?_⟩
  · have := Computable.option_casesOn (zstep_primrec tbl).to_comp (Computable.const true)
      (hf3c.comp Computable.snd).to₂
    exact this.of_eq fun z => by cases zstep tbl z <;> rfl
  · intro z hz
    rw [ZHalts_step]
    cases h : zstep tbl z with
    | none => simp [h]
    | some z' =>
      simp only [h]
      obtain ⟨r, hr, _, hq⟩ := zstep_st h
      have hz' : z'.1 ≠ e := by rw [hq]; exact hno r hr
      have hsym : ∀ r ∈ tbl, r.t = 0 ∨ r.t ∈ [σ] := fun r hr => by
        have := (H.sym r hr).2; simpa using this
      rw [← hf3 z' (zstep_sym hsym hz h)]
      constructor
      · rintro ⟨n, hn⟩; exact ⟨n, by rw [zrun_dropFrom hno n z' hz']; exact hn⟩
      · rintro ⟨n, hn⟩; exact ⟨n, by rw [← zrun_dropFrom hno n z' hz']; exact hn⟩

/-- **定理（群 A）: 入る規則の無い状態がある 4 状態 2 記号の RTM は万能でない**（Morita Def. 7.1、
    U の記号集合 {0, σ} の上の ID への符号化）。 -/
theorem no_four_two_URTM_A {tbl : List Quint} {qs : List Nat} {σ : Nat} (H : RTMMN tbl qs [0, σ])
    (hlen : qs.length = 4) {e : Nat} (he : e ∈ qs) (hno : ∀ r ∈ tbl, r.q ≠ e) :
    ¬ IsUTM_MoritaOver tbl [σ] :=
  not_UTM_of_halting_computable (four_halting_computable_A H hlen he hno)

/-! ### 正規形の上の判定への橋 -/

theorem find?_of_mem_det' : ∀ {tbl : List Quint} {r : Quint}, deterministic tbl = true → r ∈ tbl →
    find? tbl r.p r.s = some r := by
  intro tbl
  induction tbl with
  | nil => intro r _ h; cases h
  | cons x xs ih =>
    intro r hdet hr
    have hd : (xs.all (detPair x) && allPairs detPair xs) = true := hdet
    rw [Bool.and_eq_true, List.all_eq_true] at hd
    unfold find?
    rw [List.find?_cons]
    by_cases hrx : r = x
    · subst hrx; simp
    · have hr' : r ∈ xs := by
        rcases List.mem_cons.mp hr with h | h
        · exact absurd h hrx
        · exact h
      have hxr := hd.1 r hr'
      have hne : (x.p == r.p && x.s == r.s) = false := by
        unfold detPair at hxr
        cases h1 : (x.p == r.p) <;> cases h2 : (x.s == r.s) <;> simp_all
      rw [hne]
      exact ih hd.2 hr'

/-- 正規形の表で状態 e（< m）に入る規則が無ければ、元の表で qs[e] に入る規則は無い。 -/
theorem noEntry_of_normTM {tbl : List Quint} {qs syms : List Nat} (H : RTMMN tbl qs syms)
    {e : Nat} (he : e < qs.length) (hno : ∀ r ∈ normTM qs syms tbl, r.q ≠ e) :
    ∀ r ∈ tbl, r.q ≠ qs.getD e 0 := by
  intro r hr hq
  have hp := stM_lt_iff.mpr (H.src r hr)
  have hs := symM_lt (H.sym r hr).1
  have hqe : stM qs r.q = e := by rw [hq]; exact stM_qOfM H he
  have hfind : find? tbl (qOfM qs (stM qs r.p)) (symOfM syms (symM syms r.s)) = some r := by
    rw [qOfM_stM hp, symOfM_symM (H.sym r hr).1]; exact find?_of_mem_det' H.det hr
  have hcode : codeOfM qs syms tbl (stM qs r.p) (symM syms r.s) =
      1 + syms.length * e + symM syms r.t := by
    unfold codeOfM; rw [hfind]; simp only; rw [hqe, if_pos he]
  have hf := find?_normTM H hp hs
  rw [hcode, if_neg (by omega)] at hf
  have hm := (find?_spec hf).1
  apply hno _ hm
  have ht := symM_lt (H.sym r hr).2
  show (1 + syms.length * e + symM syms r.t - 1) / syms.length = e
  rw [show 1 + syms.length * e + symM syms r.t - 1 = e * syms.length + symM syms r.t by
    rw [Nat.mul_comm]; omega]
  exact (divmod_eq (syms_pos H) ht).1

/-- 正規形の表 (es, D)（4 状態 2 記号）に、入る規則の無い状態がある（群 A）。 -/
def grpA42 (es : List Nat) (D : List Dir) : Bool :=
  (List.range 4).any fun e => noEntry (realizeMN 2 es D) e

/-- **群 A（正規形で判定）**: 正規形が `grpA42` に当たる 4 状態 2 記号の RTM は万能でない。 -/
theorem no_four_two_URTM_grpA {tbl : List Quint} {qs : List Nat} {σ : Nat} (H : RTMMN tbl qs [0, σ])
    (hlen : qs.length = 4) (hA : grpA42 (absCodesM qs [0, σ] tbl) (absDirsM qs tbl) = true) :
    ¬ IsUTM_MoritaOver tbl [σ] := by
  obtain ⟨e, he, hno⟩ := List.any_eq_true.mp hA
  have he4 : e < qs.length := by rw [hlen]; exact List.mem_range.mp he
  refine no_four_two_URTM_A H hlen (e := qs.getD e 0) (getD_mem he4) ?_
  exact noEntry_of_normTM H he4 (noEntry_spec hno)

end URTM.Meta

#print axioms URTM.Meta.no_four_two_URTM_A
#print axioms URTM.Meta.no_four_two_URTM_grpA
