/-
  小さい RTM の停止問題の決定可能性: **任意の表から正規形の表への帰着を m 状態 n 記号へ一般化**。**手書き**。

  `ThreeNorm.lean`（(3,2) 版）の一般化。決定的・可逆な五つ組の表 `RTMMN tbl qs syms`
  （働く状態は重複の無い並び `qs`、記号は重複の無い並び `syms` で先頭が空白 0）を、
  状態の付け替え（qs の i 番目 ↦ i、それ以外 ↦ m）と記号の付け替え（syms の j 番目 ↦ j）で
  正規形の表 `realizeMN n (absCodesM …) (absDirsM …)` に移す（m = qs.length, n = syms.length）。
  働かない状態へ入る規則は、正規形では「規則が無い」にする（どちらも高々 1 歩の差で止まる）。

    * `halts_normM` : 記号が syms に入る配置について、元の表が止まる ⟺ 正規形の表が止まる
    * `absCodesM_len` / `absCodesM_le` / `absCodesM_ext` : 正規形の符号は長さ m·n、m·n 以下で、
      0 でないものは重ならない（可逆性）。よって `enumAux (m·n+1)` の列挙に載る
-/
import URTM.SmallEnum

namespace URTM.Small
open URTM URTM.TwoState URTM.Three

/-- **m 状態 n 記号の RTM**（Morita Def. 5.4 の決定性・可逆性。停止用の疑似状態は数えない）。
    五つ組はどれも `qs` のどれかから出る（入る先は任意）。記号は `syms` のどれかで、先頭が空白 0。 -/
structure RTMMN (tbl : List Quint) (qs syms : List Nat) : Prop where
  det : deterministic tbl = true
  rev : reversible tbl = true
  qnd : qs.Nodup
  snd : syms.Nodup
  b0 : syms.head? = some 0
  src : ∀ r ∈ tbl, r.p ∈ qs
  sym : ∀ r ∈ tbl, r.s ∈ syms ∧ r.t ∈ syms

/-! ### 並びの番号 -/

theorem getD_idxOf {l : List Nat} {a : Nat} (h : a ∈ l) : l.getD (l.idxOf a) 0 = a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.idxOf_cons]
    by_cases hb : b = a
    · simp [hb]
    · have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      have hbe : (b == a) = false := by simp [hb]
      rw [hbe]
      simpa using ih ha

theorem idxOf_getD {l : List Nat} (hnd : l.Nodup) {i : Nat} (hi : i < l.length) :
    l.idxOf (l.getD i 0) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b l ih =>
    obtain ⟨hb, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have hmem : l.getD i 0 ∈ l := getD_mem hi'
      have hne : (b == l.getD i 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact hb (h ▸ hmem)
      simp only [List.getD_cons_succ]
      rw [List.idxOf_cons, hne, cond_false, ih hnd' hi']

theorem getD_map_lt {α : Type} (f : Nat → α) (d : α) {l : List Nat} {i : Nat} (hi : i < l.length) :
    (l.map f).getD i d = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

theorem divmod_eq {n : Nat} (hn : 0 < n) {i s : Nat} (hs : s < n) :
    (i * n + s) / n = i ∧ (i * n + s) % n = s :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hs, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]⟩

theorem lt_mul_of {m n i s : Nat} (hi : i < m) (hs : s < n) : i * n + s < m * n := by
  have : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  omega

/-! ### 正規形の表の表引き -/

/-- 正規形の表は、欄 (i, s) で、その欄の符号の規則を返す（符号 0 なら無し）。 -/
theorem find?_realizeMN {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) {i s : Nat} (hi : i < m) (hs : s < n) :
    find? (realizeMN n es D) i s =
      if es.getD (i * n + s) 0 = 0 then none else
        some ⟨i, s, (es.getD (i * n + s) 0 - 1) % n,
          D.getD ((es.getD (i * n + s) 0 - 1) / n) Dir.L, (es.getD (i * n + s) 0 - 1) / n⟩ := by
  obtain ⟨hdv, hmd⟩ := divmod_eq (i := i) hn hs
  have hk : i * n + s < es.length := by rw [hlen]; exact lt_mul_of hi hs
  -- 欄 (i, s) に当たる表の要素は、番号 i·n+s の欄から来たもの
  have honly : ∀ r ∈ realizeMN n es D, r.p = i → r.s = s → r ∈ quintMN n D (i * n + s) (es.getD (i * n + s) 0) := by
    intro r hr hp hs'
    obtain ⟨k, _, hq⟩ := mem_realizeMN hr
    obtain ⟨hp', hs'', _⟩ := mem_quintMN hq
    have hk' : k = i * n + s := by
      have := Nat.div_add_mod k n
      rw [← hp', hp, ← hs'', hs'] at this
      rw [← this, Nat.mul_comm]
    subst hk'
    exact hq
  split
  · rename_i h0
    cases hf : find? (realizeMN n es D) i s with
    | none => rfl
    | some r =>
      obtain ⟨hm, hp, hs'⟩ := find?_spec hf
      have := honly r hm hp hs'
      unfold quintMN at this
      rw [if_pos h0] at this
      simp at this
  · rename_i h0
    have hmem : (⟨i, s, (es.getD (i * n + s) 0 - 1) % n,
        D.getD ((es.getD (i * n + s) 0 - 1) / n) Dir.L, (es.getD (i * n + s) 0 - 1) / n⟩ : Quint) ∈
        realizeMN n es D := by
      unfold realizeMN
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨i * n + s, hk, ?_⟩
      unfold quintMN
      rw [if_neg h0]
      simp only [List.mem_singleton, hdv, hmd]
    obtain ⟨r', hr'⟩ := find?_some_of_mem hmem
    rw [hr']
    obtain ⟨hm, hp, hs'⟩ := find?_spec hr'
    have := honly r' hm hp hs'
    unfold quintMN at this
    rw [if_neg h0] at this
    simp only [List.mem_singleton] at this
    rw [this, hdv, hmd]

/-! ### 付け替え -/

section
variable (qs syms : List Nat)

def stM (x : Nat) : Nat := qs.idxOf x
def symM (y : Nat) : Nat := syms.idxOf y
def qOfM (i : Nat) : Nat := qs.getD i 0
def symOfM (s : Nat) : Nat := syms.getD s 0

/-- 正規形の欄 (i, s) の符号。 -/
def codeOfM (tbl : List Quint) (i s : Nat) : Nat :=
  match find? tbl (qOfM qs i) (symOfM syms s) with
  | none => 0
  | some r => if stM qs r.q < qs.length then 1 + syms.length * stM qs r.q + symM syms r.t else 0

def absCodesM (tbl : List Quint) : List Nat :=
  (List.range (qs.length * syms.length)).map fun k =>
    codeOfM qs syms tbl (k / syms.length) (k % syms.length)

/-- 状態 q へ入るときの向き（入る五つ組が無ければ L。使われない）。 -/
def dirOfQM (tbl : List Quint) (q : Nat) : Dir :=
  match tbl.find? (fun r => r.q == q) with
  | some r => r.d
  | none => Dir.L

def absDirsM (tbl : List Quint) : List Dir := qs.map (dirOfQM tbl)

def normCM (c : QConf) : QConf := ⟨stM qs c.st, c.pos, fun x => symM syms (c.tape x)⟩

/-- 正規形の表。 -/
abbrev normTM (tbl : List Quint) : List Quint :=
  realizeMN syms.length (absCodesM qs syms tbl) (absDirsM qs tbl)

end

section
variable {tbl : List Quint} {qs syms : List Nat} (H : RTMMN tbl qs syms)
include H

theorem zero_mem_syms : 0 ∈ syms := by
  have := H.b0
  cases syms with
  | nil => simp at this
  | cons a l => simp at this; simp [this]

theorem syms_pos : 0 < syms.length := List.length_pos_of_mem (zero_mem_syms H)

theorem symM_zero : symM syms 0 = 0 := by
  have := H.b0
  cases syms with
  | nil => simp at this
  | cons a l => simp at this; subst this; simp [symM]

omit H in
theorem stM_lt_iff {x : Nat} : stM qs x < qs.length ↔ x ∈ qs := List.idxOf_lt_length_iff

omit H in
theorem qOfM_stM {x : Nat} (hx : stM qs x < qs.length) : qOfM qs (stM qs x) = x :=
  getD_idxOf (stM_lt_iff.mp hx)

theorem stM_qOfM {i : Nat} (hi : i < qs.length) : stM qs (qOfM qs i) = i := idxOf_getD H.qnd hi

omit H in
theorem symM_lt {y : Nat} (hy : y ∈ syms) : symM syms y < syms.length :=
  List.idxOf_lt_length_iff.mpr hy

omit H in
theorem symOfM_symM {y : Nat} (hy : y ∈ syms) : symOfM syms (symM syms y) = y := getD_idxOf hy

omit H in
theorem symM_inj {y y' : Nat} (hy : y ∈ syms) (hy' : y' ∈ syms) (h : symM syms y = symM syms y') :
    y = y' := by
  rw [← symOfM_symM hy, ← symOfM_symM hy', h]

theorem symM_symOfM {s : Nat} (hs : s < syms.length) : symM syms (symOfM syms s) = s :=
  idxOf_getD H.snd hs

theorem dirOfQ_eqM {r : Quint} (hr : r ∈ tbl) : dirOfQM tbl r.q = r.d := by
  unfold dirOfQM
  cases hf : tbl.find? (fun x => x.q == r.q) with
  | none =>
    have := List.find?_eq_none.mp hf r hr
    simp at this
  | some r' =>
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [beq_iff_eq] at hq
    exact same_next_state_same_dir H.rev hm hr hq

theorem tape_ok_writeM {c : QConf} (hc : ∀ x, c.tape x ∈ syms) {r : Quint} (hr : r ∈ tbl) :
    ∀ x, write c.tape c.pos r.t x ∈ syms := by
  intro x; unfold write; split
  · exact (H.sym r hr).2
  · exact hc x

theorem codeOfM_le (i s : Nat) : codeOfM qs syms tbl i s ≤ qs.length * syms.length := by
  unfold codeOfM
  split
  · omega
  · rename_i r hf
    have hr := (find?_spec hf).1
    split
    · rename_i hlt
      have ht := symM_lt (H.sym r hr).2
      have : (stM qs r.q + 1) * syms.length ≤ qs.length * syms.length :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul, Nat.mul_comm] at this
      omega
    · omega

omit H in
theorem absCodesM_len : (absCodesM qs syms tbl).length = qs.length * syms.length := by
  simp [absCodesM]

theorem absCodesM_le : ∀ c ∈ absCodesM qs syms tbl, c ≤ qs.length * syms.length := by
  intro c hc
  simp only [absCodesM, List.mem_map] at hc
  obtain ⟨k, _, rfl⟩ := hc
  exact codeOfM_le H _ _

theorem absCodesM_getD {i s : Nat} (hi : i < qs.length) (hs : s < syms.length) :
    (absCodesM qs syms tbl).getD (i * syms.length + s) 0 = codeOfM qs syms tbl i s := by
  obtain ⟨hdv, hmd⟩ := divmod_eq (i := i) (syms_pos H) hs
  have hk : i * syms.length + s < (List.range (qs.length * syms.length)).length := by
    rw [List.length_range]; exact lt_mul_of hi hs
  unfold absCodesM
  rw [getD_map_lt _ _ hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem_range]
  simp only [Option.getD_some, hdv, hmd]

theorem absDirsM_getD {r : Quint} (hr : r ∈ tbl) (hq : stM qs r.q < qs.length) :
    (absDirsM qs tbl).getD (stM qs r.q) Dir.L = r.d := by
  unfold absDirsM
  rw [getD_map_lt _ _ hq]
  show dirOfQM tbl (qOfM qs (stM qs r.q)) = r.d
  rw [qOfM_stM hq]
  exact dirOfQ_eqM H hr

theorem find?_normTM {i s : Nat} (hi : i < qs.length) (hs : s < syms.length) :
    find? (normTM qs syms tbl) i s =
      if codeOfM qs syms tbl i s = 0 then none else
        some ⟨i, s, (codeOfM qs syms tbl i s - 1) % syms.length,
          (absDirsM qs tbl).getD ((codeOfM qs syms tbl i s - 1) / syms.length) Dir.L,
          (codeOfM qs syms tbl i s - 1) / syms.length⟩ := by
  rw [find?_realizeMN _ (syms_pos H) (absCodesM_len) hi hs, absCodesM_getD H hi hs]

/-- **1 歩の対応**。 -/
theorem step_normM (c : QConf) (hc : ∀ x, c.tape x ∈ syms) :
    (qstep tbl c = none ∧ qstep (normTM qs syms tbl) (normCM qs syms c) = none) ∨
    (∃ c', qstep tbl c = some c' ∧ qstep tbl c' = none ∧
      qstep (normTM qs syms tbl) (normCM qs syms c) = none) ∨
    (∃ c', qstep tbl c = some c' ∧
      qstep (normTM qs syms tbl) (normCM qs syms c) = some (normCM qs syms c') ∧
      ∀ x, c'.tape x ∈ syms) := by
  have hn := syms_pos H
  -- 働く状態以外からは規則が無い
  have noRule : ∀ (x : QConf), x.st ∉ qs → qstep tbl x = none := by
    intro x hx
    unfold qstep
    cases hf : find? tbl x.st (x.tape x.pos) with
    | none => rfl
    | some r =>
      obtain ⟨hm, hp, _⟩ := find?_spec hf
      exact absurd (hp ▸ H.src r hm) hx
  have hnormSt : (normCM qs syms c).st = stM qs c.st := rfl
  by_cases hw : c.st ∈ qs
  · have hlt : stM qs c.st < qs.length := stM_lt_iff.mpr hw
    have hqi : qOfM qs (stM qs c.st) = c.st := qOfM_stM hlt
    have hv : c.tape c.pos ∈ syms := hc c.pos
    have hs2 : symM syms (c.tape c.pos) < syms.length := symM_lt hv
    have hsv : symOfM syms (symM syms (c.tape c.pos)) = c.tape c.pos := symOfM_symM hv
    have hreadN : (normCM qs syms c).tape (normCM qs syms c).pos = symM syms (c.tape c.pos) := rfl
    have hcode : codeOfM qs syms tbl (stM qs c.st) (symM syms (c.tape c.pos)) =
        (match find? tbl c.st (c.tape c.pos) with
         | none => 0
         | some r => if stM qs r.q < qs.length then
             1 + syms.length * stM qs r.q + symM syms r.t else 0) := by
      unfold codeOfM; rw [hqi, hsv]
    have hfN := find?_normTM H hlt hs2
    unfold qstep
    rw [hreadN, hnormSt, hfN, hcode]
    cases hf : find? tbl c.st (c.tape c.pos) with
    | none =>
      left
      simp
    | some r =>
      obtain ⟨hm, hp, hs⟩ := find?_spec hf
      simp only
      by_cases hrq : stM qs r.q < qs.length
      · -- 働く状態へ入る
        right; right
        rw [if_pos hrq]
        refine ⟨_, rfl, ?_, tape_ok_writeM H hc hm⟩
        have ht2 := symM_lt (H.sym r hm).2
        rw [if_neg (by omega)]
        have hj : (1 + syms.length * stM qs r.q + symM syms r.t - 1) / syms.length = stM qs r.q := by
          rw [show 1 + syms.length * stM qs r.q + symM syms r.t - 1 =
            stM qs r.q * syms.length + symM syms r.t by rw [Nat.mul_comm]; omega]
          exact (divmod_eq hn ht2).1
        have ht : (1 + syms.length * stM qs r.q + symM syms r.t - 1) % syms.length = symM syms r.t := by
          rw [show 1 + syms.length * stM qs r.q + symM syms r.t - 1 =
            stM qs r.q * syms.length + symM syms r.t by rw [Nat.mul_comm]; omega]
          exact (divmod_eq hn ht2).2
        rw [hj, ht, absDirsM_getD H hm hrq]
        show some _ = some (normCM qs syms _)
        unfold normCM
        congr 1
        congr 1
        funext x
        unfold write
        by_cases hx : x = c.pos <;> simp [hx]
      · -- 働かない状態へ入る: 正規形は規則無し、元の表は次の 1 歩で止まる
        right; left
        rw [if_neg hrq]
        refine ⟨_, rfl, noRule _ ?_, by simp⟩
        show r.q ∉ qs
        exact fun h => hrq (stM_lt_iff.mpr h)
  · left
    refine ⟨noRule c hw, ?_⟩
    unfold qstep
    cases hf : find? (normTM qs syms tbl) (normCM qs syms c).st _ with
    | none => rfl
    | some r =>
      obtain ⟨hm, hp, _⟩ := find?_spec hf
      have := (realizeMN_props hn (absCodesM_len) (absCodesM_le H) hm).1
      rw [hp, hnormSt] at this
      exact absurd (stM_lt_iff.mp this) hw

/-- **元の表が止まる ⟺ 正規形の表が止まる**（記号が syms に入る配置で）。 -/
theorem halts_normM (c : QConf) (hc : ∀ x, c.tape x ∈ syms) :
    QHalts tbl c ↔ QHalts (normTM qs syms tbl) (normCM qs syms c) := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero => simp [qrun] at hk
    | succ k ih =>
      rcases step_normM H c hc with ⟨_, h2⟩ | ⟨_, _, _, h2⟩ | ⟨c', h1, h2, hc'⟩
      · exact ⟨1, qrun_succ_none _ 0 h2⟩
      · exact ⟨1, qrun_succ_none _ 0 h2⟩
      · rw [qrun_succ_some _ k h1] at hk
        obtain ⟨j, hj⟩ := ih c' hc' hk
        exact ⟨j + 1, by rw [qrun_succ_some _ j h2]; exact hj⟩
  · rintro ⟨k, hk⟩
    induction k generalizing c with
    | zero => simp [qrun] at hk
    | succ k ih =>
      rcases step_normM H c hc with ⟨h1, _⟩ | ⟨c', h1, h1', _⟩ | ⟨c', h1, h2, hc'⟩
      · exact ⟨1, qrun_succ_none _ 0 h1⟩
      · exact ⟨2, by rw [qrun_succ_some _ 1 h1, qrun_succ_none _ 0 h1']⟩
      · rw [qrun_succ_some _ k h2] at hk
        obtain ⟨j, hj⟩ := ih c' hc' hk
        exact ⟨j + 1, by rw [qrun_succ_some _ j h1]; exact hj⟩

/-! ### 符号の重なり（全列挙に載ること） -/

/-- 0 でない符号は欄ごとに異なる（可逆性）。 -/
theorem codeOfM_inj {i s i' s' : Nat} (hi : i < qs.length) (hs : s < syms.length)
    (hi' : i' < qs.length) (hs' : s' < syms.length)
    (hne : codeOfM qs syms tbl i s ≠ 0)
    (heq : codeOfM qs syms tbl i s = codeOfM qs syms tbl i' s') : i = i' ∧ s = s' := by
  have hn := syms_pos H
  unfold codeOfM at hne heq
  cases hf : find? tbl (qOfM qs i) (symOfM syms s) with
  | none => rw [hf] at hne; exact absurd rfl hne
  | some r =>
    cases hf' : find? tbl (qOfM qs i') (symOfM syms s') with
    | none => rw [hf, hf'] at heq; rw [hf] at hne; simp only at heq hne; omega
    | some r' =>
      rw [hf, hf'] at heq; rw [hf] at hne
      simp only at heq hne
      obtain ⟨hm, hp, hs1⟩ := find?_spec hf
      obtain ⟨hm', hp', hs1'⟩ := find?_spec hf'
      have ht := symM_lt (H.sym r hm).2
      have ht' := symM_lt (H.sym r' hm').2
      by_cases h1 : stM qs r.q < qs.length
      · rw [if_pos h1] at heq
        by_cases h2 : stM qs r'.q < qs.length
        · rw [if_pos h2] at heq
          have he : stM qs r.q * syms.length + symM syms r.t =
              stM qs r'.q * syms.length + symM syms r'.t := by
            rw [Nat.mul_comm, Nat.mul_comm (stM qs r'.q)]; omega
          have hq : stM qs r.q = stM qs r'.q := by
            rw [← (divmod_eq (i := stM qs r.q) hn ht).1, he, (divmod_eq hn ht').1]
          have htt : symM syms r.t = symM syms r'.t := by
            rw [← (divmod_eq (i := stM qs r.q) hn ht).2, he, (divmod_eq hn ht').2]
          have hqq : r.q = r'.q := by rw [← qOfM_stM h1, ← qOfM_stM h2, hq]
          have htq : r.t = r'.t := symM_inj (H.sym r hm).2 (H.sym r' hm').2 htt
          have hrr := rule_unique_of_write_next H.rev hm hm' hqq htq
          subst hrr
          have e1 : qOfM qs i = qOfM qs i' := by rw [← hp, hp']
          have e2 : symOfM syms s = symOfM syms s' := by rw [← hs1, hs1']
          constructor
          · have := congrArg (stM qs) e1
            rwa [stM_qOfM H hi, stM_qOfM H hi'] at this
          · have := congrArg (symM syms) e2
            rwa [symM_symOfM H hs, symM_symOfM H hs'] at this
        · rw [if_neg h2] at heq; omega
      · rw [if_neg h1] at hne; exact absurd rfl hne

omit H in
/-- 重ならない並びは列挙に載る。 -/
theorem ext_of_pairwise {C : Nat} : ∀ (l pre : List Nat), (∀ c ∈ l, c < C) →
    l.Pairwise (fun a b => a ≠ 0 → a ≠ b) → (∀ c ∈ l, c ≠ 0 → c ∉ pre) → Ext C pre l := by
  intro l
  induction l with
  | nil => intro pre _ _ _; exact Ext.nil pre
  | cons c l ih =>
    intro pre hC hP hD
    obtain ⟨hc, hl⟩ := List.pairwise_cons.mp hP
    refine Ext.cons pre c l (hC c (by simp)) ?_ (ih _ (fun x hx => hC x (by simp [hx])) hl ?_)
    · unfold fresh
      by_cases h0 : c = 0
      · simp [h0]
      · have := hD c (by simp) h0
        simp [this]
    · intro x hx hx0
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨hD x (by simp [hx]) hx0, ?_⟩
      intro hxc
      subst hxc
      exact hc x hx hx0 rfl

theorem absCodesM_ext : Ext (qs.length * syms.length + 1) [] (absCodesM qs syms tbl) := by
  have hn := syms_pos H
  refine ext_of_pairwise _ _ (fun c hc => Nat.lt_succ_of_le (absCodesM_le H c hc)) ?_ (by simp)
  unfold absCodesM
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  intro a b ha hb hab h0 heq
  have ha' := List.mem_range.mp ha
  have hb' := List.mem_range.mp hb
  have hmn : ∀ k, k < qs.length * syms.length → k / syms.length < qs.length := fun k hk =>
    (Nat.div_lt_iff_lt_mul hn).mpr hk
  obtain ⟨e1, e2⟩ := codeOfM_inj H (hmn a ha') (Nat.mod_lt _ hn) (hmn b hb') (Nat.mod_lt _ hn) h0 heq
  apply hab
  rw [← Nat.div_add_mod a syms.length, ← Nat.div_add_mod b syms.length, e1, e2]

omit H in
theorem absDirsM_mem : absDirsM qs tbl ∈ dirsAll qs.length := by
  have := mem_dirsAll (absDirsM qs tbl)
  unfold absDirsM at this ⊢
  rwa [List.length_map] at this

/-! ### 配置の付け替え -/

omit H in
theorem normCM_tape_lt {c : QConf} (hc : ∀ x, c.tape x ∈ syms) :
    ∀ x, (normCM qs syms c).tape x < syms.length := fun x => symM_lt (hc x)

theorem normCM_blank {c : QConf} {x : Int} (h : c.tape x = 0) : (normCM qs syms c).tape x = 0 := by
  show symM syms (c.tape x) = 0
  rw [h]; exact symM_zero H

/-- **まとめ**: どの (m, n) の表も、列挙 `enumAux (m·n+1) f (m·n) []` と向き `dirsAll m` のどれかの
    正規形の表に、停止を保って移る。 -/
theorem norm_enumerated (f : List Nat → List Dir → Bool)
    (hall : (dirsAll qs.length).all (fun D =>
      enumAux (qs.length * syms.length + 1) (fun es => f es D) (qs.length * syms.length) []) = true) :
    f (absCodesM qs syms tbl) (absDirsM qs tbl) = true := by
  have hD := List.all_eq_true.mp hall (absDirsM qs tbl) (absDirsM_mem (tbl := tbl) (qs := qs))
  have := enumAux_sound (f := fun es => f es (absDirsM qs tbl)) _ [] (absCodesM_ext H)
    (by rw [absCodesM_len]; exact hD)
  simpa using this

end

end URTM.Small

#print axioms URTM.Small.halts_normM
#print axioms URTM.Small.norm_enumerated
