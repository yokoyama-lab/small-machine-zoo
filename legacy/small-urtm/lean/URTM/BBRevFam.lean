/-
  BB_rev(2,m) の下界を与える族 2 の歩数を、**すべての m ≥ 4** で示す（`docs/14` §5、台帳 R-urtm-29、
  論文 Proposition `prop:fam2`）。
  2026-10-24。**手書き**。

  族 2（bbchallenge の記法。A = 状態 0、B = 状態 1）:
    `1RB 3LA 4LA … (m−1)LA (m−1)RB ---  _  1LA 2LA 0RB 2RB 3RB … (m−2)RB`
  すなわち A0→1RB、A(s)→(s+2)LA（s = 1..m−3）、A(m−2)→(m−1)RB、A(m−1) は未定義（停止）、
  B0→1LA、B1→2LA、B2→0RB、B(s)→(s−1)RB（s = 3..m−1）。

  ここで閉じるもの:
    * `fam2_reversible`・`fam2_deterministic`・`fam2_closed`・`fam2_noZ`・`fam2_states`・`fam2_case3` :
      表の性質（可逆性・閉包・場合 (iii) は m ≥ 3、ほかはすべての m）。
    * `fam2_haltRun` : m ≥ 4 なら、空白テープ・位置 0・状態 A から、移動 2m² − 6m + 4 回のあと
      停止する（`QHaltRun`。bbchallenge の数え方では停止の 1 歩を足して 2m² − 6m + 5 歩）。
    * `fam2_halt_at_root` : そのとき停止する配置は、状態 A・セル 0（根）・読む記号 m − 1。
    * `bbrev2_lower` : 存在の形の下界。

  証明の形（紙の「遠征」の再帰を、1 周ごとの正準形に言い換えたもの）:
    周 k（k ≥ 2）の始まりの配置 `C k` は「状態 A、位置 −k、テープは
    セル x（−k < x ≤ 0）に k + 2 + x、セル x（0 < x < k）に k + 1 − x、ほかは 0」。
    `C k` から 4k + 3 歩で `C (k+1)` に移る（`phase`）: A0 で右へ折り返し、B が右へ 2k − 2 セルを
    1 ずつ減らしながら進み、右端の 2 を 0 にして、新しいセル k で B0・A0・B1 と往復してから
    （ここまで 2k + 3 歩で `E k`）、A が左へ 2k セルを 2 ずつ増やしながら戻る。
    最後の周 k = m − 3 だけはセル 0 の記号が m − 2 になるので、A がそこで右へ折り返し、
    右側をもう一往復してセル 0 で記号 m − 1 を読んで止まる（`final_phase`、3k + 3 歩）。
    合計 8 + Σ_{k=2}^{m−4}(4k+3) + (2(m−3)+3) + (3(m−3)+3) = 2m² − 6m + 4（m ≥ 5）。
    m = 4 だけは最初の周で A がセル 0 の記号 2 = m − 2 を読んで右へ折り返すので周の形に乗らない。
    この場合は同じ 1 歩の補題で 12 歩を直接たどる（`fam2_run4`。m を固定した `decide` ではない）。
    有界の検算（m を固定した `decide`）は証明に使っていない（§8 は空虚でないことの確認だけ）。
-/
import URTM.TSDMono

namespace URTM.TwoState

/-- if を割り、矛盾した枝を omega で落とす。 -/
local macro "crush" : tactic =>
  `(tactic| (repeat' (first | omega | split | (subst_vars; omega) | (exfalso; simp_all))))

/-! ## 1. 表 -/

/-- 族 2 の A の行（状態 0 で記号 s を読んだとき）。 -/
def rowA (m s : Nat) : Option Quint :=
  if s = 0 then some ⟨0, 0, 1, Dir.R, 1⟩
  else if s ≤ m - 3 then some ⟨0, s, s + 2, Dir.L, 0⟩
  else if s = m - 2 then some ⟨0, s, m - 1, Dir.R, 1⟩
  else none

/-- 族 2 の B の行（状態 1 で記号 s を読んだとき）。 -/
def rowB (s : Nat) : Option Quint :=
  if s = 0 then some ⟨1, 0, 1, Dir.L, 0⟩
  else if s = 1 then some ⟨1, 1, 2, Dir.L, 0⟩
  else if s = 2 then some ⟨1, 2, 0, Dir.R, 1⟩
  else some ⟨1, s, s - 1, Dir.R, 1⟩

/-- 族 2 の表（A の行を記号 0..m−1 の順に、続いて B の行）。 -/
def fam2 (m : Nat) : List Quint :=
  (List.range m).filterMap (rowA m) ++ (List.range m).filterMap rowB

theorem rowA_cases {m s : Nat} {r : Quint} (h : rowA m s = some r) :
    (s = 0 ∧ r = ⟨0, 0, 1, Dir.R, 1⟩) ∨ (1 ≤ s ∧ s ≤ m - 3 ∧ r = ⟨0, s, s + 2, Dir.L, 0⟩) ∨
    (s = m - 2 ∧ m - 3 < s ∧ r = ⟨0, s, m - 1, Dir.R, 1⟩) := by
  unfold rowA at h
  by_cases h0 : s = 0
  · rw [if_pos h0] at h; exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · rw [if_neg h0] at h
    by_cases h1 : s ≤ m - 3
    · rw [if_pos h1] at h; exact Or.inr (Or.inl ⟨by omega, h1, (Option.some.inj h).symm⟩)
    · rw [if_neg h1] at h
      by_cases h2 : s = m - 2
      · rw [if_pos h2] at h; exact Or.inr (Or.inr ⟨h2, by omega, (Option.some.inj h).symm⟩)
      · rw [if_neg h2] at h; exact absurd h (by simp)

theorem rowB_cases {s : Nat} {r : Quint} (h : rowB s = some r) :
    (s = 0 ∧ r = ⟨1, 0, 1, Dir.L, 0⟩) ∨ (s = 1 ∧ r = ⟨1, 1, 2, Dir.L, 0⟩) ∨
    (s = 2 ∧ r = ⟨1, 2, 0, Dir.R, 1⟩) ∨ (3 ≤ s ∧ r = ⟨1, s, s - 1, Dir.R, 1⟩) := by
  unfold rowB at h
  by_cases h0 : s = 0
  · rw [if_pos h0] at h; exact Or.inl ⟨h0, (Option.some.inj h).symm⟩
  · rw [if_neg h0] at h
    by_cases h1 : s = 1
    · rw [if_pos h1] at h; exact Or.inr (Or.inl ⟨h1, (Option.some.inj h).symm⟩)
    · rw [if_neg h1] at h
      by_cases h2 : s = 2
      · rw [if_pos h2] at h; exact Or.inr (Or.inr (Or.inl ⟨h2, (Option.some.inj h).symm⟩))
      · rw [if_neg h2] at h
        exact Or.inr (Or.inr (Or.inr ⟨by omega, (Option.some.inj h).symm⟩))

/-- 表の規則は、ある記号 s < m について A の行か B の行から来る。 -/
theorem fam2_mem {m : Nat} {r : Quint} (hr : r ∈ fam2 m) :
    ∃ s, s < m ∧ (rowA m s = some r ∨ rowB s = some r) := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inl h⟩
  · obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
    exact ⟨s, List.mem_range.mp hs, Or.inr h⟩

theorem mem_fam2_A {m s : Nat} {r : Quint} (hs : s < m) (h : rowA m s = some r) : r ∈ fam2 m :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs, h⟩)

theorem mem_fam2_B {m s : Nat} {r : Quint} (hs : s < m) (h : rowB s = some r) : r ∈ fam2 m :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨s, List.mem_range.mpr hs, h⟩)

/-! ## 2. 表の性質 -/

theorem allPairs_of_pairwise {f : Quint → Quint → Bool} :
    ∀ {l : List Quint}, l.Pairwise (fun a b => f a b = true) → allPairs f l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro h
    rw [List.pairwise_cons] at h
    show (xs.all (f x) && allPairs f xs) = true
    rw [Bool.and_eq_true, List.all_eq_true]
    exact ⟨h.1, ih h.2⟩

theorem fam2_deterministic {m : Nat} : deterministic (fam2 m) = true := by
  apply allPairs_of_pairwise
  rw [fam2, List.pairwise_append, List.pairwise_filterMap, List.pairwise_filterMap]
  refine ⟨List.pairwise_lt_range.imp ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b hab x hx y hy
    rcases rowA_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases rowA_cases hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [detPair] <;> omega
  · intro a b hab x hx y hy
    rcases rowB_cases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases rowB_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [detPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, ha, hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, hb, hy⟩ := List.mem_filterMap.mp hy
    rw [List.mem_range] at ha hb
    rcases rowA_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases rowB_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [detPair]

theorem fam2_reversible {m : Nat} (hm : 3 ≤ m) : reversible (fam2 m) = true := by
  apply allPairs_of_pairwise
  rw [fam2, List.pairwise_append, List.pairwise_filterMap, List.pairwise_filterMap]
  refine ⟨List.pairwise_lt_range.imp ?_, List.pairwise_lt_range.imp ?_, ?_⟩
  · intro a b hab x hx y hy
    rcases rowA_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases rowA_cases hy with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [revPair] <;> omega
  · intro a b hab x hx y hy
    rcases rowB_cases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases rowB_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [revPair] <;> omega
  · intro x hx y hy
    obtain ⟨a, ha, hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨b, hb, hy⟩ := List.mem_filterMap.mp hy
    rw [List.mem_range] at ha hb
    rcases rowA_cases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    rcases rowB_cases hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [revPair] <;> omega

theorem fam2_closed {m : Nat} (hm : 3 ≤ m) : QClosed (fam2 m) m := by
  intro r hr _
  obtain ⟨s, hs, h | h⟩ := fam2_mem hr
  · rcases rowA_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
  · rcases rowB_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega

theorem fam2_noZ {m : Nat} : ∀ r ∈ fam2 m, r.d ≠ Dir.Z := by
  intro r hr
  obtain ⟨s, _, h | h⟩ := fam2_mem hr
  · rcases rowA_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · rcases rowB_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem fam2_states {m : Nat} : ∀ r ∈ fam2 m, (r.p = 0 ∨ r.p = 1) ∧ (r.q = 0 ∨ r.q = 1) := by
  intro r hr
  obtain ⟨s, _, h | h⟩ := fam2_mem hr
  · rcases rowA_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · rcases rowB_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- 構造定理の場合 (iii) の仮定（qL = 0 = A、qR = 1 = B）。 -/
theorem fam2_case3 {m : Nat} (hm : 3 ≤ m) : Case3 (fam2 m) 0 1 where
  rev := fam2_reversible hm
  ne := by decide
  states := fun r hr => (fam2_states r hr).2
  hasL := ⟨⟨1, 0, 1, Dir.L, 0⟩, mem_fam2_B (s := 0) (by omega) rfl, rfl, rfl⟩
  hasR := ⟨⟨0, 0, 1, Dir.R, 1⟩, mem_fam2_A (s := 0) (by omega) rfl, rfl, rfl⟩

/-! ## 3. 表引き -/

theorem find?_of_mem_det : ∀ {tbl : List Quint} {r : Quint}, deterministic tbl = true → r ∈ tbl →
    URTM.find? tbl r.p r.s = some r := by
  intro tbl
  induction tbl with
  | nil => intro r _ h; cases h
  | cons x xs ih =>
    intro r hdet hr
    have hd : (xs.all (detPair x) && allPairs detPair xs) = true := hdet
    rw [Bool.and_eq_true, List.all_eq_true] at hd
    unfold URTM.find?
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

theorem find?_fam2_A {m s : Nat} (hs : s < m) : URTM.find? (fam2 m) 0 s = rowA m s := by
  cases h : rowA m s with
  | some r =>
    have hrs : r.p = 0 ∧ r.s = s := by
      rcases rowA_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
    have := find?_of_mem_det fam2_deterministic (mem_fam2_A hs h)
    rw [hrs.1, hrs.2] at this
    exact this
  | none =>
    unfold URTM.find?
    rw [List.find?_eq_none]
    intro x hx hpx
    simp only [Bool.and_eq_true, beq_iff_eq] at hpx
    obtain ⟨s', _, h' | h'⟩ := fam2_mem hx
    · have hxs : x.s = s' := by
        rcases rowA_cases h' with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp <;> omega
      rw [hpx.2] at hxs
      rw [hxs, h'] at h
      exact absurd h (by simp)
    · have hxp : x.p = 1 := by
        rcases rowB_cases h' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      omega

theorem find?_fam2_B {m s : Nat} (hs : s < m) : URTM.find? (fam2 m) 1 s = rowB s := by
  cases h : rowB s with
  | some r =>
    have hrs : r.p = 1 ∧ r.s = s := by
      rcases rowB_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
    have := find?_of_mem_det fam2_deterministic (mem_fam2_B hs h)
    rw [hrs.1, hrs.2] at this
    exact this
  | none =>
    exact absurd h (by unfold rowB; split <;> (try split) <;> (try split) <;> simp)

/-! ## 4. 1 歩と掃引 -/

theorem qrun_trans {tbl : List Quint} {a b : Nat} {c d e : QConf}
    (h1 : qrun tbl a c = some d) (h2 : qrun tbl b d = some e) : qrun tbl (a + b) c = some e := by
  rw [qrun_add, h1]; exact h2

theorem qrun_eq {tbl : List Quint} {n : Nat} {c d e : QConf}
    (h : qrun tbl n c = some d) (he : d = e) : qrun tbl n c = some e := by
  rw [h, he]

theorem qrun_one_of_find {tbl : List Quint} {c : QConf} {r : Quint}
    (h : URTM.find? tbl c.st (c.tape c.pos) = some r) :
    qrun tbl 1 c = some ⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ := by
  simp [qrun, qstep, h]

section Steps
variable {m : Nat} {c : QConf}

theorem stepA0 (hm : 3 ≤ m) (hst : c.st = 0) (hs : c.tape c.pos = 0) :
    qrun (fam2 m) 1 c = some ⟨1, c.pos + 1, write c.tape c.pos 1⟩ :=
  qrun_one_of_find (r := ⟨0, 0, 1, Dir.R, 1⟩)
    (by rw [hst, find?_fam2_A (by omega), hs]; rfl)

theorem stepAinc (hm : 3 ≤ m) (s : Nat) (hst : c.st = 0) (hs : c.tape c.pos = s) (h1 : 1 ≤ s)
    (h2 : s ≤ m - 3) :
    qrun (fam2 m) 1 c = some ⟨0, c.pos - 1, write c.tape c.pos (s + 2)⟩ :=
  qrun_one_of_find (r := ⟨0, s, s + 2, Dir.L, 0⟩)
    (by rw [hst, hs, find?_fam2_A (by omega)]; unfold rowA; rw [if_neg (by omega), if_pos h2])

theorem stepAturn (hm : 3 ≤ m) (hst : c.st = 0) (hs : c.tape c.pos = m - 2) :
    qrun (fam2 m) 1 c = some ⟨1, c.pos + 1, write c.tape c.pos (m - 1)⟩ :=
  qrun_one_of_find (r := ⟨0, m - 2, m - 1, Dir.R, 1⟩)
    (by rw [hst, find?_fam2_A (by omega), hs]; unfold rowA
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl])

theorem haltA (hm : 3 ≤ m) (hst : c.st = 0) (hs : c.tape c.pos = m - 1) :
    qstep (fam2 m) c = none := by
  unfold qstep
  rw [hst, find?_fam2_A (by omega), hs]
  unfold rowA
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stepB0 (hm : 3 ≤ m) (hst : c.st = 1) (hs : c.tape c.pos = 0) :
    qrun (fam2 m) 1 c = some ⟨0, c.pos - 1, write c.tape c.pos 1⟩ :=
  qrun_one_of_find (r := ⟨1, 0, 1, Dir.L, 0⟩)
    (by rw [hst, find?_fam2_B (by omega), hs]; rfl)

theorem stepB1 (hm : 3 ≤ m) (hst : c.st = 1) (hs : c.tape c.pos = 1) :
    qrun (fam2 m) 1 c = some ⟨0, c.pos - 1, write c.tape c.pos 2⟩ :=
  qrun_one_of_find (r := ⟨1, 1, 2, Dir.L, 0⟩)
    (by rw [hst, find?_fam2_B (by omega), hs]; rfl)

theorem stepB2 (hm : 3 ≤ m) (hst : c.st = 1) (hs : c.tape c.pos = 2) :
    qrun (fam2 m) 1 c = some ⟨1, c.pos + 1, write c.tape c.pos 0⟩ :=
  qrun_one_of_find (r := ⟨1, 2, 0, Dir.R, 1⟩)
    (by rw [hst, find?_fam2_B (by omega), hs]; rfl)

theorem stepBdec (hm : 3 ≤ m) (s : Nat) (hst : c.st = 1) (hs : c.tape c.pos = s) (h1 : 3 ≤ s)
    (h2 : s ≤ m - 1) :
    qrun (fam2 m) 1 c = some ⟨1, c.pos + 1, write c.tape c.pos (s - 1)⟩ :=
  qrun_one_of_find (r := ⟨1, s, s - 1, Dir.R, 1⟩)
    (by rw [hst, hs, find?_fam2_B (by omega)]; unfold rowB
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])

end Steps

/-- B の右への掃引: 記号 3..m−1 のセルを 1 ずつ減らしながら n セル進む。 -/
theorem sweepR {m : Nat} (hm : 3 ≤ m) : ∀ (n : Nat) (c : QConf), c.st = 1 →
    (∀ x, c.pos ≤ x → x < c.pos + n → 3 ≤ c.tape x ∧ c.tape x ≤ m - 1) →
    qrun (fam2 m) n c = some ⟨1, c.pos + n,
      fun x => c.tape x - (if c.pos ≤ x ∧ x < c.pos + n then 1 else 0)⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hst _
    obtain ⟨st, pos, tape⟩ := c
    dsimp only at hst
    subst hst
    show some _ = some _
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro c hst hin
    have h0 := hin c.pos (Int.le_refl _) (by omega)
    rw [show n + 1 = 1 + n by omega]
    refine qrun_trans (stepBdec hm _ hst rfl h0.1 h0.2) ?_
    rw [ih _ rfl (by
      intro x hx1 hx2
      dsimp only at hx1 hx2 ⊢
      simp only [write]
      rw [if_neg (by omega)]
      exact hin x (by omega) (by omega))]
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    simp only [write]
    crush

/-- A の左への掃引: 記号 1..m−3 のセルを 2 ずつ増やしながら n セル戻る。 -/
theorem sweepL {m : Nat} (hm : 3 ≤ m) : ∀ (n : Nat) (c : QConf), c.st = 0 →
    (∀ x, c.pos - n < x → x ≤ c.pos → 1 ≤ c.tape x ∧ c.tape x ≤ m - 3) →
    qrun (fam2 m) n c = some ⟨0, c.pos - n,
      fun x => c.tape x + (if c.pos - n < x ∧ x ≤ c.pos then 2 else 0)⟩ := by
  intro n
  induction n with
  | zero =>
    intro c hst _
    obtain ⟨st, pos, tape⟩ := c
    dsimp only at hst
    subst hst
    show some _ = some _
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    rw [if_neg (by omega)]; rfl
  | succ n ih =>
    intro c hst hin
    have h0 := hin c.pos (by omega) (Int.le_refl _)
    rw [show n + 1 = 1 + n by omega]
    refine qrun_trans (stepAinc hm _ hst rfl h0.1 h0.2) ?_
    rw [ih _ rfl (by
      intro x hx1 hx2
      dsimp only at hx1 hx2 ⊢
      simp only [write]
      rw [if_neg (by omega)]
      exact hin x (by omega) (by omega))]
    congr 1
    simp only [QConf.mk.injEq, true_and]
    refine ⟨by omega, ?_⟩
    funext x
    simp only [write]
    crush

/-! ## 5. 周の正準形 -/

/-- 周 k の始まりのテープ: セル x（−k < x ≤ 0）に k + 2 + x、セル x（0 < x < k）に k + 1 − x。 -/
def Ct (k : Nat) (x : Int) : Nat :=
  if -(k : Int) < x ∧ x ≤ 0 then (k + 2 + x).toNat
  else if 0 < x ∧ x < k then (k + 1 - x).toNat else 0

/-- 周 k の始まりの配置（状態 A、位置 −k）。 -/
def C (k : Nat) : QConf := ⟨0, -(k : Int), Ct k⟩

/-- 周 k の折り返し後（A が左へ戻り始める直前）のテープ。 -/
def Et (k : Nat) (x : Int) : Nat :=
  if -(k : Int) ≤ x ∧ x ≤ 0 then (k + 1 + x).toNat
  else if 0 < x ∧ x < k then (k - x).toNat
  else if x = k then 2 else 0

/-- 周 k の折り返し後の配置（状態 A、位置 k − 1）。 -/
def E (k : Nat) : QConf := ⟨0, (k : Int) - 1, Et k⟩

/-- 周 k の前半（2k + 3 歩）: `C k` から `E k` へ。 -/
theorem phase_head {m k : Nat} (hk : 2 ≤ k) (hkm : k + 3 ≤ m) :
    qrun (fam2 m) (2 * k + 3) (C k) = some (E k) := by
  have hm : 3 ≤ m := by omega
  rw [show 2 * k + 3 = 1 + ((2 * k - 2) + (1 + (1 + (1 + 1)))) by omega]
  refine qrun_trans (stepA0 hm rfl ?_) ?_
  · simp only [C, Ct]; crush
  refine qrun_trans (sweepR hm (2 * k - 2) _ rfl ?_) ?_
  · intro x h1 h2
    simp only [C, Ct, write] at h1 h2 ⊢
    constructor <;> crush
  refine qrun_trans (stepB2 hm rfl ?_) ?_
  · simp only [C, Ct, write]; crush
  refine qrun_trans (stepB0 hm rfl ?_) ?_
  · simp only [C, Ct, write]; crush
  refine qrun_trans (stepA0 hm rfl ?_) ?_
  · simp only [C, Ct, write]; crush
  refine qrun_eq (stepB1 hm rfl ?_) ?_
  · simp only [C, Ct, write]; crush
  simp only [C, E, QConf.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  funext x
  simp only [Ct, Et, write]
  crush

/-- 周 k の後半（2k 歩）: `E k` から `C (k+1)` へ（セル 0 の記号 k + 1 が m − 3 以下のとき）。 -/
theorem phase_tail {m k : Nat} (hk : 2 ≤ k) (hkm : k + 4 ≤ m) :
    qrun (fam2 m) (2 * k) (E k) = some (C (k + 1)) := by
  have hm : 3 ≤ m := by omega
  refine qrun_eq (sweepL hm (2 * k) _ rfl ?_) ?_
  · intro x h1 h2
    simp only [E, Et] at h1 h2 ⊢
    constructor <;> crush
  simp only [C, E, QConf.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  funext x
  simp only [Ct, Et]
  crush

/-- 1 周（4k + 3 歩）: `C k` から `C (k+1)` へ。 -/
theorem phase {m k : Nat} (hk : 2 ≤ k) (hkm : k + 4 ≤ m) :
    qrun (fam2 m) (4 * k + 3) (C k) = some (C (k + 1)) := by
  rw [show 4 * k + 3 = (2 * k + 3) + 2 * k by omega]
  exact qrun_trans (phase_head hk (by omega)) (phase_tail hk hkm)

theorem sq_succ (j : Nat) : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

/-- 周 2 から j 周（Σ_{i<j} (4(2+i)+3) = 2j² + 9j 歩）で周 2 + j へ。 -/
theorem phases {m : Nat} : ∀ j, j + 5 ≤ m →
    qrun (fam2 m) (2 * (j * j) + 9 * j) (C 2) = some (C (2 + j))
  | 0, _ => rfl
  | j + 1, h => by
    have := qrun_trans (phases j (by omega)) (phase (m := m) (k := 2 + j) (by omega) (by omega))
    rw [show 2 * ((j + 1) * (j + 1)) + 9 * (j + 1) = 2 * (j * j) + 9 * j + (4 * (2 + j) + 3) by
      rw [sq_succ]; omega]
    rw [show 2 + (j + 1) = 2 + j + 1 by omega]
    exact this

/-- 空白テープから 8 歩で周 2 の始まりへ（m ≥ 5）。 -/
theorem init8 {m : Nat} (hm : 5 ≤ m) :
    qrun (fam2 m) 8 ⟨0, 0, fun _ => 0⟩ = some (C 2) := by
  have h3 : 3 ≤ m := by omega
  rw [show (8 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) by rfl]
  refine qrun_trans (stepA0 h3 rfl rfl) ?_
  refine qrun_trans (stepB0 h3 rfl ?_) ?_
  · simp only [write]; crush
  refine qrun_trans (stepAinc h3 1 rfl ?_ (by omega) (by omega)) ?_
  · simp only [write]; crush
  refine qrun_trans (stepA0 h3 rfl ?_) ?_
  · simp only [write]; crush
  refine qrun_trans (stepBdec h3 3 rfl ?_ (by omega) (by omega)) ?_
  · simp only [write]; crush
  refine qrun_trans (stepB1 h3 rfl ?_) ?_
  · simp only [write]; crush
  refine qrun_trans (stepAinc h3 2 rfl ?_ (by omega) (by omega)) ?_
  · simp only [write]; crush
  refine qrun_eq (stepAinc h3 1 rfl ?_ (by omega) (by omega)) ?_
  · simp only [write]; crush
  simp only [C, QConf.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  funext x
  simp only [Ct, write]
  crush

/-- 最後の周の後半（k = m − 3、3k + 3 歩）: `E k` から、セル 0 で記号 m − 1 を読む配置へ。 -/
theorem final_phase {m k : Nat} (hk : 2 ≤ k) (hkm : k + 3 = m) :
    ∃ d, qrun (fam2 m) (3 * k + 3) (E k) = some d ∧ d.st = 0 ∧ d.pos = 0 ∧ d.tape 0 = m - 1 := by
  have hm : 3 ≤ m := by omega
  rw [show 3 * k + 3 = (k - 1) + (1 + ((k - 1) + (1 + (1 + (1 + (1 + k)))))) by omega]
  refine ⟨_, qrun_trans (sweepL hm (k - 1) _ rfl ?_) (qrun_trans (stepAturn hm rfl ?_)
    (qrun_trans (sweepR hm (k - 1) _ rfl ?_) (qrun_trans (stepB2 hm rfl ?_)
    (qrun_trans (stepB0 hm rfl ?_) (qrun_trans (stepA0 hm rfl ?_)
    (qrun_trans (stepB1 hm rfl ?_) (sweepL hm k _ rfl ?_))))))), rfl, ?_, ?_⟩
  · intro x h1 h2
    simp only [E, Et] at h1 h2 ⊢
    constructor <;> crush
  · simp only [E, Et]; crush
  · intro x h1 h2
    simp only [E, Et, write] at h1 h2 ⊢
    constructor <;> crush
  · simp only [E, Et, write]; crush
  · simp only [E, Et, write]; crush
  · simp only [E, Et, write]; crush
  · simp only [E, Et, write]; crush
  · intro x h1 h2
    simp only [E, Et, write] at h1 h2 ⊢
    constructor <;> crush
  · simp only [E]; omega
  · simp only [E, Et, write]; crush

/-! ## 6. 主定理 -/

/-- 空白テープ・位置 0・状態 A の初期配置。 -/
def blank0 : QConf := ⟨0, 0, fun _ => 0⟩

/-- m ≥ 5: 周の帰納法で、移動 2m² − 6m + 4 回でセル 0・状態 A・記号 m − 1 の配置に着く。 -/
theorem fam2_run5 {m : Nat} (hm : 5 ≤ m) :
    ∃ d, qrun (fam2 m) (2 * m ^ 2 - 6 * m + 4) blank0 = some d ∧
      d.st = 0 ∧ d.pos = 0 ∧ d.tape 0 = m - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 5 := ⟨m - 5, by omega⟩
  have hph := phases (m := n + 5) n (by omega)
  have hhead := phase_head (m := n + 5) (k := 2 + n) (by omega) (by omega)
  obtain ⟨d, hd, hst, hpos, ht⟩ := final_phase (m := n + 5) (k := 2 + n) (by omega) (by omega)
  refine ⟨d, ?_, hst, hpos, ht⟩
  have e : 2 * (n + 5) ^ 2 - 6 * (n + 5) + 4 =
      8 + ((2 * (n * n) + 9 * n) + ((2 * (2 + n) + 3) + (3 * (2 + n) + 3))) := by
    rw [Nat.pow_two, show n + 5 = n + 1 + 1 + 1 + 1 + 1 by omega]
    simp only [sq_succ]
    omega
  rw [e]
  exact qrun_trans (init8 (by omega)) (qrun_trans hph (qrun_trans hhead hd))

/-- m = 4: 1 歩の補題で 12 歩をたどる（A0・B0・A1・A0・B3・B1・A2 で折り返し・B2・B0・A0・B1・A1）。
    m は変数のまま `m = 4` を仮定で持つ（表の具体的な評価に頼らない）。 -/
theorem fam2_run4 {m : Nat} (h4 : m = 4) :
    ∃ d, qrun (fam2 m) 12 blank0 = some d ∧ d.st = 0 ∧ d.pos = 0 ∧ d.tape 0 = m - 1 := by
  have h3 : 3 ≤ m := by omega
  rw [show (12 : Nat) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))) by rfl]
  refine ⟨_, qrun_trans (stepA0 h3 rfl rfl) (qrun_trans (stepB0 h3 rfl ?_)
    (qrun_trans (stepAinc h3 1 rfl ?_ (by omega) (by omega)) (qrun_trans (stepA0 h3 rfl ?_)
    (qrun_trans (stepBdec h3 3 rfl ?_ (by omega) (by omega)) (qrun_trans (stepB1 h3 rfl ?_)
    (qrun_trans (stepAturn h3 rfl ?_) (qrun_trans (stepB2 h3 rfl ?_)
    (qrun_trans (stepB0 h3 rfl ?_) (qrun_trans (stepA0 h3 rfl ?_)
    (qrun_trans (stepB1 h3 rfl ?_) (stepAinc h3 1 rfl ?_ (by omega) (by omega)))))))))))),
    rfl, ?_, ?_⟩
  all_goals (subst h4; simp [blank0, write])

/-- 族 2 は、移動 2m² − 6m + 4 回でセル 0・状態 A・記号 m − 1 の配置に着く（m ≥ 4）。 -/
theorem fam2_run {m : Nat} (hm : 4 ≤ m) :
    ∃ d, qrun (fam2 m) (2 * m ^ 2 - 6 * m + 4) blank0 = some d ∧
      d.st = 0 ∧ d.pos = 0 ∧ d.tape 0 = m - 1 := by
  rcases Nat.eq_or_lt_of_le hm with h4 | h5
  · have e : 2 * m ^ 2 - 6 * m + 4 = 12 := by rw [← h4]
    rw [e]
    exact fam2_run4 h4.symm
  · exact fam2_run5 (by omega)

/-- **族 2 の歩数**（m ≥ 4）: 空白テープ・位置 0・状態 A から、移動 2m² − 6m + 4 回のあと停止する。
    bbchallenge の数え方（停止の 1 歩を含む）では 2m² − 6m + 5 歩。 -/
theorem fam2_haltRun {m : Nat} (hm : 4 ≤ m) :
    QHaltRun (fam2 m) ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4) := by
  obtain ⟨d, hd, hst, hpos, ht⟩ := fam2_run hm
  refine ⟨by rw [show (⟨0, 0, fun _ => 0⟩ : QConf) = blank0 from rfl, hd]; simp, ?_⟩
  rw [qrun_succ_right, show (⟨0, 0, fun _ => 0⟩ : QConf) = blank0 from rfl, hd]
  exact haltA (by omega) hst (by rw [hpos]; exact ht)

/-- 停止はセル 0（根）で、状態 A が記号 m − 1 を読んだとき。 -/
theorem fam2_halt_at_root {m : Nat} (hm : 4 ≤ m) :
    (qtr (fam2 m) ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4)).pos = 0 ∧
    (qtr (fam2 m) ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4)).st = 0 ∧
    (qtr (fam2 m) ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4)).tape 0 = m - 1 := by
  obtain ⟨d, hd, hst, hpos, ht⟩ := fam2_run hm
  have e : qtr (fam2 m) ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4) = d := by
    unfold qtr; rw [show (⟨0, 0, fun _ => 0⟩ : QConf) = blank0 from rfl, hd]; rfl
  rw [e]; exact ⟨hpos, hst, ht⟩

/-- **下界（存在の形）**: m ≥ 4 なら、2 状態（0, 1）・m 記号・可逆・決定的・0 シフトなしの五つ組の表で、
    空白テープから移動 2m² − 6m + 4 回のあと停止する（停止の 1 歩を含めて 2m² − 6m + 5 歩）ものがある。 -/
theorem bbrev2_lower {m : Nat} (hm : 4 ≤ m) :
    ∃ tbl : List Quint, reversible tbl = true ∧ deterministic tbl = true ∧ QClosed tbl m ∧
      (∀ r ∈ tbl, r.d ≠ Dir.Z) ∧ (∀ r ∈ tbl, (r.p = 0 ∨ r.p = 1) ∧ (r.q = 0 ∨ r.q = 1)) ∧
      QHaltRun tbl ⟨0, 0, fun _ => 0⟩ (2 * m ^ 2 - 6 * m + 4) :=
  ⟨fam2 m, fam2_reversible (by omega), fam2_deterministic, fam2_closed (by omega), fam2_noZ,
    fam2_states, fam2_haltRun hm⟩


/-! ## 7. 空虚でないことの確認（具体的な表。m を固定した有界の検算で、証明には使わない） -/

/-- m = 7 の表は bbchallenge の `1RB3LA4LA5LA6LA6RB---_1LA2LA0RB2RB3RB4RB5RB` そのもの。 -/
example : fam2 7 = [⟨0, 0, 1, Dir.R, 1⟩, ⟨0, 1, 3, Dir.L, 0⟩, ⟨0, 2, 4, Dir.L, 0⟩,
    ⟨0, 3, 5, Dir.L, 0⟩, ⟨0, 4, 6, Dir.L, 0⟩, ⟨0, 5, 6, Dir.R, 1⟩, ⟨1, 0, 1, Dir.L, 0⟩,
    ⟨1, 1, 2, Dir.L, 0⟩, ⟨1, 2, 0, Dir.R, 1⟩, ⟨1, 3, 2, Dir.R, 1⟩, ⟨1, 4, 3, Dir.R, 1⟩,
    ⟨1, 5, 4, Dir.R, 1⟩, ⟨1, 6, 5, Dir.R, 1⟩] := by decide

/-- 主定理の m = 7 の場合（移動 60 回。停止の 1 歩を含めて 61 歩）。 -/
example : QHaltRun (fam2 7) ⟨0, 0, fun _ => 0⟩ 60 := fam2_haltRun (by decide)

/-- 主定理の m = 4 の場合（移動 12 回。停止の 1 歩を含めて 13 歩）。 -/
example : QHaltRun (fam2 4) ⟨0, 0, fun _ => 0⟩ 12 := fam2_haltRun (by decide)

/-- 主定理と独立な素朴実行（カーネルの評価）: m = 4・5 で移動 12・24 回のあと停止。 -/
example : (qrun (fam2 4) 12 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam2 4) 13 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide
example : (qrun (fam2 5) 24 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam2 5) 25 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide

/-- 主定理と独立な素朴実行（カーネルの評価）: m = 6・7 で移動 40・60 回のあと停止。 -/
example : (qrun (fam2 6) 40 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam2 6) 41 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide
example : (qrun (fam2 7) 60 ⟨0, 0, fun _ => 0⟩).isSome = true ∧
    (qrun (fam2 7) 61 ⟨0, 0, fun _ => 0⟩).isNone = true := by decide

/-- 表の仮定は m = 7 で `decide` でも成り立つ（一般の m の定理と独立の検算）。 -/
example : reversible (fam2 7) = true ∧ deterministic (fam2 7) = true ∧
    (fam2 7).all (fun r => r.d != Dir.Z && r.q ≤ 1 && r.p ≤ 1 && r.t < 7) = true := by decide

/-- 依頼の検算表: m = 6..12 で 41, 61, 85, 113, 145, 181, 221 歩（停止の 1 歩を含む）。 -/
example : (List.range' 6 7).map (fun m => 2 * m ^ 2 - 6 * m + 4 + 1) =
    [41, 61, 85, 113, 145, 181, 221] := by decide

end URTM.TwoState
