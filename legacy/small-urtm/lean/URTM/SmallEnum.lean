/-
  小さい RTM の停止問題の決定可能性: **正規形の表と全列挙を m 状態 n 記号へ一般化**。**手書き**。

  正規形（`ThreeEnum.lean` の (3,2) 版の一般化。`tools/small_nf_survey.py` と同じ約束）:
    * 働く状態は 0..m−1、記号は 0..n−1。表は m·n 個の欄の符号の並び `es`（欄 k は状態 k / n・記号 k % n）。
    * 符号 0 は規則なし（そこで止まる）。符号 c ≥ 1 は c − 1 = n·j + t として「t を書き、状態 j へ入る」。
    * 状態 j へ入る向きは `D[j]`（可逆性から状態ごとに 1 つ）。
  主な定理:
    * `tableOK_boundMN` : 証明書の立つ表（`tableOKMN`）は、窓の外が空白の配置から止まるなら
      `boundMN m n MR ML a b` 歩以内に止まる
    * `enumAux_sound` : 欄を先頭から決める列挙 `enumAux` が真なら、重ならない符号のどの並びでも検査は真
-/
import URTM.SmallDecide
import URTM.ThreeEnumSound

namespace URTM.Small
open URTM URTM.TwoState URTM.Three

/-! ### 正規形の表 -/

/-- 欄 k の符号 c から五つ組を作る（符号 0 なら無し）。 -/
def quintMN (n : Nat) (D : List Dir) (k c : Nat) : List Quint :=
  if c = 0 then [] else [⟨k / n, k % n, (c - 1) % n, D.getD ((c - 1) / n) Dir.L, (c - 1) / n⟩]

/-- 正規形の表（m は `es` の長さ m·n から決まる）。 -/
def realizeMN (n : Nat) (es : List Nat) (D : List Dir) : List Quint :=
  (List.range es.length).flatMap fun k => quintMN n D k (es.getD k 0)

/-- 止まる欄が無い。 -/
def noHaltMN (es : List Nat) : Bool := es.all (· != 0)

/-- 1 つの表の合否（`tableOK` の一般化。証明書 `check3` は状態数・記号数に依らない）。 -/
def tableOKMN (n : Nat) (es : List Nat) (D : List Dir) : Bool :=
  noHaltMN es || check3 (realizeMN n es D)

theorem mem_quintMN {n : Nat} {D : List Dir} {k c : Nat} {r : Quint} (h : r ∈ quintMN n D k c) :
    r.p = k / n ∧ r.s = k % n ∧ c ≠ 0 ∧ r.t = (c - 1) % n ∧ r.q = (c - 1) / n ∧
      r.d = D.getD r.q Dir.L := by
  unfold quintMN at h
  split at h
  · simp at h
  · rename_i hc
    simp only [List.mem_singleton] at h
    subst h
    exact ⟨rfl, rfl, hc, rfl, rfl, rfl⟩

theorem getD_mem {es : List Nat} {k : Nat} (hk : k < es.length) : es.getD k 0 ∈ es := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact List.getElem_mem _

theorem mem_realizeMN {n : Nat} {es : List Nat} {D : List Dir} {r : Quint}
    (h : r ∈ realizeMN n es D) : ∃ k, k < es.length ∧ r ∈ quintMN n D k (es.getD k 0) := by
  unfold realizeMN at h
  simp only [List.mem_flatMap, List.mem_range] at h
  exact h

/-- 正規形の表の五つ組の性質（長さ m·n、符号は m·n 以下）。 -/
theorem realizeMN_props {m n : Nat} {es : List Nat} {D : List Dir} (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) {r : Quint}
    (hr : r ∈ realizeMN n es D) :
    r.p < m ∧ r.t < n ∧ r.q < m ∧ r.d = D.getD r.q Dir.L := by
  obtain ⟨k, hk, hq⟩ := mem_realizeMN hr
  obtain ⟨hp, _, hc0, ht, hqq, hd⟩ := mem_quintMN hq
  have hcle := hc _ (getD_mem hk)
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [hp]; exact (Nat.div_lt_iff_lt_mul hn).mpr (by rw [← hlen]; exact hk)
  · rw [ht]; exact Nat.mod_lt _ hn
  · rw [hqq]; exact (Nat.div_lt_iff_lt_mul hn).mpr (by omega)

theorem realizeMN_dir {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) : DirConsistent (realizeMN n es D) := by
  intro r hr r' hr' hq
  rw [(realizeMN_props hn hlen hc hr).2.2.2, (realizeMN_props hn hlen hc hr').2.2.2, hq]

theorem realizeMN_src {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) : SrcM m (realizeMN n es D) :=
  fun _ hr => (realizeMN_props hn hlen hc hr).1

theorem realizeMN_closed {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) : QClosed (realizeMN n es D) n :=
  fun _ hr _ => (realizeMN_props hn hlen hc hr).2.1

/-! ### 止まる欄の無い表 -/

/-- 状態 m 未満・記号 n 未満のどの組にも、状態 m 未満へ入る規則がある。 -/
def TotalM (m n : Nat) (tbl : List Quint) : Prop :=
  ∀ p s, p < m → s < n → ∃ r, find? tbl p s = some r ∧ r.q < m

theorem find?_some_of_mem {tbl : List Quint} {r : Quint} (h : r ∈ tbl) :
    ∃ r', find? tbl r.p r.s = some r' := by
  unfold find?
  cases hf : tbl.find? (fun x => x.p == r.p && x.s == r.s) with
  | some r' => exact ⟨r', rfl⟩
  | none =>
    have := List.find?_eq_none.mp hf r h
    simp at this

theorem total_of_noHaltMN {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) (h : noHaltMN es = true) :
    TotalM m n (realizeMN n es D) := by
  intro p s hp hs
  have hk : p * n + s < es.length := by
    rw [hlen]
    have : (p + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hp
    rw [Nat.succ_mul] at this
    omega
  have hc0 : es.getD (p * n + s) 0 ≠ 0 := by
    have := List.all_eq_true.mp h _ (getD_mem hk)
    simpa using this
  have hdiv : (p * n + s) / n = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hmod : (p * n + s) % n = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  -- 欄 p·n+s の規則は表にある
  let c := es.getD (p * n + s) 0
  let r : Quint := ⟨p, s, (c - 1) % n, D.getD ((c - 1) / n) Dir.L, (c - 1) / n⟩
  have hr : r ∈ realizeMN n es D := by
    unfold realizeMN
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨p * n + s, hk, ?_⟩
    unfold quintMN
    rw [if_neg hc0]
    simp only [List.mem_singleton, hdiv, hmod]
    rfl
  obtain ⟨r', hr'⟩ := find?_some_of_mem hr
  obtain ⟨hm, _, _⟩ := find?_spec hr'
  exact ⟨r', hr', (realizeMN_props hn hlen hc hm).2.2.1⟩

theorem never_halts_totalM {m n : Nat} {tbl : List Quint} (htot : TotalM m n tbl)
    (hcl : QClosed tbl n) :
    ∀ k (c : QConf), c.st < m → (∀ x, c.tape x < n) → qrun tbl k c ≠ none := by
  intro k
  induction k with
  | zero => intro c _ _; simp [qrun]
  | succ k ih =>
    intro c hst hn
    obtain ⟨r, hf, hq⟩ := htot c.st (c.tape c.pos) hst (hn _)
    have hs : qstep tbl c = some ⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ := by
      unfold qstep; rw [hf]
    rw [qrun_succ_some tbl k hs]
    refine ih _ hq fun x => ?_
    show write c.tape c.pos r.t x < n
    unfold write; split
    · obtain ⟨hm, _, hrs⟩ := find?_spec hf
      exact hcl r hm (by rw [hrs]; exact hn _)
    · exact hn x

theorem halts_iff_totalM {m n : Nat} {tbl : List Quint} (hsrc : SrcM m tbl) (htot : TotalM m n tbl)
    (hcl : QClosed tbl n) (c : QConf) (hn : ∀ x, c.tape x < n) (B : Nat) (hB : 1 ≤ B) :
    QHalts tbl c ↔ qrun tbl B c = none := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hst : c.st < m
    · exact absurd hk (never_halts_totalM htot hcl k c hst hn)
    · have hs : qstep tbl c = none := by
        unfold qstep
        cases hf : find? tbl c.st (c.tape c.pos) with
        | none => rfl
        | some r =>
          obtain ⟨hm, hp, _⟩ := find?_spec hf
          have := hsrc r hm
          rw [hp] at this; exact absurd this hst
      exact qrun_none_mono tbl c 1 B (qrun_succ_none tbl 0 hs) hB
  · intro h; exact ⟨_, h⟩

/-- **証明書の立つ正規形の表は有界停止**（m 状態 n 記号。`tableOK_bound` の一般化）。 -/
theorem tableOK_boundMN {m n : Nat} {es : List Nat} (D : List Dir) (hn : 0 < n)
    (hlen : es.length = m * n) (hc : ∀ c ∈ es, c ≤ m * n) (h : tableOKMN n es D = true) :
    ∃ MR ML : Nat, ∀ (c : QConf) (a b : Int), a ≤ c.pos → c.pos ≤ b →
      (∀ x, (x < a ∨ b < x) → c.tape x = 0) → (∀ x, c.tape x < n) →
      (QHalts (realizeMN n es D) c ↔ qrun (realizeMN n es D) (boundMN m n MR ML a b) c = none) := by
  unfold tableOKMN at h
  rcases Bool.or_eq_true_iff.mp h with hh | hk
  · refine ⟨0, 0, fun c a b _ _ _ h2 => ?_⟩
    exact halts_iff_totalM (realizeMN_src D hn hlen hc) (total_of_noHaltMN D hn hlen hc hh)
      (realizeMN_closed D hn hlen hc) c h2 _ (by unfold boundMN; omega)
  · unfold check3 at hk
    obtain ⟨hR, hL⟩ := Bool.and_eq_true_iff.mp hk
    obtain ⟨CR, MR, hRc⟩ := checkR_spec hR
    obtain ⟨CL, ML, hLc⟩ := checkR_spec hL
    exact ⟨MR, ML, fun c a b ha hb hz h2 =>
      halts_iff_boundMN (realizeMN_src D hn hlen hc) (realizeMN_closed D hn hlen hc)
        (realizeMN_dir D hn hlen hc) hRc hLc c a b ha hb hz h2⟩

/-! ### 全列挙（欄を先頭から決める。重なる符号は枝刈り） -/

/-- 残り `r` 欄を符号 `C` 未満で埋めて `f` を当てる。 -/
def enumAux (C : Nat) (f : List Nat → Bool) : Nat → List Nat → Bool
  | 0, pre => f pre
  | r + 1, pre => (List.range C).all fun c => !(fresh pre c) || enumAux C f r (pre ++ [c])

/-- `pre` に続けてよい並び: 各符号は `C` 未満で、0 でなければそれまでの符号と重ならない。 -/
inductive Ext (C : Nat) : List Nat → List Nat → Prop
  | nil (pre : List Nat) : Ext C pre []
  | cons (pre : List Nat) (c : Nat) (l : List Nat) :
      c < C → fresh pre c = true → Ext C (pre ++ [c]) l → Ext C pre (c :: l)

/-- **全列挙の健全性**。 -/
theorem enumAux_sound {C : Nat} {f : List Nat → Bool} :
    ∀ (l pre : List Nat), Ext C pre l → enumAux C f l.length pre = true → f (pre ++ l) = true := by
  intro l
  induction l with
  | nil => intro pre _ h; simpa [enumAux] using h
  | cons c l ih =>
    intro pre hx h
    cases hx with
    | cons _ _ _ hc hf hl =>
      simp only [List.length_cons, enumAux] at h
      have := or_not_true (List.all_eq_true.mp h c (List.mem_range.mpr hc)) hf
      have := ih (pre ++ [c]) hl this
      simpa using this

/-- 長さ k の向きの並びを全部。 -/
def dirsAll : Nat → List (List Dir)
  | 0 => [[]]
  | k + 1 => dirList.flatMap fun d => (dirsAll k).map (d :: ·)

theorem mem_dirsAll : ∀ (D : List Dir), D ∈ dirsAll D.length := by
  intro D
  induction D with
  | nil => simp [dirsAll]
  | cons d D ih =>
    simp only [List.length_cons, dirsAll, List.mem_flatMap, List.mem_map]
    exact ⟨d, mem_dirList d, D, ih, rfl⟩

end URTM.Small
