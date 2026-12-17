/-
  読み戻し（Q06）の共通部分: 停止配置のテープから CTSH の最終文字列 vf を取り出す。

  各機械の主定理は「C が (vf, mf) で停止 ⇔ 機械が `finCfg C vf mf rm` で停止」までを述べ、
  `finCfg` から vf が一意に取り出せることは述べていなかった。ここでは、
    * テープ上の「位置 p から右へ、復号器 `dec` が文字を返す間だけ読んだ列」`RunAt` と、
      その一意性・リストで書いたテープからの読み取り（`runAt_of_list`）、
    * それを使う読み取り関数 `readRun`（テープは両側無限なので古典論理で定義する。
      引数は復号器・テープ・位置だけで、CTSH C・消去済み列 rm・ステップ数は見ない）、
    * 原典の停止の約束（疑似状態 null なら λ、halt なら区切りの右の消去済み列を読み飛ばし、
      印の右の小文字列 v を読んで Y v）を書いた `readHalt`・`readCore`・`readOutG`、
    * 主定理の 1・2 項と「readOut (fin vf mf rm) = some vf」から、読み戻しの系を出す
      `readout_of_sim` と、枠組み `simulates_of` に 1 仮定を足した版 `simulates_readout`
  を置く。各機械への適用は CTSHReadoutMain.lean・CTSHReadoutConv.lean。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHSim

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.CTSH URTM.CTSH.Sim

/-! ## 1. テープの右向きの読み取り -/

section Run
variable {Sy : Type} (dec : Sy → Option Ch) (t : Int → Sy)

/-- 位置 p から右へ `dec` が文字を返す間に読んだ列が v で、その直後で `dec` が none を返す。 -/
def RunAt : Int → List Ch → Prop
  | p, [] => dec (t p) = none
  | p, c :: v => dec (t p) = some c ∧ RunAt (p + 1) v

variable {dec t}

theorem RunAt.unique {p : Int} {v v' : List Ch} (h : RunAt dec t p v) (h' : RunAt dec t p v') :
    v = v' := by
  induction v generalizing p v' with
  | nil =>
    cases v' with
    | nil => rfl
    | cons c' _ => simp only [RunAt] at h h'; rw [h] at h'; exact absurd h'.1 (by simp)
  | cons c v ih =>
    cases v' with
    | nil => simp only [RunAt] at h h'; rw [h'] at h; exact absurd h.1 (by simp)
    | cons c' v' =>
      simp only [RunAt] at h h'
      rw [h.1] at h'
      rw [Option.some.inj h'.1, ih h.2 h'.2]

variable (dec t) in
/-- 位置 p から右へ読んだ列（`RunAt` を満たす列があればそれ。両側無限のテープなので古典論理）。 -/
noncomputable def readRun (p : Int) : Option (List Ch) := by
  classical
  exact if h : ∃ v, RunAt dec t p v then some h.choose else none

theorem readRun_eq {p : Int} {v : List Ch} (h : RunAt dec t p v) : readRun dec t p = some v := by
  unfold readRun
  rw [dif_pos ⟨v, h⟩]
  exact congrArg some (RunAt.unique (Exists.choose_spec ⟨v, h⟩) h)

theorem readRun_none {p : Int} (h : ¬ ∃ v, RunAt dec t p v) : readRun dec t p = none := by
  unfold readRun; rw [dif_neg h]

/-- 読める列の集合が同じなら読み取りも同じ。 -/
theorem readRun_eq_of_iff {t' : Int → Sy} {p p' : Int} (h : ∀ v, RunAt dec t p v ↔ RunAt dec t' p' v) :
    readRun dec t p = readRun dec t' p' := by
  by_cases hv : ∃ v, RunAt dec t p v
  · obtain ⟨v, hv⟩ := hv
    rw [readRun_eq hv, readRun_eq ((h v).mp hv)]
  · rw [readRun_none hv, readRun_none (fun ⟨v, hv'⟩ => hv ⟨v, (h v).mpr hv'⟩)]

/-- 読み取りは、読み始めの位置から右のマスだけで決まる（ずらしてもよい）。 -/
theorem runAt_iff_of_shift {t' : Int → Sy} {p p' : Int} (h : ∀ k : Nat, t (p + k) = t' (p' + k))
    (v : List Ch) : RunAt dec t p v ↔ RunAt dec t' p' v := by
  induction v generalizing p p' with
  | nil =>
    have := h 0; simp only [Int.natCast_zero, Int.add_zero] at this
    simp only [RunAt, this]
  | cons c v ih =>
    have h0 := h 0; simp only [Int.natCast_zero, Int.add_zero] at h0
    have h1 : ∀ k : Nat, t (p + 1 + k) = t' (p' + 1 + k) := by
      intro k; have := h (k + 1)
      rw [show p + 1 + (k : Int) = p + ((k + 1 : Nat) : Int) by push_cast; omega,
        show p' + 1 + (k : Int) = p' + ((k + 1 : Nat) : Int) by push_cast; omega]
      exact this
    simp only [RunAt, h0, ih h1]

/-- リストで書いたテープ（位置 i は L の i 番目、範囲外は bk）で、A の直後に f(v) が並び、
    その次（R の先頭、R が空なら bk）を `dec` が読まないなら、位置 |A| から v が読める。 -/
theorem runAt_of_list {bk : Sy} {L : List Sy} (ht : ∀ i : Nat, t i = L.getD i bk)
    {f : Ch → Sy} (hf : ∀ c, dec (f c) = some c) (v : List Ch) (R : List Sy)
    (hR : dec (R.headD bk) = none) :
    ∀ A : List Sy, L = A ++ v.map f ++ R → RunAt dec t A.length v := by
  induction v with
  | nil =>
    intro A hL
    simp only [RunAt]
    rw [ht, hL]
    cases R with
    | nil => simp [List.getD_eq_getElem?_getD] at hR ⊢; exact hR
    | cons r R => simp [List.getD_eq_getElem?_getD] at hR ⊢; exact hR
  | cons c v ih =>
    intro A hL
    refine ⟨?_, ?_⟩
    · rw [ht, hL]; simp [List.getD_eq_getElem?_getD, hf]
    · have := ih (A ++ [f c]) (by rw [hL]; simp)
      simpa using this

theorem readRun_of_list {bk : Sy} {L : List Sy} (ht : ∀ i : Nat, t i = L.getD i bk)
    {f : Ch → Sy} (hf : ∀ c, dec (f c) = some c) (A : List Sy) (v : List Ch) (R : List Sy)
    (hR : dec (R.headD bk) = none) (hL : L = A ++ v.map f ++ R) {p : Int} (hp : p = A.length) :
    readRun dec t p = some v :=
  hp ▸ readRun_eq (runAt_of_list ht hf v R hR A hL)

end Run

/-! ## 2. 原典の停止の約束 -/

section Conv
variable {St Ps Sy : Type} [DecidableEq Ps]

/-- halt のときの読み取り（ヘッドは RA(0) の末尾の相マーカー）: ヘッドの 2 つ右から消去済みの
    小文字列 rm を読み飛ばし、その直後の印（Y を表す記号）の右から小文字列 v を読んで Y v。 -/
noncomputable def readHalt (dec : Sy → Option Ch) (t : Int → Sy) (p : Int) : Option (List Ch) :=
  match readRun dec t (p + 2) with
  | some r =>
    match readRun dec t (p + 3 + r.length) with
    | some v => some (.Y :: v)
    | none => none
  | none => none

/-- 停止の疑似状態 h・ヘッド位置 p・テープ t からの読み戻し: null なら λ、halt なら `readHalt`。 -/
noncomputable def readCore (null halt : Ps) (dec : Sy → Option Ch) (h : Ps) (p : Int)
    (t : Int → Sy) : Option (List Ch) :=
  if h = null then some [] else if h = halt then readHalt dec t p else none

/-- 配置からの読み戻し: 停止の疑似状態・ヘッド位置・テープだけを `core` に渡す（実状態なら none）。 -/
def readVia (core : Ps → Int → (Int → Sy) → Option (List Ch)) (e : Cfg St Ps Sy) :
    Option (List Ch) :=
  match e.st with
  | .halt h => core h e.pos e.tape
  | .go _ => none

/-- 原典の約束による読み戻し（`readVia` に `readCore` を渡したもの）。 -/
noncomputable def readOutG (null halt : Ps) (dec : Sy → Option Ch) (e : Cfg St Ps Sy) :
    Option (List Ch) :=
  readVia (readCore null halt dec) e

/-- 記号を 1 マスずつ `g` で元の記号に戻してから `core` で読む（変換後の機械の読み戻し）。 -/
def liftCore {Sy' : Type} (g : Sy' → Sy) (core : Ps → Int → (Int → Sy) → Option (List Ch)) :
    Ps → Int → (Int → Sy') → Option (List Ch) :=
  fun h p t => core h p (fun j => g (t j))

omit [DecidableEq Ps] in
/-- 停止配置の符号化が記号ごと（`g` で戻る）なら、持ち上げた読み戻しは元の読み戻しに一致する。 -/
theorem readVia_lift {St' Sy' : Type} {g : Sy' → Sy} {core : Ps → Int → (Int → Sy) → Option (List Ch)}
    {h : Ps} {p : Int} {t : Int → Sy} {t' : Int → Sy'} (ht : ∀ j, g (t' j) = t j) :
    readVia (liftCore g core) ({ st := .halt h, pos := p, tape := t' } : Cfg St' Ps Sy') =
      readVia core ({ st := .halt h, pos := p, tape := t } : Cfg St Ps Sy) := by
  simp only [readVia, liftCore]
  congr 1
  funext j; exact ht j

/-- `readHalt` の正しさ: テープが `A · f(rm) · z · f(v)`（|A| = p + 2、z は印、以降は bk）なら Y v。 -/
theorem readHalt_of_list {dec : Sy → Option Ch} {t : Int → Sy} {bk : Sy} {L : List Sy}
    (ht : ∀ i : Nat, t i = L.getD i bk) {f : Ch → Sy} (hf : ∀ c, dec (f c) = some c)
    (hbk : dec bk = none) (A : List Sy) (rm : List Ch) (z : Sy) (hz : dec z = none) (v : List Ch)
    (hL : L = A ++ rm.map f ++ z :: v.map f) {p : Int} (hp : p + 2 = A.length) :
    readHalt dec t p = some (.Y :: v) := by
  unfold readHalt
  rw [readRun_of_list ht hf A rm (z :: v.map f) hz hL hp]
  simp only
  rw [readRun_of_list ht hf (A ++ rm.map f ++ [z]) v [] hbk (by rw [hL]; simp)
    (by simp; omega)]

/-- `readHalt` は、ヘッドの 2 つ右から先のマスだけで決まる（ずらしてもよい）。 -/
theorem readHalt_shift {dec : Sy → Option Ch} {t t' : Int → Sy} {p p' : Int}
    (h : ∀ k : Nat, t (p + 2 + k) = t' (p' + 2 + k)) : readHalt dec t p = readHalt dec t' p' := by
  unfold readHalt
  rw [readRun_eq_of_iff (runAt_iff_of_shift h)]
  cases readRun dec t' (p' + 2) with
  | none => rfl
  | some r =>
    simp only
    have h' : ∀ k : Nat, t (p + 3 + r.length + k) = t' (p' + 3 + r.length + k) := by
      intro k; have := h (r.length + 1 + k)
      rw [show p + 3 + (r.length : Int) + (k : Int) = p + 2 + ((r.length + 1 + k : Nat) : Int) by
          push_cast; omega,
        show p' + 3 + (r.length : Int) + (k : Int) = p' + 2 + ((r.length + 1 + k : Nat) : Int) by
          push_cast; omega]
      exact this
    rw [readRun_eq_of_iff (runAt_iff_of_shift h')]

theorem readCore_null {null halt : Ps} {dec : Sy → Option Ch} (p : Int) (t : Int → Sy) :
    readCore null halt dec null p t = some [] := by simp [readCore]

theorem readCore_halt {null halt : Ps} (hne : halt ≠ null) {dec : Sy → Option Ch} (p : Int)
    (t : Int → Sy) : readCore null halt dec halt p t = readHalt dec t p := by
  simp [readCore, hne]

end Conv

/-! ## 3. 主定理から読み戻しの系へ -/

section Sys
variable {St Ps Sy Cf : Type} {T : Machine St Ps Sy} (C : CTSH) (w : List Ch)

/-- **読み戻しの系（一般形）**。主定理の 1・2 項（停止配置は `fin vf mf rm` の形）と、
    停止 ID について `readOut (fin vf mf rm) = some vf` から:
    1. C が vf で停止すれば、機械はある配置 e で停止し `readOut e = some vf`。
    2. 機械が e で停止すれば `readOut e = some vf` となる vf があり、C は vf で停止する。 -/
theorem readout_of_sim (a : Cfg St Ps Sy) (fin : List Ch → Nat → List Ch → Cfg St Ps Sy)
    (readOut : Cfg St Ps Sy → Option (List Ch))
    (hread : ∀ vf mf rm, Halting C (vf, mf) → readOut (fin vf mf rm) = some vf)
    {K : Nat}
    (hF : ∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) → ∃ N rm, n ≤ N + K ∧ HaltsIn T N a (fin vf mf rm))
    (hB : ∀ N e, HaltsIn T N a e → ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + K ∧ HaltsIn T N a e ∧ readOut e = some vf) ∧
    (∀ N e, HaltsIn T N a e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut e = some vf) := by
  refine ⟨fun n vf mf h => ?_, fun N e he => ?_⟩
  · obtain ⟨N, rm, hN, hh⟩ := hF n vf mf h
    exact ⟨N, _, hN, hh, hread vf mf rm h.2⟩
  · obtain ⟨n, vf, mf, rm, hc, rfl⟩ := hB N e he
    exact ⟨n, vf, mf, hc, hread vf mf rm hc.2⟩

/-- 停止配置からの vf の単射性: 停止 ID の停止配置が一致すれば最終文字列も一致する。 -/
theorem fin_vf_inj (fin : List Ch → Nat → List Ch → Cf) (readOut : Cf → Option (List Ch))
    (hread : ∀ vf mf rm, Halting C (vf, mf) → readOut (fin vf mf rm) = some vf)
    {vf vf' : List Ch} {mf mf' : Nat} {rm rm' : List Ch}
    (h : Halting C (vf, mf)) (h' : Halting C (vf', mf')) (he : fin vf mf rm = fin vf' mf' rm') :
    vf = vf' := by
  have := hread vf mf rm h
  rw [he, hread vf' mf' rm' h'] at this
  exact (Option.some.inj this).symm

/-- **枠組み `simulates_of` の読み戻し版**。`simulates_of` の 3 仮定に (iv) `hread` を足すと、
    `simulates_of` の 3 項に加えて読み戻しの 2 項が成り立つ。 -/
theorem simulates_readout (rep : Nat → List Ch → List Ch → Cfg St Ps Sy)
    (fin : List Ch → Nat → List Ch → Cfg St Ps Sy) (readOut : Cfg St Ps Sy → Option (List Ch))
    (hD : Deterministic T)
    (hmac : ∀ s s', CStep C s s' → ∀ rm, ∃ c, Reach1 T (rep s.2 rm s.1) (rep s'.2 (rm ++ [c]) s'.1))
    (hhalt : ∀ vf mf, Halting C (vf, mf) → ∀ rm, Reach1 T (rep mf rm vf) (fin vf mf rm))
    (hfin : ∀ vf mf rm, Halted T (fin vf mf rm))
    (hread : ∀ vf mf rm, Halting C (vf, mf) → readOut (fin vf mf rm) = some vf) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T N (rep 0 [] w) (fin vf mf rm)) ∧
    (∀ N e, HaltsIn T N (rep 0 [] w) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = fin vf mf rm) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T N (rep 0 [] w) e)) ∧
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N e, n ≤ N + 0 ∧ HaltsIn T N (rep 0 [] w) e ∧ readOut e = some vf) ∧
    (∀ N e, HaltsIn T N (rep 0 [] w) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut e = some vf) := by
  have hs := simulates_of C rep fin hD hmac hhalt hfin w
  exact ⟨hs.1, hs.2.1, hs.2.2, readout_of_sim C w _ fin readOut hread (K := 0) hs.1 hs.2.1⟩

end Sys

end URTM.CTSH.Readout
