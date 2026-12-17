/-
  Neary–Woods の小型万能チューリング機械 U_{5,5} の機械語レベルの補題。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126, §3.3, Table 8 (p. 118)。
  MCU 2007 (LNCS 4664) の Table 7、Neary の博士論文（2008）の Table 6.2.6 と同一
  （3 つの PDF から語の座標で機械的に取り出して照合。`tools/nw_extract.py`）。

  記号 c（空白）・b・δ・g・d、状態 u1..u5。規則の無い組 (u4, g)・(u5, g)・(u5, c)。
  停止は (u5, c)（⟨B⟩ の左端の c）。

  1 サイクル（bi-tag 系の 1 ステップ）の流れ:
  * サイクル 1（索引）: 語の左端の記号 b^n δ の b を 1 個読むたびに、左の領域の δ を右から 1 個ずつ
    印 c に、途中の d を g に変える（u1 が左へ戻りながら印を一旦外し、u2 が右へ付け直す）。
  * サイクル 1 の終わりの δ（語の記号の区切り）で u2 が右端まで掃引して b を 1 個印字し、
    u3 が左へ戻りながら印を外す（d は b になる）。
  * サイクル 2（印字）: 索引された規則の符号を右から読み、dddd ごとに右端へ b、δdd ごとに δ を印字。
    1 回ごとに u2/u4 が右端まで掃引し、u3 が左へ戻る。δ を u3 で読むと終わり。
  * サイクル 3（復元）: u3/u5 が右へ進みながら b を d に戻し、語の左端の記号の区切り δ を u5 で読んで
    u1 に戻る（読み終えた記号 b^n δ は d^{n+1} = S^{(n+1)/2} になる）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.Tape

namespace UTM.NW55

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape

/-! ## 0. 機械 -/

/-- テープ記号。`c` が空白。 -/
inductive Sy where
  | c
  | b
  | δ
  | g
  | d
  deriving DecidableEq, Repr

/-- 状態 u1..u5。 -/
inductive St where
  | u1 | u2 | u3 | u4 | u5
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- U_{5,5} の表（Neary–Woods 2009, Table 8）。22 本。 -/
def U55 : Machine St Empty Sy :=
  [ R u1 g b .L u1, R u1 b g .L u1, R u1 δ c .R u2, R u1 c δ .L u1, R u1 d b .L u1,
    R u2 g g .R u1, R u2 b g .R u2, R u2 δ c .R u2, R u2 c b .L u3, R u2 d g .R u2,
    R u3 g b .L u3, R u3 b d .R u5, R u3 δ δ .R u3, R u3 c δ .L u3, R u3 d b .L u5,
                    R u4 b g .R u4, R u4 δ c .R u4, R u4 c δ .L u3, R u4 d b .L u2,
                    R u5 b d .R u3, R u5 δ d .R u1,                  R u5 d b .L u4 ]

theorem U55_length : U55.length = 22 := rfl

theorem U55_det : Deterministic U55 := by decide

abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.c q L R
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.c q L R
abbrev Reach := URTM.CTSH.Sim.Reach U55
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U55

/-! ## 1. 写像と記号列 -/

abbrev rb (n : Nat) : List Sy := List.replicate n b
abbrev rd (n : Nat) : List Sy := List.replicate n d
abbrev rg (n : Nat) : List Sy := List.replicate n g

/-- 印: δ ↦ c、d ↦ g、b ↦ g（u2・u4 の右への掃引）。 -/
def mk : Sy → Sy
  | δ => c
  | d => g
  | b => g
  | y => y

/-- u1 の左への掃引: g ↦ b、c ↦ δ、d ↦ b。 -/
def um1 : Sy → Sy
  | g => b
  | c => δ
  | d => b
  | y => y

/-- u3 の左への掃引: g ↦ b、c ↦ δ。 -/
def um3 : Sy → Sy
  | g => b
  | c => δ
  | y => y

/-- d ↦ b（サイクル 1 を終えた左の領域）。 -/
def bd : Sy → Sy
  | d => b
  | y => y

/-- b ↦ d（サイクル 3 の復元）。 -/
def db : Sy → Sy
  | b => d
  | y => y

/-- δ と d だけの語（左の領域）。 -/
def XD (X : List Sy) : Prop := ∀ y ∈ X, y = δ ∨ y = d
/-- b と δ だけの語（語の符号・印字）。 -/
def BX (X : List Sy) : Prop := ∀ y ∈ X, y = b ∨ y = δ

theorem XD_append {X Y : List Sy} (h1 : XD X) (h2 : XD Y) : XD (X ++ Y) := by
  intro y hy; rcases List.mem_append.mp hy with h | h
  · exact h1 y h
  · exact h2 y h
theorem BX_append {X Y : List Sy} (h1 : BX X) (h2 : BX Y) : BX (X ++ Y) := by
  intro y hy; rcases List.mem_append.mp hy with h | h
  · exact h1 y h
  · exact h2 y h
theorem BX_cons {y : Sy} {X : List Sy} (hy : y = b ∨ y = δ) (h : BX X) : BX (y :: X) := by
  intro z hz; rcases List.mem_cons.mp hz with h' | h'
  · exact h' ▸ hy
  · exact h z h'
theorem XD_cons {y : Sy} {X : List Sy} (hy : y = δ ∨ y = d) (h : XD X) : XD (y :: X) := by
  intro z hz; rcases List.mem_cons.mp hz with h' | h'
  · exact h' ▸ hy
  · exact h z h'
theorem BX_nil : BX [] := by simp [BX]
theorem XD_nil : XD [] := by simp [XD]
theorem BX_rb (n : Nat) : BX (rb n) := by simp [BX, List.mem_replicate]
theorem XD_rd (n : Nat) : XD (rd n) := by simp [XD, List.mem_replicate]

theorem rb_succ (n : Nat) : rb (n + 1) = rb n ++ [b] := List.replicate_succ'
theorem rd_succ (n : Nat) : rd (n + 1) = rd n ++ [d] := List.replicate_succ'
theorem rg_succ (n : Nat) : rg (n + 1) = rg n ++ [g] := List.replicate_succ'
theorem rb_add (n m : Nat) : rb (n + m) = rb n ++ rb m := List.replicate_append_replicate.symm
theorem rd_add (n m : Nat) : rd (n + m) = rd n ++ rd m := List.replicate_append_replicate.symm
theorem rep_add {α : Type} (n m : Nat) (a : α) :
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a :=
  List.replicate_append_replicate.symm
theorem rb4 (n : Nat) : rb (4 * (n + 1)) = rb (4 * n) ++ [b, b, b, b] := by
  rw [show 4 * (n + 1) = 4 * n + 4 by omega, rb_add]; rfl
theorem rd4 (n : Nat) : rd (4 * (n + 1)) = rd (4 * n) ++ [d, d, d, d] := by
  rw [show 4 * (n + 1) = 4 * n + 4 by omega, rd_add]; rfl
theorem rd42 (j : Nat) : rd (4 * j + 2) = [d, d] ++ rd (4 * j) := by
  rw [show 4 * j + 2 = 2 + 4 * j by omega, rd_add]; rfl
theorem rb_cons (n : Nat) : rb (n + 1) = b :: rb n := rfl
theorem rd_cons (n : Nat) : rd (n + 1) = d :: rd n := rfl

/-- 印をつけて u1 で外し、u2 で付け直すと元の印に戻る。 -/
theorem mk_um1_mk {Y : List Sy} (h : XD Y) : ((Y.map mk).map um1).map mk = Y.map mk := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem um3_mk_XD {Y : List Sy} (h : XD Y) : (Y.map mk).map um3 = Y.map bd := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem um3_mk_BX {Y : List Sy} (h : BX Y) : (Y.map mk).map um3 = Y := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem db_bd_XD {Y : List Sy} (h : XD Y) : (Y.map bd).map db = Y := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem BX_bd_XD {Y : List Sy} (h : XD Y) : BX (Y.map bd) := by
  intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  rcases h y hy with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

/-- 掃引の規則の所属をまとめて示すための補助。 -/
theorem allR {q : St} (f : Sy → Sy) (P : Sy → Prop) (h : ∀ y, P y → R q y (f y) .R q ∈ U55)
    {X : List Sy} (hX : ∀ y ∈ X, P y) : ∀ y ∈ X, R q y (f y) .R q ∈ U55 :=
  fun y hy => h y (hX y hy)
theorem allL {q : St} (f : Sy → Sy) (P : Sy → Prop) (h : ∀ y, P y → R q y (f y) .L q ∈ U55)
    {X : List Sy} (hX : ∀ y ∈ X, P y) : ∀ y ∈ X, R q y (f y) .L q ∈ U55 :=
  fun y hy => h y (hX y hy)

theorem mk_mem {Y : List Sy} (h : ∀ y ∈ Y, y = δ ∨ y = d ∨ y = b) : ∀ z ∈ Y.map mk, z = c ∨ z = g := by
  intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  rcases h y hy with rfl | rfl | rfl <;> simp [mk]

theorem u1_left : ∀ y, (y = c ∨ y = g ∨ y = d) → R u1 y (um1 y) .L u1 ∈ U55 := by
  intro y hy; rcases hy with rfl | rfl | rfl <;> decide
theorem u2_right : ∀ y, (y = b ∨ y = δ ∨ y = d) → R u2 y (mk y) .R u2 ∈ U55 := by
  intro y hy; rcases hy with rfl | rfl | rfl <;> decide
theorem u3_left : ∀ y, (y = c ∨ y = g) → R u3 y (um3 y) .L u3 ∈ U55 := by
  intro y hy; rcases hy with rfl | rfl <;> decide
theorem u4_right : ∀ y, (y = b ∨ y = δ) → R u4 y (mk y) .R u4 ∈ U55 := by
  intro y hy; rcases hy with rfl | rfl <;> decide

/-! ## 2. サイクル 1（索引） -/

/-- 群: δ d^r。左の領域はこの並び。 -/
def grp (r : Nat) : List Sy := δ :: rd r

def flat (gs : List Nat) : List Sy := (gs.map grp).flatten

theorem flat_nil : flat [] = [] := rfl
theorem flat_cons (r : Nat) (gs : List Nat) : flat (r :: gs) = grp r ++ flat gs := by simp [flat]
theorem flat_append (gs hs : List Nat) : flat (gs ++ hs) = flat gs ++ flat hs := by simp [flat]

theorem XD_grp (r : Nat) : XD (grp r) := XD_cons (.inl rfl) (XD_rd r)
theorem XD_flat : ∀ gs : List Nat, XD (flat gs)
  | [] => XD_nil
  | r :: gs => by rw [flat_cons]; exact XD_append (XD_grp r) (XD_flat gs)

/-- サイクル 1 の途中: 左の領域 X ++ Y のうち Y に印、語の左端の記号の b を k 個読んだ（g）。
    ヘッドは残り j 個の b の先頭（u1）。 -/
def Acfg (X Y : List Sy) (k j : Nat) (rest : List Sy) : Cfg St Empty Sy :=
  K u1 (X ++ Y.map mk ++ rg k) (rb j ++ δ :: rest)

/-- 1 群ぶんの索引。 -/
theorem G1 (X : List Sy) (r : Nat) {Y : List Sy} (hY : XD Y) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (X ++ grp r) Y k (j + 1) rest) (Acfg X (grp r ++ Y) (k + 1) j rest) := by
  simp only [Acfg, grp]
  rw [show rb (j + 1) ++ δ :: rest = b :: (rb j ++ δ :: rest) from rfl]
  have e1 : X ++ δ :: rd r ++ Y.map mk ++ rg k = (X ++ [δ]) ++ (rd r ++ Y.map mk ++ rg k) := by simp
  rw [e1]
  have hZ : ∀ y ∈ rd r ++ Y.map mk ++ rg k, y = c ∨ y = g ∨ y = d := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with (⟨_, rfl⟩ | hy) | ⟨_, rfl⟩
    · exact .inr (.inr rfl)
    · rcases mk_mem (fun z hz => by rcases hY z hz with h | h <;> simp [h]) y hy with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inl rfl)
  have h1 := sLn (bk := Sy.c) (M := U55) (p := u1) (q := u1) (x := b) (y := g) (by decide)
    (L := (X ++ [δ]) ++ (rd r ++ Y.map mk ++ rg k)) (by simp) (rb j ++ δ :: rest)
  have h2 := swL (bk := Sy.c) (M := U55) (q := u1) um1 (allL um1 _ u1_left hZ)
    (L := X ++ [δ]) (by simp) (g :: (rb j ++ δ :: rest))
  have h3 := sR' (bk := Sy.c) (M := U55) (p := u1) (q := u2) (x := δ) (y := c) (by decide) X
    ((rd r ++ Y.map mk ++ rg k).map um1 ++ g :: (rb j ++ δ :: rest))
  have hW : ∀ y ∈ (rd r ++ Y.map mk ++ rg k).map um1, y = b ∨ y = δ ∨ y = d := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rcases hZ z hz with rfl | rfl | rfl <;> simp [um1]
  have h4 := swR (bk := Sy.c) (M := U55) (q := u2) mk (allR mk _ u2_right hW) (X ++ [c])
    (g :: (rb j ++ δ :: rest))
  have h5 := sR (bk := Sy.c) (M := U55) (p := u2) (q := u1) (x := g) (y := g) (by decide)
    (X ++ [c] ++ ((rd r ++ Y.map mk ++ rg k).map um1).map mk) (rb j ++ δ :: rest)
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans (h4.trans ((Reach.step h5).trans
    (Reach.of_eq ?_)))))
  congr 1
  simp only [List.map_append, mk_um1_mk hY, List.map_replicate]
  simp [mk, um1, rg_succ]

/-- 群の並び gs をまとめて索引する。 -/
theorem C1 (rest : List Sy) : ∀ (gs : List Nat) (X Y : List Sy) (k j : Nat), XD Y →
    Reach (Acfg (X ++ flat gs) Y k (j + gs.length) rest) (Acfg X (flat gs ++ Y) (k + gs.length) j rest)
  | [], X, Y, k, j, _ => by simpa [flat_nil] using Reach.refl _
  | r :: gs, X, Y, k, j, hY => by
    have h1 := C1 rest gs (X ++ grp r) Y k (j + 1) hY
    have h2 := G1 X r (Y := flat gs ++ Y) (XD_append (XD_flat gs) hY) (k + gs.length) j rest
    rw [flat_cons, ← List.append_assoc]
    rw [show j + (r :: gs).length = j + 1 + gs.length by simp; omega]
    refine h1.trans (h2.reach.trans (Reach.of_eq ?_))
    simp only [Acfg, List.length_cons, List.append_assoc, Nat.add_assoc]

/-- サイクル 1 の終わり: 区切りの δ を読み、右端まで掃引して b を印字し、u3 で左へ戻る。 -/
theorem end1 {X : List Sy} (hX : X ≠ []) {Y : List Sy} (hY : XD Y) (n : Nat) {rest : List Sy}
    (hrest : BX rest) :
    Reach1 (Acfg X Y n 0 rest) (K' u3 X (Y.map bd ++ rb n ++ δ :: rest ++ [b])) := by
  simp only [Acfg, List.replicate_zero, List.nil_append]
  have h1 := sR (bk := Sy.c) (M := U55) (p := u1) (q := u2) (x := δ) (y := c) (by decide)
    (X ++ Y.map mk ++ rg n) rest
  have h2 := swR (bk := Sy.c) (M := U55) (q := u2) mk
    (allR mk _ u2_right (fun y hy => by rcases hrest y hy with h | h <;> simp [h]))
    (X ++ Y.map mk ++ rg n ++ [c]) (X := rest) []
  have h3 := sL0n (bk := Sy.c) (M := U55) (p := u2) (q := u3) (y := b) (by decide)
    (L := X ++ Y.map mk ++ rg n ++ [c] ++ rest.map mk) (by simp [hX])
  have hZ : ∀ y ∈ Y.map mk ++ rg n ++ [c] ++ rest.map mk, y = c ∨ y = g := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with ((hy | ⟨_, rfl⟩) | rfl) | hy
    · exact mk_mem (fun z hz => by rcases hY z hz with h | h <;> simp [h]) y hy
    · exact .inr rfl
    · exact .inl rfl
    · exact mk_mem (fun z hz => by rcases hrest z hz with h | h <;> simp [h]) y hy
  have h4 := swL (bk := Sy.c) (M := U55) (q := u3) um3 (allL um3 _ u3_left hZ) hX [b]
  simp only [List.append_nil] at h2
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans ((Reach.of_eq ?_).trans
    (h4.trans (Reach.of_eq ?_)))))
  · simp
  · simp only [List.map_append, um3_mk_XD hY, um3_mk_BX hrest, List.map_replicate]
    simp [um3]

/-- 停止: 索引が左の領域の群をすべて使い切ると、u3 が左端の d を b にして u5 で c を読む。 -/
theorem halt1 {Y : List Sy} (hY : XD Y) (n : Nat) {rest : List Sy} (hrest : BX rest) :
    Reach1 (Acfg [c, d] Y n 0 rest) (K u5 [] (c :: b :: (Y.map bd ++ rb n ++ δ :: rest ++ [b]))) := by
  have h1 := end1 (X := [c, d]) (by simp) hY n hrest
  have h2 := sL' (bk := Sy.c) (M := U55) (p := u3) (q := u5) (x := d) (y := b) (by decide) [] c
    (Y.map bd ++ rb n ++ δ :: rest ++ [b])
  exact h1.trans ((Reach.step h2).trans (Reach.of_eq (by simp [Tape.K'])))

theorem halted_u5 (L : List Sy) (R : List Sy) : Halted U55 (K u5 L (c :: R)) :=
  halted_of (by decide) L R

/-! ## 3. サイクル 2（印字） -/

/-- dddd を読み、右端へ b を印字する。 -/
theorem pb {L : List Sy} (hL : L ≠ []) {W : List Sy} (hW : BX W) :
    Reach (K' u3 (L ++ [d, d, d, d]) W) (K' u3 L ([b, b, b, b] ++ W ++ [b])) := by
  have h1 := sL' (bk := Sy.c) (M := U55) (p := u3) (q := u5) (x := d) (y := b) (by decide)
    (L ++ [d, d]) d W
  have h2 := sL' (bk := Sy.c) (M := U55) (p := u5) (q := u4) (x := d) (y := b) (by decide)
    (L ++ [d]) d (b :: W)
  have h3 := sL' (bk := Sy.c) (M := U55) (p := u4) (q := u2) (x := d) (y := b) (by decide)
    L d (b :: b :: W)
  have h4 := sR' (bk := Sy.c) (M := U55) (p := u2) (q := u2) (x := d) (y := g) (by decide)
    L (b :: b :: b :: W)
  have hbw : BX (b :: b :: b :: W) := BX_cons (.inl rfl) (BX_cons (.inl rfl) (BX_cons (.inl rfl) hW))
  have h5 := swR (bk := Sy.c) (M := U55) (q := u2) mk
    (allR mk _ u2_right (fun y hy => by rcases hbw y hy with h | h <;> simp [h]))
    (L ++ [g]) (X := b :: b :: b :: W) []
  have h6 := sL0n (bk := Sy.c) (M := U55) (p := u2) (q := u3) (y := b) (by decide)
    (L := L ++ [g] ++ (b :: b :: b :: W).map mk) (by simp)
  have hZ : ∀ y ∈ [g] ++ (b :: b :: b :: W).map mk, y = c ∨ y = g := by
    intro y hy; rcases List.mem_append.mp hy with h | h
    · simp at h; exact .inr h
    · exact mk_mem (fun z hz => by rcases hbw z hz with h | h <;> simp [h]) y h
  have h7 := swL (bk := Sy.c) (M := U55) (q := u3) um3 (allL um3 _ u3_left hZ) hL [b]
  simp only [List.append_nil] at h5
  refine (Reach.of_eq (by simp)).trans ((Reach.step h1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step h2).trans ((Reach.of_eq (by simp)).trans ((Reach.step h3).trans
    ((Reach.step h4).trans (h5.trans ((Reach.step h6).trans ((Reach.of_eq (by simp)).trans
    (h7.trans (Reach.of_eq ?_)))))))))))
  simp only [List.map_append, List.map_cons, List.map_nil, um3_mk_BX hW]
  simp [um3, mk]

/-- δdd を読み、右端へ δ を印字する。 -/
theorem px {L : List Sy} (hL : L ≠ []) {W : List Sy} (hW : BX W) :
    Reach (K' u3 (L ++ [δ, d, d]) W) (K' u3 L ([δ, b, b] ++ W ++ [δ])) := by
  have h1 := sL' (bk := Sy.c) (M := U55) (p := u3) (q := u5) (x := d) (y := b) (by decide)
    (L ++ [δ]) d W
  have h2 := sL' (bk := Sy.c) (M := U55) (p := u5) (q := u4) (x := d) (y := b) (by decide)
    L δ (b :: W)
  have h3 := sR' (bk := Sy.c) (M := U55) (p := u4) (q := u4) (x := δ) (y := c) (by decide)
    L (b :: b :: W)
  have hbw : BX (b :: b :: W) := BX_cons (.inl rfl) (BX_cons (.inl rfl) hW)
  have h4 := swR (bk := Sy.c) (M := U55) (q := u4) mk
    (allR mk _ u4_right hbw) (L ++ [c]) (X := b :: b :: W) []
  have h5 := sL0n (bk := Sy.c) (M := U55) (p := u4) (q := u3) (y := δ) (by decide)
    (L := L ++ [c] ++ (b :: b :: W).map mk) (by simp)
  have hZ : ∀ y ∈ [c] ++ (b :: b :: W).map mk, y = c ∨ y = g := by
    intro y hy; rcases List.mem_append.mp hy with h | h
    · simp at h; exact .inl h
    · exact mk_mem (fun z hz => by rcases hbw z hz with h | h <;> simp [h]) y h
  have h6 := swL (bk := Sy.c) (M := U55) (q := u3) um3 (allL um3 _ u3_left hZ) hL [δ]
  simp only [List.append_nil] at h4
  refine (Reach.of_eq (by simp)).trans ((Reach.step h1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step h2).trans ((Reach.step h3).trans (h4.trans ((Reach.step h5).trans
    ((Reach.of_eq (by simp)).trans (h6.trans (Reach.of_eq ?_)))))))))
  simp only [List.map_append, List.map_cons, List.map_nil, um3_mk_BX hW]
  simp [um3, mk]

/-- 規則の終わり: u3 が δ を読み、右へ向き直ってサイクル 3 へ。 -/
theorem pend (L W : List Sy) : Reach (K' u3 (L ++ [δ]) W) (K u3 (L ++ [δ]) W) :=
  Reach.step (sR' (bk := Sy.c) (M := U55) (p := u3) (q := u3) (x := δ) (y := δ) (by decide) L W)

/-- d^{4n} を読み、右端へ b^n を印字する。 -/
theorem pbs {L : List Sy} (hL : L ≠ []) : ∀ (n : Nat) {W : List Sy}, BX W →
    Reach (K' u3 (L ++ rd (4 * n)) W) (K' u3 L (rb (4 * n) ++ W ++ rb n))
  | 0, W, _ => by simpa using Reach.refl _
  | n + 1, W, hW => by
    have e : L ++ rd (4 * (n + 1)) = (L ++ rd (4 * n)) ++ [d, d, d, d] := by
      rw [rd4, List.append_assoc]
    rw [e]
    have h1 := pb (L := L ++ rd (4 * n)) (by simp [hL]) hW
    have hW' : BX ([b, b, b, b] ++ W ++ [b]) := BX_append (BX_append (BX_rb 4) hW) (BX_rb 1)
    have h2 := pbs hL n hW'
    refine h1.trans (h2.trans (Reach.of_eq ?_))
    congr 1
    rw [rb4, rb_cons]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

/-- δ d^{4j+2} を読み、右端へ b^j δ を印字する（記号 a の符号の印字）。 -/
theorem pa {L : List Sy} (hL : L ≠ []) (j : Nat) {W : List Sy} (hW : BX W) :
    Reach (K' u3 (L ++ [δ] ++ rd (4 * j + 2)) W)
      (K' u3 L ([δ, b, b] ++ rb (4 * j) ++ W ++ rb j ++ [δ])) := by
  have e : L ++ [δ] ++ rd (4 * j + 2) = (L ++ [δ, d, d]) ++ rd (4 * j) := by
    rw [rd42]; simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
  rw [e]
  have h1 := pbs (L := L ++ [δ, d, d]) (by simp) j hW
  have h2 := px hL (W := rb (4 * j) ++ W ++ rb j) (BX_append (BX_append (BX_rb _) hW) (BX_rb j))
  exact h1.trans (h2.trans (Reach.of_eq (by simp)))

/-! ## 4. サイクル 3（復元） -/

/-- δ と bb の並び。 -/
inductive EvenTok : List Sy → Prop
  | nil : EvenTok []
  | δ {W : List Sy} : EvenTok W → EvenTok (δ :: W)
  | bb {W : List Sy} : EvenTok W → EvenTok (b :: b :: W)

theorem EvenTok.append {W V : List Sy} (h : EvenTok W) (hV : EvenTok V) : EvenTok (W ++ V) := by
  induction h with
  | nil => exact hV
  | δ _ ih => exact .δ ih
  | bb _ ih => exact .bb ih

theorem EvenTok.rb2 : ∀ n, EvenTok (rb (2 * n))
  | 0 => .nil
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    exact EvenTok.bb (EvenTok.rb2 n)

theorem EvenTok.rb4 (n : Nat) : EvenTok (rb (4 * n)) := by
  rw [show 4 * n = 2 * (2 * n) by omega]; exact EvenTok.rb2 _

theorem restore {W : List Sy} (hW : EvenTok W) (L Rt : List Sy) :
    Reach (K u3 L (W ++ Rt)) (K u3 (L ++ W.map db) Rt) := by
  induction hW generalizing L with
  | nil => simpa using Reach.refl _
  | @δ W _ ih =>
    have h1 := sR (bk := Sy.c) (M := U55) (p := u3) (q := u3) (x := δ) (y := δ) (by decide) L (W ++ Rt)
    exact (Reach.step h1).trans ((ih _).trans (Reach.of_eq (by simp [db])))
  | @bb W _ ih =>
    have h1 := sR (bk := Sy.c) (M := U55) (p := u3) (q := u5) (x := b) (y := d) (by decide) L
      (b :: (W ++ Rt))
    have h2 := sR (bk := Sy.c) (M := U55) (p := u5) (q := u3) (x := b) (y := d) (by decide)
      (L ++ [d]) (W ++ Rt)
    exact (Reach.step h1).trans ((Reach.step h2).trans ((ih _).trans (Reach.of_eq (by simp [db]))))

theorem fin3 (L Rt : List Sy) : Reach (K u3 L (b :: δ :: Rt)) (K u1 (L ++ [d, d]) Rt) := by
  have h1 := sR (bk := Sy.c) (M := U55) (p := u3) (q := u5) (x := b) (y := d) (by decide) L (δ :: Rt)
  have h2 := sR (bk := Sy.c) (M := U55) (p := u5) (q := u1) (x := δ) (y := d) (by decide) (L ++ [d]) Rt
  exact (Reach.step h1).trans ((Reach.step h2).trans (Reach.of_eq (by simp)))

end UTM.NW55
