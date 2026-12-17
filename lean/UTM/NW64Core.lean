/-
  Neary–Woods の小型万能チューリング機械 U_{6,4} の機械語レベルの補題。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126, §3.4, Table 12 (p. 119)。
  MCU 2007 (LNCS 4664) の Table 11、Neary の博士論文（2008）の Table 6.2.10 と同一
  （3 つの PDF から語の座標で機械的に取り出して照合。`tools/nw_extract.py`）。

  記号 c（空白）・b・δ・g、状態 u1..u6。規則の無い組は (u6, c) だけ（⟨B⟩ の左端の c で止まる）。

  1 サイクルの流れ（U_{5,5} と同じ型。規則の符号の文字は g で、印の g と同じ記号）:
  * サイクル 1（索引）: 語の左端の記号 b^n δ の b を 1 個読むたびに、左の領域の δ を右から 1 個ずつ
    印 c に変える（u1 が左へ戻りながら印を一旦外し g を b にし、u2 が右へ付け直す）。
  * 区切りの δ で u2 が右端まで掃引し、g・b を印字（u5）、u3 が左へ戻りながら印を外す（g は b になる）。
  * サイクル 2（印字）: u3 が止まった記号 x（δ か b）の左を u5・u6・u4 で読み、ggg なら右端へ bb、
    δgg なら δb を印字。u5 が δ を読むと終わり。
  * サイクル 3（復元）: u5/u6 が右へ進みながら b を g に戻し、語の左端の記号の区切り δ を u6 で読んで
    u1 に戻る（読み終えた記号 b^n δ は g^{n+1} = S^{(n+1)/2} になる）。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.Tape

namespace UTM.NW64

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape

/-! ## 0. 機械 -/

/-- テープ記号。`c` が空白。 -/
inductive Sy where
  | c
  | b
  | δ
  | g
  deriving DecidableEq, Repr

/-- 状態 u1..u6。 -/
inductive St where
  | u1 | u2 | u3 | u4 | u5 | u6
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- U_{6,4} の表（Neary–Woods 2009, Table 12）。23 本。 -/
def U64 : Machine St Empty Sy :=
  [ R u1 g b .L u1, R u1 b g .L u1, R u1 δ c .R u2, R u1 c δ .L u1,
    R u2 g g .R u1, R u2 b g .R u2, R u2 δ c .R u2, R u2 c g .R u5,
    R u3 g b .L u3, R u3 b b .L u5, R u3 δ δ .L u5, R u3 c δ .L u3,
    R u4 g b .R u2, R u4 b g .R u4, R u4 δ c .R u4, R u4 c c .R u5,
    R u5 g b .L u6, R u5 b g .R u6, R u5 δ δ .R u5, R u5 c b .L u3,
    R u6 g b .L u4, R u6 b g .R u5, R u6 δ g .R u1 ]

theorem U64_length : U64.length = 23 := rfl

theorem U64_det : Deterministic U64 := by decide

abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.c q L R
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.c q L R
theorem K'_snoc' (q : St) (L R : List Sy) (z : Sy) : K' q (L ++ [z]) R = K q L (z :: R) :=
  Tape.K'_snoc q L R z
abbrev Reach := URTM.CTSH.Sim.Reach U64
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U64

/-! ## 1. 写像と記号列 -/

abbrev rb (n : Nat) : List Sy := List.replicate n b
abbrev rg (n : Nat) : List Sy := List.replicate n g

/-- 印: δ ↦ c、b ↦ g（u2・u4 の右への掃引）。 -/
def mk : Sy → Sy
  | δ => c
  | b => g
  | y => y

/-- 印を外す（u1・u3 の左への掃引）: g ↦ b、c ↦ δ。 -/
def um : Sy → Sy
  | g => b
  | c => δ
  | y => y

/-- g ↦ b（サイクル 1 を終えた左の領域）。 -/
def gb : Sy → Sy
  | g => b
  | y => y

/-- b ↦ g（サイクル 3 の復元）。 -/
def bg : Sy → Sy
  | b => g
  | y => y

/-- δ と g だけの語（左の領域）。 -/
def XG (X : List Sy) : Prop := ∀ y ∈ X, y = δ ∨ y = g
/-- b と δ だけの語（語の符号・印字）。 -/
def BX (X : List Sy) : Prop := ∀ y ∈ X, y = b ∨ y = δ

theorem XG_append {X Y : List Sy} (h1 : XG X) (h2 : XG Y) : XG (X ++ Y) := by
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
theorem XG_cons {y : Sy} {X : List Sy} (hy : y = δ ∨ y = g) (h : XG X) : XG (y :: X) := by
  intro z hz; rcases List.mem_cons.mp hz with h' | h'
  · exact h' ▸ hy
  · exact h z h'
theorem BX_nil : BX [] := by simp [BX]
theorem XG_nil : XG [] := by simp [XG]
theorem BX_rb (n : Nat) : BX (rb n) := by simp [BX, List.mem_replicate]
theorem XG_rg (n : Nat) : XG (rg n) := by simp [XG, List.mem_replicate]
theorem BX_δ : BX [δ] := BX_cons (.inr rfl) BX_nil

theorem rb_succ (n : Nat) : rb (n + 1) = rb n ++ [b] := List.replicate_succ'
theorem rg_succ (n : Nat) : rg (n + 1) = rg n ++ [g] := List.replicate_succ'
theorem rb_add (n m : Nat) : rb (n + m) = rb n ++ rb m := List.replicate_append_replicate.symm
theorem rg_add (n m : Nat) : rg (n + m) = rg n ++ rg m := List.replicate_append_replicate.symm
theorem rb_cons (n : Nat) : rb (n + 1) = b :: rb n := rfl
theorem rg_cons (n : Nat) : rg (n + 1) = g :: rg n := rfl
theorem rb3 (n : Nat) : rb (3 * (n + 1)) = rb (3 * n) ++ [b, b, b] := by
  rw [show 3 * (n + 1) = 3 * n + 3 by omega, rb_add]; rfl
theorem rg3 (n : Nat) : rg (3 * (n + 1)) = rg (3 * n) ++ [g, g, g] := by
  rw [show 3 * (n + 1) = 3 * n + 3 by omega, rg_add]; rfl
theorem rg32 (n : Nat) : rg (3 * n + 2) = [g, g] ++ rg (3 * n) := by
  rw [show 3 * n + 2 = 2 + 3 * n by omega, rg_add]; rfl

theorem mk_um_mk {Y : List Sy} (h : XG Y) : ((Y.map mk).map um).map mk = Y.map mk := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem um_mk_XG {Y : List Sy} (h : XG Y) : (Y.map mk).map um = Y.map gb := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem um_mk_BX {Y : List Sy} (h : BX Y) : (Y.map mk).map um = Y := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem bg_gb_XG {Y : List Sy} (h : XG Y) : (Y.map gb).map bg = Y := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons]
    rw [ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem BX_gb_XG {Y : List Sy} (h : XG Y) : BX (Y.map gb) := by
  intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  rcases h y hy with rfl | rfl
  · exact .inr rfl
  · exact .inl rfl

theorem allR {q : St} (f : Sy → Sy) (P : Sy → Prop) (h : ∀ y, P y → R q y (f y) .R q ∈ U64)
    {X : List Sy} (hX : ∀ y ∈ X, P y) : ∀ y ∈ X, R q y (f y) .R q ∈ U64 :=
  fun y hy => h y (hX y hy)
theorem allL {q : St} (f : Sy → Sy) (P : Sy → Prop) (h : ∀ y, P y → R q y (f y) .L q ∈ U64)
    {X : List Sy} (hX : ∀ y ∈ X, P y) : ∀ y ∈ X, R q y (f y) .L q ∈ U64 :=
  fun y hy => h y (hX y hy)

theorem mk_mem {Y : List Sy} (h : ∀ y ∈ Y, y = δ ∨ y = g ∨ y = b) : ∀ z ∈ Y.map mk, z = c ∨ z = g := by
  intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  rcases h y hy with rfl | rfl | rfl <;> simp [mk]

theorem mk_BX {Y : List Sy} (h : BX Y) : ∀ z ∈ Y.map mk, z = c ∨ z = g :=
  mk_mem (fun y hy => by rcases h y hy with h' | h' <;> simp [h'])

theorem u1_left : ∀ y, (y = c ∨ y = g) → R u1 y (um y) .L u1 ∈ U64 := by
  intro y hy; rcases hy with rfl | rfl <;> decide
theorem u2_right : ∀ y, (y = b ∨ y = δ) → R u2 y (mk y) .R u2 ∈ U64 := by
  intro y hy; rcases hy with rfl | rfl <;> decide
theorem u3_left : ∀ y, (y = c ∨ y = g) → R u3 y (um y) .L u3 ∈ U64 := by
  intro y hy; rcases hy with rfl | rfl <;> decide
theorem u4_right : ∀ y, (y = b ∨ y = δ) → R u4 y (mk y) .R u4 ∈ U64 := by
  intro y hy; rcases hy with rfl | rfl <;> decide
theorem u3_x : ∀ y, (y = b ∨ y = δ) → R u3 y y .L u5 ∈ U64 := by
  intro y hy; rcases hy with rfl | rfl <;> decide

/-! ## 2. サイクル 1（索引） -/

/-- 群: δ g^r。左の領域はこの並び。 -/
def grp (r : Nat) : List Sy := δ :: rg r

def flat (gs : List Nat) : List Sy := (gs.map grp).flatten

theorem flat_nil : flat [] = [] := rfl
theorem flat_cons (r : Nat) (gs : List Nat) : flat (r :: gs) = grp r ++ flat gs := by simp [flat]
theorem flat_append (gs hs : List Nat) : flat (gs ++ hs) = flat gs ++ flat hs := by simp [flat]

theorem XG_grp (r : Nat) : XG (grp r) := XG_cons (.inl rfl) (XG_rg r)
theorem XG_flat : ∀ gs : List Nat, XG (flat gs)
  | [] => XG_nil
  | r :: gs => by rw [flat_cons]; exact XG_append (XG_grp r) (XG_flat gs)

/-- サイクル 1 の途中: 左の領域 X ++ Y のうち Y に印、語の左端の記号の b を k 個読んだ（g）。 -/
def Acfg (X Y : List Sy) (k j : Nat) (rest : List Sy) : Cfg St Empty Sy :=
  K u1 (X ++ Y.map mk ++ rg k) (rb j ++ δ :: rest)

/-- 1 群ぶんの索引。 -/
theorem G1 (X : List Sy) (r : Nat) {Y : List Sy} (hY : XG Y) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (X ++ grp r) Y k (j + 1) rest) (Acfg X (grp r ++ Y) (k + 1) j rest) := by
  simp only [Acfg, grp]
  rw [show rb (j + 1) ++ δ :: rest = b :: (rb j ++ δ :: rest) from rfl]
  have e1 : X ++ δ :: rg r ++ Y.map mk ++ rg k = (X ++ [δ]) ++ (rg r ++ Y.map mk ++ rg k) := by simp
  rw [e1]
  have hZ : ∀ y ∈ rg r ++ Y.map mk ++ rg k, y = c ∨ y = g := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with (⟨_, rfl⟩ | hy) | ⟨_, rfl⟩
    · exact .inr rfl
    · exact mk_mem (fun z hz => by rcases hY z hz with h | h <;> simp [h]) y hy
    · exact .inr rfl
  have h1 := sLn (bk := Sy.c) (M := U64) (p := u1) (q := u1) (x := b) (y := g) (by decide)
    (L := (X ++ [δ]) ++ (rg r ++ Y.map mk ++ rg k)) (by simp) (rb j ++ δ :: rest)
  have h2 := swL (bk := Sy.c) (M := U64) (q := u1) um (allL um _ u1_left hZ)
    (L := X ++ [δ]) (by simp) (g :: (rb j ++ δ :: rest))
  have h3 := sR' (bk := Sy.c) (M := U64) (p := u1) (q := u2) (x := δ) (y := c) (by decide) X
    ((rg r ++ Y.map mk ++ rg k).map um ++ g :: (rb j ++ δ :: rest))
  have hW : BX ((rg r ++ Y.map mk ++ rg k).map um) := by
    intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rcases hZ z hz with rfl | rfl <;> simp [um]
  have h4 := swR (bk := Sy.c) (M := U64) (q := u2) mk (allR mk _ u2_right hW) (X ++ [c])
    (g :: (rb j ++ δ :: rest))
  have h5 := sR (bk := Sy.c) (M := U64) (p := u2) (q := u1) (x := g) (y := g) (by decide)
    (X ++ [c] ++ ((rg r ++ Y.map mk ++ rg k).map um).map mk) (rb j ++ δ :: rest)
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans (h4.trans ((Reach.step h5).trans
    (Reach.of_eq ?_)))))
  congr 1
  simp only [List.map_append, mk_um_mk hY, List.map_replicate]
  simp [mk, um, rg_succ]

/-- 群の並び gs をまとめて索引する。 -/
theorem C1 (rest : List Sy) : ∀ (gs : List Nat) (X Y : List Sy) (k j : Nat), XG Y →
    Reach (Acfg (X ++ flat gs) Y k (j + gs.length) rest) (Acfg X (flat gs ++ Y) (k + gs.length) j rest)
  | [], X, Y, k, j, _ => by simpa [flat_nil] using Reach.refl _
  | r :: gs, X, Y, k, j, hY => by
    have h1 := C1 rest gs (X ++ grp r) Y k (j + 1) hY
    have h2 := G1 X r (Y := flat gs ++ Y) (XG_append (XG_flat gs) hY) (k + gs.length) j rest
    rw [flat_cons, ← List.append_assoc]
    rw [show j + (r :: gs).length = j + 1 + gs.length by simp; omega]
    refine h1.trans (h2.reach.trans (Reach.of_eq ?_))
    simp only [Acfg, List.length_cons, List.append_assoc, Nat.add_assoc]

/-- サイクル 1 の終わり: 区切りの δ を読み、右端まで掃引して g b を印字し、u3 で左へ戻る。 -/
theorem end1 {X : List Sy} (hX : X ≠ []) {Y : List Sy} (hY : XG Y) (n : Nat) {rest : List Sy}
    (hrest : BX rest) :
    Reach1 (Acfg X Y n 0 rest) (K' u3 X (Y.map gb ++ rb n ++ δ :: rest ++ [b, b])) := by
  simp only [Acfg, List.replicate_zero, List.nil_append]
  have h1 := sR (bk := Sy.c) (M := U64) (p := u1) (q := u2) (x := δ) (y := c) (by decide)
    (X ++ Y.map mk ++ rg n) rest
  have h2 := swR (bk := Sy.c) (M := U64) (q := u2) mk (allR mk _ u2_right hrest)
    (X ++ Y.map mk ++ rg n ++ [c]) (X := rest) []
  have h3 := sR0 (bk := Sy.c) (M := U64) (p := u2) (q := u5) (y := g) (by decide)
    (X ++ Y.map mk ++ rg n ++ [c] ++ rest.map mk)
  have h4 := sL0n (bk := Sy.c) (M := U64) (p := u5) (q := u3) (y := b) (by decide)
    (L := X ++ Y.map mk ++ rg n ++ [c] ++ rest.map mk ++ [g]) (by simp)
  have hZ : ∀ y ∈ Y.map mk ++ rg n ++ [c] ++ rest.map mk ++ [g], y = c ∨ y = g := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with (((hy | ⟨_, rfl⟩) | rfl) | hy) | rfl
    · exact mk_mem (fun z hz => by rcases hY z hz with h | h <;> simp [h]) y hy
    · exact .inr rfl
    · exact .inl rfl
    · exact mk_BX hrest y hy
    · exact .inr rfl
  have h5 := swL (bk := Sy.c) (M := U64) (q := u3) um (allL um _ u3_left hZ) hX [b]
  simp only [List.append_nil] at h2
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans ((Reach.step h4).trans
    ((Reach.of_eq ?_).trans (h5.trans (Reach.of_eq ?_))))))
  · simp
  · simp only [List.map_append, um_mk_XG hY, um_mk_BX hrest, List.map_replicate]
    simp [um]

/-- 停止: 索引が左の領域の群をすべて使い切ると、u3・u5 が H の b・g を読み、u6 で c を読む。 -/
theorem halt1 {Y : List Sy} (hY : XG Y) (n : Nat) {rest : List Sy} (hrest : BX rest) :
    Reach1 (Acfg [c, g, b] Y n 0 rest)
      (K u6 [] (c :: b :: b :: (Y.map gb ++ rb n ++ δ :: rest ++ [b, b]))) := by
  have h1 := end1 (X := [c, g, b]) (by simp) hY n hrest
  have h2 := sL' (bk := Sy.c) (M := U64) (p := u3) (q := u5) (x := b) (y := b) (by decide) [c] g
    (Y.map gb ++ rb n ++ δ :: rest ++ [b, b])
  have h3 := sL' (bk := Sy.c) (M := U64) (p := u5) (q := u6) (x := g) (y := b) (by decide) [] c
    (b :: (Y.map gb ++ rb n ++ δ :: rest ++ [b, b]))
  exact h1.trans ((Reach.step h2).trans ((Reach.step h3).trans (Reach.of_eq (by simp [Tape.K']))))

theorem halted_u6 (L : List Sy) (R : List Sy) : Halted U64 (K u6 L (c :: R)) :=
  halted_of (by decide) L R

/-! ## 3. サイクル 2（印字） -/

/-- u3 が x（b か δ）の上にいて、その左が ggg: 右端へ bb を印字し、u3 は新しい b の上に戻る。 -/
theorem pbb (L : List Sy) {V : List Sy} (hV : BX V) (hne : V ≠ []) :
    Reach (K u3 (L ++ [g, g, g]) V) (K u3 L (b :: b :: b :: V ++ [b, b])) := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := hV x (List.mem_cons_self ..)
  have h1 := sLn (bk := Sy.c) (M := U64) (p := u3) (q := u5) (x := x) (y := x) (u3_x x hx)
    (L := L ++ [g, g, g]) (by simp) W
  have h2 := sL' (bk := Sy.c) (M := U64) (p := u5) (q := u6) (x := g) (y := b) (by decide)
    (L ++ [g]) g (x :: W)
  have h3 := sL' (bk := Sy.c) (M := U64) (p := u6) (q := u4) (x := g) (y := b) (by decide)
    L g (b :: x :: W)
  have h4 := sR' (bk := Sy.c) (M := U64) (p := u4) (q := u2) (x := g) (y := b) (by decide)
    L (b :: b :: x :: W)
  have hbw : BX (b :: b :: x :: W) := BX_cons (.inl rfl) (BX_cons (.inl rfl) hV)
  have h5 := swR (bk := Sy.c) (M := U64) (q := u2) mk (allR mk _ u2_right hbw)
    (L ++ [b]) (X := b :: b :: x :: W) []
  have h6 := sR0 (bk := Sy.c) (M := U64) (p := u2) (q := u5) (y := g) (by decide)
    (L ++ [b] ++ (b :: b :: x :: W).map mk)
  have h7 := sL0n (bk := Sy.c) (M := U64) (p := u5) (q := u3) (y := b) (by decide)
    (L := L ++ [b] ++ (b :: b :: x :: W).map mk ++ [g]) (by simp)
  have hZ : ∀ y ∈ (b :: b :: x :: W).map mk ++ [g], y = c ∨ y = g := by
    intro y hy; rcases List.mem_append.mp hy with h | h
    · exact mk_BX hbw y h
    · simp at h; exact .inr h
  have h8 := swL (bk := Sy.c) (M := U64) (q := u3) um (allL um _ u3_left hZ) (L := L ++ [b])
    (by simp) [b]
  simp only [List.append_nil] at h5
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans ((Reach.step h2).trans
    ((Reach.of_eq (by simp)).trans ((Reach.step h3).trans ((Reach.step h4).trans (h5.trans
    ((Reach.step h6).trans ((Reach.step h7).trans ((Reach.of_eq (by simp)).trans (h8.trans
    (Reach.of_eq ?_)))))))))))
  rw [K'_snoc]
  simp only [List.map_append, um_mk_BX hbw]
  simp [um]

/-- u3 が x の上にいて、その左が δgg: 右端へ δb を印字し、u3 は δ のさらに左の記号の上に戻る。 -/
theorem pdb {L : List Sy} (hL : L ≠ []) {V : List Sy} (hV : BX V) (hne : V ≠ []) :
    Reach (K u3 (L ++ [δ, g, g]) V) (K' u3 L (δ :: b :: b :: V ++ [δ, b])) := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := hV x (List.mem_cons_self ..)
  have h1 := sLn (bk := Sy.c) (M := U64) (p := u3) (q := u5) (x := x) (y := x) (u3_x x hx)
    (L := L ++ [δ, g, g]) (by simp) W
  have h2 := sL' (bk := Sy.c) (M := U64) (p := u5) (q := u6) (x := g) (y := b) (by decide)
    (L ++ [δ]) g (x :: W)
  have h3 := sL' (bk := Sy.c) (M := U64) (p := u6) (q := u4) (x := g) (y := b) (by decide)
    L δ (b :: x :: W)
  have h4 := sR' (bk := Sy.c) (M := U64) (p := u4) (q := u4) (x := δ) (y := c) (by decide)
    L (b :: b :: x :: W)
  have hbw : BX (b :: b :: x :: W) := BX_cons (.inl rfl) (BX_cons (.inl rfl) hV)
  have h5 := swR (bk := Sy.c) (M := U64) (q := u4) mk (allR mk _ u4_right hbw)
    (L ++ [c]) (X := b :: b :: x :: W) []
  have h6 := sR0 (bk := Sy.c) (M := U64) (p := u4) (q := u5) (y := c) (by decide)
    (L ++ [c] ++ (b :: b :: x :: W).map mk)
  have h7 := sL0n (bk := Sy.c) (M := U64) (p := u5) (q := u3) (y := b) (by decide)
    (L := L ++ [c] ++ (b :: b :: x :: W).map mk ++ [c]) (by simp)
  have hZ : ∀ y ∈ [c] ++ (b :: b :: x :: W).map mk ++ [c], y = c ∨ y = g := by
    intro y hy; simp only [List.mem_append] at hy
    rcases hy with (h | h) | h
    · simp at h; exact .inl h
    · exact mk_BX hbw y h
    · simp at h; exact .inl h
  have h8 := swL (bk := Sy.c) (M := U64) (q := u3) um (allL um _ u3_left hZ) hL [b]
  simp only [List.append_nil] at h5
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans ((Reach.step h2).trans
    ((Reach.of_eq (by simp)).trans ((Reach.step h3).trans ((Reach.step h4).trans (h5.trans
    ((Reach.step h6).trans ((Reach.step h7).trans ((Reach.of_eq (by simp)).trans (h8.trans
    (Reach.of_eq ?_)))))))))))
  simp only [List.map_append, um_mk_BX hbw]
  simp [um]

/-- 規則の終わり: u3 が x の上、その左が δ: u5 が δ を読み、右へ向き直ってサイクル 3 へ。 -/
theorem pend (L : List Sy) {V : List Sy} (hV : BX V) (hne : V ≠ []) :
    Reach (K u3 (L ++ [δ]) V) (K u5 (L ++ [δ]) V) := by
  obtain ⟨x, W, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := hV x (List.mem_cons_self ..)
  have h1 := sLn (bk := Sy.c) (M := U64) (p := u3) (q := u5) (x := x) (y := x) (u3_x x hx)
    (L := L ++ [δ]) (by simp) W
  have h2 := sR' (bk := Sy.c) (M := U64) (p := u5) (q := u5) (x := δ) (y := δ) (by decide) L (x :: W)
  exact (Reach.step h1).trans (Reach.step h2)

/-- g^{3n} を読み、右端へ b^{2n} を印字する。 -/
theorem pbbs (L : List Sy) : ∀ (n : Nat) {V : List Sy}, BX V → V ≠ [] →
    Reach (K u3 (L ++ rg (3 * n)) V) (K u3 L (rb (3 * n) ++ V ++ rb (2 * n)))
  | 0, V, _, _ => by simpa using Reach.refl _
  | n + 1, V, hV, hne => by
    rw [rg3, ← List.append_assoc]
    have h1 := pbb (L ++ rg (3 * n)) hV hne
    have hV' : BX (b :: b :: b :: V ++ [b, b]) :=
      BX_append (BX_cons (.inl rfl) (BX_cons (.inl rfl) (BX_cons (.inl rfl) hV))) (BX_rb 2)
    have h2 := pbbs L n hV' (by simp)
    refine h1.trans (h2.trans (Reach.of_eq ?_))
    rw [rb3, show 2 * (n + 1) = 2 + 2 * n by omega, rb_add]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    rfl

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

theorem restore {W : List Sy} (hW : EvenTok W) (L Rt : List Sy) :
    Reach (K u5 L (W ++ Rt)) (K u5 (L ++ W.map bg) Rt) := by
  induction hW generalizing L with
  | nil => simpa using Reach.refl _
  | @δ W _ ih =>
    have h1 := sR (bk := Sy.c) (M := U64) (p := u5) (q := u5) (x := δ) (y := δ) (by decide) L (W ++ Rt)
    exact (Reach.step h1).trans ((ih _).trans (Reach.of_eq (by simp [bg])))
  | @bb W _ ih =>
    have h1 := sR (bk := Sy.c) (M := U64) (p := u5) (q := u6) (x := b) (y := g) (by decide) L
      (b :: (W ++ Rt))
    have h2 := sR (bk := Sy.c) (M := U64) (p := u6) (q := u5) (x := b) (y := g) (by decide)
      (L ++ [g]) (W ++ Rt)
    exact (Reach.step h1).trans ((Reach.step h2).trans ((ih _).trans (Reach.of_eq (by simp [bg]))))

theorem fin3 (L Rt : List Sy) : Reach (K u5 L (b :: δ :: Rt)) (K u1 (L ++ [g, g]) Rt) := by
  have h1 := sR (bk := Sy.c) (M := U64) (p := u5) (q := u6) (x := b) (y := g) (by decide) L (δ :: Rt)
  have h2 := sR (bk := Sy.c) (M := U64) (p := u6) (q := u1) (x := δ) (y := g) (by decide) (L ++ [g]) Rt
  exact (Reach.step h1).trans ((Reach.step h2).trans (Reach.of_eq (by simp)))

end UTM.NW64
