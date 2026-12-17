/-
  Kudlek–Rogozhin の小型万能チューリング機械 UTM(3,9) の機械語レベルの補題。

  出典: M. Kudlek and Yu. Rogozhin, "A Universal Turing Machine with 3 States and 9 Symbols",
  Developments in Language Theory (DLT 2001), LNCS 2295, Springer, 2002, pp. 311–318。
  表は §3（p. 314）。

  記号は ←1（空白）, 1, →1, b, ←b, →b, c, ←c, →c（ここでは `L1 one R1 b Lb Rb c Lc Rc`）、
  状態 q1, q2, q3。規則の無い組 (q3, →1) で停止する（26 規則）。

  テープの見方（この形式化の要点）: 符号の上のセルは、抽象的な文字 `Ab`（bee, one, cee）の
  「相」を変えながら掃引される。相は A（b 1 c）, A'（→b 1 c）, B（←b ←1 ←c）, C（→b →1 →c）,
  D（←b ←c ←1）の 5 つ（D は 1 と c が入れ替わる）。状態と向きごとの書換えが相を写す:
  q2 右: A', C → B、q2 左: B → C、q1 右: C → D、q3 左: D → A'、q3 右: A' → A。
  第 1 段（索引）の往復では q1 左が B → E（←b ↦ b, ←1 ↦ →c）、q1 右が E → B。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.Tape

namespace UTM.KR39

open URTM URTM.KState URTM.CTSH.Sim

/-! ## 0. 機械 -/

/-- テープ記号。`L1` = ←1 が空白。 -/
inductive Sy where
  | L1 | one | R1 | b | Lb | Rb | c | Lc | Rc
  deriving DecidableEq, Repr

inductive St where
  | q1 | q2 | q3
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- UTM(3,9) の表（Kudlek–Rogozhin 2002, p. 314。列 q1・q2・q3 の順、各列は b ←b →b 1 →1 ←1 c ←c →c）。
    (q3, →1) は停止（規則なし）。 -/
def U39 : Machine St Empty Sy :=
  [ R q1 b Lb .R q1, R q1 Lb b .L q1, R q1 Rb Lb .R q1,
    R q1 one Rc .L q1, R q1 R1 Lc .R q1, R q1 L1 Rc .L q1,
    R q1 c R1 .L q2, R q1 Lc one .L q3, R q1 Rc L1 .R q1,
    R q2 b Rb .L q3, R q2 Lb Rb .L q2, R q2 Rb Lb .R q2,
    R q2 one L1 .R q2, R q2 R1 L1 .R q2, R q2 L1 R1 .L q2,
    R q2 c Lc .R q2, R q2 Lc Rc .L q2, R q2 Rc Lc .R q2,
    R q3 b Rc .R q1, R q3 Lb Rb .L q3, R q3 Rb b .R q3,
    R q3 one one .R q3,                 R q3 L1 c .L q3,
    R q3 c one .R q1, R q3 Lc one .L q3, R q3 Rc Rb .L q2 ]

theorem U39_length : U39.length = 26 := rfl

theorem U39_det : Deterministic U39 := by decide

/-! ## 1. 配置 `K q L R` と 1 ステップ（`Tape.lean` の補題を UTM(3,9)・空白 ←1 に特化） -/

/-- 配置: 状態 q、ヘッドより左（左から並べる）L、ヘッド位置から右 R（R が空ならヘッドは空白）。
    L より左、R より右は空白 ←1。 -/
abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.L1 q L R

/-- ヘッドが L の最後の記号にある配置。 -/
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.L1 q L R

abbrev Reach := URTM.CTSH.Sim.Reach U39
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U39

theorem K'_snoc (q : St) (L R : List Sy) (z : Sy) : K' q (L ++ [z]) R = K q L (z :: R) :=
  Tape.K'_snoc q L R z
theorem rtrans1 {a b e : Cfg St Empty Sy} (h₁ : Reach a b) (h₂ : Reach1 b e) : Reach1 a e :=
  Tape.rtrans1 h₁ h₂
theorem sR {p q : St} {x y : Sy} (hr : R p x y .R q ∈ U39) (L Rt : List Sy) :
    Step U39 (K p L (x :: Rt)) (K q (L ++ [y]) Rt) := Tape.sR hr L Rt
theorem sLn {p q : St} {x y : Sy} (hr : R p x y .L q ∈ U39) {L : List Sy} (hL : L ≠ [])
    (Rt : List Sy) : Step U39 (K p L (x :: Rt)) (K' q L (y :: Rt)) := Tape.sLn hr hL Rt
theorem sL0n {p q : St} {y : Sy} (hr : R p L1 y .L q ∈ U39) {L : List Sy} (hL : L ≠ []) :
    Step U39 (K p L []) (K' q L [y]) := Tape.sL0n hr hL
theorem swR {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .R q ∈ U39)
    (L Rt : List Sy) : Reach (K q L (X ++ Rt)) (K q (L ++ X.map f) Rt) := Tape.swR f hX L Rt
theorem swL {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .L q ∈ U39)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ X) Rt) (K' q L (X.map f ++ Rt)) := Tape.swL f hX hL Rt

/-! ## 2. 抽象的な文字と相 -/

/-- 符号の上のセルの抽象的な文字。 -/
inductive Ab where
  | xb | x1 | xc
  deriving DecidableEq, Repr

open Ab

/-- 相 A: 原典の表記どおり（b, 1, c）。 -/
def pA : Ab → Sy | .xb => b | .x1 => Sy.one | .xc => c
/-- 相 A': b だけ →b。 -/
def pA' : Ab → Sy | .xb => Rb | .x1 => Sy.one | .xc => c
/-- 相 B（←）。 -/
def pB : Ab → Sy | .xb => Lb | .x1 => L1 | .xc => Lc
/-- 相 C（→）。 -/
def pC : Ab → Sy | .xb => Rb | .x1 => R1 | .xc => Rc
/-- 相 D（1 と c が入れ替わる）。 -/
def pD : Ab → Sy | .xb => Lb | .x1 => Lc | .xc => L1

/-- 状態と向きごとの書換え（掃引の関数）。 -/
def f1R : Sy → Sy | b => Lb | Rb => Lb | R1 => Lc | Rc => L1 | x => x
def f1L : Sy → Sy | Lb => b | Sy.one => Rc | L1 => Rc | x => x
def f2R : Sy → Sy | Rb => Lb | Sy.one => L1 | R1 => L1 | c => Lc | Rc => Lc | x => x

/-- 抽象的な語の掃引（右）: 各文字で φ a ↦ ψ a の右向きの規則があれば。 -/
theorem swRab {q : St} (φ ψ : Ab → Sy) {W : List Ab} (hW : ∀ a ∈ W, R q (φ a) (ψ a) .R q ∈ U39)
    (L Rt : List Sy) : Reach (K q L (W.map φ ++ Rt)) (K q (L ++ W.map ψ) Rt) :=
  Tape.swRab φ ψ hW L Rt

/-- 抽象的な語の掃引（左）。 -/
theorem swLab {q : St} (φ ψ : Ab → Sy) {W : List Ab} (hW : ∀ a ∈ W, R q (φ a) (ψ a) .L q ∈ U39)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ W.map φ) Rt) (K' q L (W.map ψ ++ Rt)) := Tape.swLab φ ψ hW hL Rt

/-- xb と x1 だけの語（P の領域）。 -/
def NoC (W : List Ab) : Prop := ∀ a ∈ W, a ≠ xc
/-- x1 と xc だけの語（S の領域）。 -/
def NoB (W : List Ab) : Prop := ∀ a ∈ W, a ≠ xb

theorem NoC_append {X Y : List Ab} : NoC (X ++ Y) ↔ NoC X ∧ NoC Y := List.forall_mem_append
theorem NoB_append {X Y : List Ab} : NoB (X ++ Y) ↔ NoB X ∧ NoB Y := List.forall_mem_append

abbrev ones (n : Nat) : List Ab := List.replicate n Ab.x1
abbrev s1 (n : Nat) : List Sy := List.replicate n Sy.one
abbrev sL1 (n : Nat) : List Sy := List.replicate n L1

theorem NoC_ones (n : Nat) : NoC (ones n) := by simp [NoC, List.mem_replicate]
theorem NoB_ones (n : Nat) : NoB (ones n) := by simp [NoB, List.mem_replicate]

theorem map_pA_ones (n : Nat) : (ones n).map pA = s1 n := by simp [List.map_replicate, pA]

/-- S の領域では A と A' は同じ。 -/
theorem map_pA_eq_pA' {W : List Ab} (h : NoB W) : W.map pA = W.map pA' := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.map_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have := h a (List.mem_cons_self ..)
    cases a <;> simp_all [pA, pA']

/-! ## 3. 第 1 段（索引） -/

/-- 塊（chunk）: b 1^t。P の領域はこの塊の並び。 -/
def chk (t : Nat) : List Ab := xb :: ones t

/-- 塊の並びを平らにしたもの。 -/
def flat (ts : List Nat) : List Ab := (ts.map chk).flatten

theorem flat_append (ts us : List Nat) : flat (ts ++ us) = flat ts ++ flat us := by simp [flat]
theorem flat_singleton (t : Nat) : flat [t] = chk t := by simp [flat]
theorem flat_cons (t : Nat) (ts : List Nat) : flat (t :: ts) = chk t ++ flat ts := by simp [flat]

theorem NoC_chk (t : Nat) : NoC (chk t) := by
  intro a ha; simp [chk, List.mem_replicate] at ha; rcases ha with rfl | ⟨_, rfl⟩ <;> decide
theorem NoC_flat (ts : List Nat) : NoC (flat ts) := by
  induction ts with
  | nil => intro a ha; simp [flat] at ha
  | cons t ts ih => rw [flat_cons, NoC_append]; exact ⟨NoC_chk t, ih⟩

/-- q1 の左向きの往路は B の P の領域を E に、E を右向きの復路が B に戻す。 -/
theorem f1R_f1L_pB {W : List Ab} (h : NoC W) : ((W.map pB).map f1L).map f1R = W.map pB := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    simp only [List.map_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have := h a (List.mem_cons_self ..)
    cases a <;> simp_all [pB, f1L, f1R]

/-- 空白か 1 だけの列（第 1 段の R の領域）。 -/
def OL (Y : List Sy) : Prop := ∀ y ∈ Y, y = Sy.one ∨ y = L1

theorem f1R_f1L_OL {Y : List Sy} (h : OL Y) : (Y.map f1L).map f1R = sL1 Y.length := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

/-- 第 1 段の 1 往復: A_r の 1 を 1 個消し、左の P の領域の塊 b 1^t に印をつける。 -/
theorem zig1 (L0 : List Sy) (t : Nat) {V : List Ab} (hV : NoC V) {Y : List Sy} (hY : OL Y)
    (Rt : List Sy) :
    Reach1 (K q1 (L0 ++ [b] ++ s1 t ++ V.map pB ++ Y) (Sy.one :: Rt))
      (K q1 (L0 ++ (chk t ++ V).map pB ++ sL1 (Y.length + 1)) Rt) := by
  have h1 := sLn (p := q1) (q := q1) (x := Sy.one) (y := Rc) (by decide)
    (L := L0 ++ [b] ++ s1 t ++ V.map pB ++ Y) (by simp) Rt
  have h2 := swL (q := q1) f1L (X := s1 t ++ V.map pB ++ Y)
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_map] at hx
      rcases hx with (⟨_, rfl⟩ | ⟨a, ha, rfl⟩) | hy
      · decide
      · have := hV a ha; cases a <;> simp_all <;> decide
      · rcases hY x hy with rfl | rfl <;> decide)
    (L := L0 ++ [b]) (by simp) (Rc :: Rt)
  rw [K'_snoc] at h2
  have h3 := sR (p := q1) (q := q1) (x := b) (y := Lb) (by decide) L0
    ((s1 t ++ V.map pB ++ Y).map f1L ++ Rc :: Rt)
  have h4 := swR (q := q1) f1R (X := (s1 t ++ V.map pB ++ Y).map f1L ++ [Rc])
    (fun x hx => by
      simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨y, ((⟨_, rfl⟩ | ⟨a, ha, rfl⟩) | hy), rfl⟩ | rfl
      · decide
      · have := hV a ha; cases a <;> simp_all <;> decide
      · rcases hY y hy with rfl | rfl <;> decide
      · decide)
    (L0 ++ [Lb]) Rt
  refine Reach1.of_step h1 ((Reach.of_eq ?_).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp
  · simp
  · simp only [List.map_append, List.map_map]
    have e1 : (s1 t).map (f1R ∘ f1L) = sL1 t := by simp [List.map_replicate, f1L, f1R]
    have e2 : V.map (f1R ∘ f1L ∘ pB) = V.map pB := by
      have := f1R_f1L_pB hV; simpa [List.map_map] using this
    have e3 : Y.map (f1R ∘ f1L) = sL1 Y.length := by rw [← List.map_map, f1R_f1L_OL hY]
    rw [e1, e2, e3]
    simp [chk, pB, f1R, List.replicate_succ']

theorem OL_sL1 (n : Nat) : OL (sL1 n) := by
  intro y hy; simp [List.mem_replicate] at hy; exact .inr hy.2

/-- 第 1 段の残りの往復（塊の並びを右から、1 往復に 1 塊）。ts は右から並べたもの（テープ上は ts.reverse）。 -/
theorem stage1 (L0 : List Sy) (Rt : List Sy) : ∀ (ts : List Nat) (V : List Ab) (m : Nat), NoC V →
    Reach (K q1 (L0 ++ (flat ts.reverse).map pA ++ V.map pB ++ sL1 m) (s1 ts.length ++ Rt))
      (K q1 (L0 ++ (flat ts.reverse ++ V).map pB ++ sL1 (m + ts.length)) Rt) := by
  intro ts
  induction ts with
  | nil => intro V m _; simpa [flat] using Reach.refl _
  | cons t ts ih =>
    intro V m hV
    have h1 := zig1 (L0 ++ (flat ts.reverse).map pA) t hV (OL_sL1 m) (s1 ts.length ++ Rt)
    have h2 := ih (chk t ++ V) (m + 1) (NoC_append.mpr ⟨NoC_chk t, hV⟩)
    refine (Reach.of_eq ?_).trans (h1.reach.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
    · simp [flat_append, flat_singleton, chk, pA, List.replicate_succ]
    · simp
    · simp [flat_append, flat_singleton, Nat.add_assoc, Nat.add_comm 1]

/-- 第 1 段の全体: q3 が S の最初の c を 1 にして始め、A_r の 1 の個数（= 塊の個数）だけ往復して
    P の領域の右端の塊 ts に印をつけ、A_s の c を →1 にして q2 に入る。
    ts は右から並べた塊（テープ上は ts.reverse）。 -/
theorem st1 (L0 : List Sy) (t : Nat) (ts : List Nat) (k : Nat) (Rest : List Sy) :
    Reach1 (K q3 (L0 ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        (c :: s1 (t :: ts).length ++ c :: Rest))
      (K' q2 (L0 ++ (flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length)).map pB)
        (R1 :: Rest)) := by
  have h0 := sR (p := q3) (q := q1) (x := c) (y := Sy.one) (by decide)
    (L0 ++ (flat (t :: ts).reverse).map pA ++ s1 k) (s1 (t :: ts).length ++ c :: Rest)
  have hY : OL (s1 k ++ [Sy.one]) := by
    intro y hy; simp [List.mem_replicate] at hy; rcases hy with ⟨_, rfl⟩ | rfl <;> exact .inl rfl
  have h1 := zig1 (L0 ++ (flat ts.reverse).map pA) t (V := []) (by intro a ha; simp at ha) hY
    (s1 ts.length ++ c :: Rest)
  have h2 := stage1 L0 (c :: Rest) ts (chk t) (k + 1 + 1) (NoC_chk t)
  have h3 := sLn (p := q1) (q := q2) (x := c) (y := R1) (by decide)
    (L := L0 ++ (flat ts.reverse ++ chk t).map pB ++ sL1 (k + 1 + 1 + ts.length)) (by simp [chk])
    Rest
  refine Reach1.of_step h0 ((Reach.of_eq ?_).trans (h1.reach.trans ((Reach.of_eq ?_).trans
    (h2.trans ((Reach.step h3).trans (Reach.of_eq ?_))))))
  · simp only [flat_append, flat_singleton, List.reverse_cons, chk, List.map_append, List.map_cons,
      pA, map_pA_ones, List.append_assoc, List.cons_append, List.length_cons, List.map_nil,
      List.nil_append, s1, List.replicate_succ]
  · simp [List.replicate_succ']
  · rw [show k + 1 + (t :: ts).length = k + 1 + 1 + ts.length by simp; omega]
    simp [flat_append, flat_singleton, pB]

/-! ## 4. 第 2 段（印字） -/

/-- q2 の右向きの掃引で B に写る列（各セルは A' か C の相）。 -/
def ok2 (x : Sy) (a : Ab) : Prop := x = pA' a ∨ x = pC a

inductive Rep2 : List Sy → List Ab → Prop
  | nil : Rep2 [] []
  | cons {x : Sy} {a : Ab} {X : List Sy} {α : List Ab} : ok2 x a → Rep2 X α → Rep2 (x :: X) (a :: α)

theorem Rep2.rules {X : List Sy} {α : List Ab} (h : Rep2 X α) :
    (∀ x ∈ X, R q2 x (f2R x) .R q2 ∈ U39) ∧ X.map f2R = α.map pB := by
  induction h with
  | nil => exact ⟨by simp, rfl⟩
  | @cons x a X α hxa _ ih =>
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases hxa with rfl | rfl <;> cases a <;> decide
      · exact ih.1 y hy
    · simp only [List.map_cons, ih.2]
      rcases hxa with rfl | rfl <;> cases a <;> rfl

theorem Rep2_append {X Y : List Sy} {α β : List Ab} (h1 : Rep2 X α) (h2 : Rep2 Y β) :
    Rep2 (X ++ Y) (α ++ β) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact .cons h ih

theorem Rep2_pC (α : List Ab) : Rep2 (α.map pC) α := by
  induction α with
  | nil => exact .nil
  | cons a α ih => exact .cons (.inr rfl) ih

theorem Rep2_pA' (α : List Ab) : Rep2 (α.map pA') α := by
  induction α with
  | nil => exact .nil
  | cons a α ih => exact .cons (.inl rfl) ih

theorem Rep2_pA {α : List Ab} (h : NoB α) : Rep2 (α.map pA) α := by
  rw [map_pA_eq_pA' h]; exact Rep2_pA' α

/-- 第 2 段の 1 往復: 群の 1 を 1 個消して右端に →1 を 1 個書く。 -/
theorem zig2 (L' : List Sy) (hL : L' ≠ []) {X : List Sy} {α : List Ab} (hX : Rep2 X α) :
    Reach (K' q2 (L' ++ [Sy.one]) X) (K' q2 L' ((x1 :: α ++ [x1]).map pC)) := by
  obtain ⟨hr, hm⟩ := hX.rules
  rw [K'_snoc]
  have h1 := sR (p := q2) (q := q2) (x := Sy.one) (y := L1) (by decide) L' X
  have h2 := swR (q := q2) f2R hr (L' ++ [L1]) []
  have h3 := sL0n (p := q2) (q := q2) (y := R1) (by decide) (L := L' ++ [L1] ++ X.map f2R) (by simp)
  have h4 := swLab (q := q2) pB pC (W := x1 :: α) (fun a _ => by cases a <;> decide) hL [R1]
  refine (Reach.step h1).trans ((Reach.of_eq ?_).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp
  · rw [hm]; simp [pB]
  · simp [pC]

theorem sandwich (n : Nat) (α : List Ab) :
    ones n ++ (x1 :: α ++ [x1]) ++ ones n = ones (n + 1) ++ α ++ ones (n + 1) := by
  have h : ones (n + 1) = ones n ++ [x1] := List.replicate_succ'
  calc ones n ++ (x1 :: α ++ [x1]) ++ ones n = (ones n ++ [x1]) ++ α ++ (x1 :: ones n) := by simp
    _ = ones (n + 1) ++ α ++ ones (n + 1) := by rw [← h]; rfl

/-- 1 群ぶんの往復（群の 1 を j + 1 個）。 -/
theorem zigs (L' : List Sy) (hL : L' ≠ []) : ∀ (j : Nat) (X : List Sy) (α : List Ab), Rep2 X α →
    Reach (K' q2 (L' ++ s1 (j + 1)) X) (K' q2 L' ((ones (j + 1) ++ α ++ ones (j + 1)).map pC)) := by
  intro j
  induction j with
  | zero =>
    intro X α hX
    simpa using zig2 L' hL hX
  | succ j ih =>
    intro X α hX
    have h1 := zig2 (L' ++ s1 (j + 1)) (by simp [hL]) hX
    have h2 := ih _ (x1 :: α ++ [x1]) (Rep2_pC _)
    refine (Reach.of_eq ?_).trans (h1.trans (h2.trans (Reach.of_eq ?_)))
    · simp [List.replicate_succ']
    · rw [sandwich]

/-- 群の終わり: 群の b b に達し、右端に印 →c を書き、q3 で右の領域を A' に戻す。 -/
theorem grpEnd (L'' : List Sy) (hL : L'' ≠ []) (β : List Ab) :
    Reach (K' q2 (L'' ++ [b, b]) ((β ++ [x1]).map pC))
      (K' q2 L'' ((xb :: xb :: β ++ [x1]).map pA' ++ [Rc])) := by
  rw [show L'' ++ [b, b] = (L'' ++ [b]) ++ [b] by simp, K'_snoc]
  have h1 := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := L'' ++ [b]) (by simp)
    ((β ++ [x1]).map pC)
  rw [K'_snoc] at h1
  have h2 := sR (p := q3) (q := q1) (x := b) (y := Rc) (by decide) L''
    (Rb :: (β ++ [x1]).map pC)
  have h3 := swRab (q := q1) pC pD (W := xb :: β ++ [x1]) (fun a _ => by cases a <;> decide)
    (L'' ++ [Rc]) []
  have h4 := sL0n (p := q1) (q := q1) (y := Rc) (by decide)
    (L := L'' ++ [Rc] ++ (xb :: β ++ [x1]).map pD) (by simp)
  have h5 := sLn (p := q1) (q := q3) (x := Lc) (y := Sy.one) (by decide)
    (L := L'' ++ [Rc] ++ (xb :: β).map pD) (by simp) [Rc]
  have h6 := swLab (q := q3) pD pA' (W := xb :: β) (fun a _ => by cases a <;> decide)
    (L := L'' ++ [Rc]) (by simp) (Sy.one :: [Rc])
  rw [K'_snoc] at h6
  have h7 := sLn (p := q3) (q := q2) (x := Rc) (y := Rb) (by decide) hL
    ((xb :: β).map pA' ++ Sy.one :: [Rc])
  refine (Reach.step h1).trans ((Reach.step h2).trans ((Reach.of_eq ?_).trans (h3.trans
    ((Reach.step h4).trans ((Reach.of_eq ?_).trans ((Reach.step h5).trans (h6.trans
    ((Reach.step h7).trans (Reach.of_eq ?_)))))))))
  · simp [pC]
  · rw [show L'' ++ [Rc] ++ (xb :: β ++ [x1]).map pD =
      (L'' ++ [Rc] ++ (xb :: β).map pD) ++ [Lc] by simp [pD], K'_snoc]
  · simp [pA']

/-- 群（N 値 n）: b b 1^n。 -/
def G (n : Nat) : List Ab := xb :: xb :: ones n

/-- 群の並びを平らにしたもの（テープの順）。 -/
def flat2 (ns : List Nat) : List Ab := (ns.map G).flatten

/-- 語の符号 c 1^{N} c 1^{N} …（N 値の列）。 -/
def SwN (ns : List Nat) : List Ab := (ns.map (fun n => xc :: ones n)).flatten

theorem SwN_append (a b : List Nat) : SwN (a ++ b) = SwN a ++ SwN b := by simp [SwN]
theorem SwN_cons (n : Nat) (a : List Nat) : SwN (n :: a) = xc :: ones n ++ SwN a := by simp [SwN]

theorem NoC_G (n : Nat) : NoC (G n) := by
  intro a ha; simp [G, List.mem_replicate] at ha; rcases ha with rfl | ⟨_, rfl⟩ <;> decide
theorem NoC_flat2 (ns : List Nat) : NoC (flat2 ns) := by
  induction ns with
  | nil => intro a ha; simp [flat2] at ha
  | cons n ns ih =>
    rw [show flat2 (n :: ns) = G n ++ flat2 ns by simp [flat2], NoC_append]; exact ⟨NoC_G n, ih⟩
theorem NoB_SwN (ns : List Nat) : NoB (SwN ns) := by
  induction ns with
  | nil => intro a ha; simp [SwN] at ha
  | cons n ns ih =>
    rw [SwN_cons, show xc :: ones n ++ SwN ns = [xc] ++ ones n ++ SwN ns by simp]
    simp only [NoB_append]
    exact ⟨⟨by intro a ha; simp at ha; subst ha; decide, NoB_ones n⟩, ih⟩

/-- 1 群ぶん（群の 1 を n ≥ 1 個読み、右端に 1^n と印 →c）。 -/
theorem grp1 (L'' : List Sy) (hL : L'' ≠ []) (n : Nat) (hn : 1 ≤ n) {X : List Sy} {α₀ : List Ab}
    (hX : Rep2 X (α₀ ++ [xc])) :
    Reach (K' q2 (L'' ++ (G n).map pA) X)
      (K' q2 L'' ((G n ++ α₀ ++ [xc] ++ ones n).map pA' ++ [Rc])) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 := zigs (L'' ++ [b, b]) (by simp) j X _ hX
  have h2 := grpEnd L'' hL (ones (j + 1) ++ (α₀ ++ [xc]) ++ ones j)
  refine (Reach.of_eq ?_).trans (h1.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
  · simp [G, pA]
  · congr 2; simp [List.replicate_succ']
  · congr 1; simp [G, List.replicate_succ']

/-- 1 つの規則の全体（群の N 値を印字の順 n :: ns に。テープ上は逆順）。 -/
theorem prodLoop (Lp : List Sy) (hL : Lp ≠ []) : ∀ (ns : List Nat) (n : Nat) (α₀ : List Ab)
    (X : List Sy), (∀ m ∈ n :: ns, 1 ≤ m) → Rep2 X (α₀ ++ [xc]) →
    Reach (K' q2 (Lp ++ (flat2 (n :: ns).reverse).map pA) X)
      (K' q2 Lp ((flat2 (n :: ns).reverse ++ α₀ ++ SwN (n :: ns)).map pA' ++ [Rc])) := by
  intro ns
  induction ns with
  | nil =>
    intro n α₀ X hm hX
    have := grp1 Lp hL n (hm n (by simp)) hX
    refine (Reach.of_eq ?_).trans (this.trans (Reach.of_eq ?_))
    · simp [flat2]
    · simp [flat2, SwN]
  | cons n' ns ih =>
    intro n α₀ X hm hX
    have h1 := grp1 (Lp ++ (flat2 (n' :: ns).reverse).map pA) (by simp [hL]) n (hm n (by simp)) hX
    have h2 := ih n' (G n ++ α₀ ++ xc :: ones n) _ (fun m hm' => hm m (by simp_all))
      (by
        have := Rep2_pA' (G n ++ α₀ ++ [xc] ++ ones n)
        have h := Rep2_append this (show Rep2 [Rc] [xc] from .cons (.inr rfl) .nil)
        simpa using h)
    refine (Reach.of_eq ?_).trans (h1.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
    · simp [flat2]
    · simp
    · simp [flat2, SwN_cons]

/-! ## 5. 第 3 段（復元）とサイクルの全体 -/

/-- 規則の終わり（P_r の先頭 b 1 b に達する）: q3 が右へ P の領域を A に戻し、S の最初の c で止まる。 -/
theorem st3 (Q : List Sy) {δ₁ : List Ab} (h₁ : NoC δ₁) (δ₂ : List Ab) (hδ : NoB δ₂) :
    Reach (K' q2 (Q ++ [b, Sy.one, b]) ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc]))
      (K q3 (Q ++ [b, Sy.one, b] ++ δ₁.map pA) (c :: δ₂.map pA ++ [Rc])) := by
  have e0 : K' q2 (Q ++ [b, Sy.one, b]) ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc]) =
      K q2 (Q ++ [b, Sy.one]) (b :: ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc])) := by
    rw [show Q ++ [b, Sy.one, b] = (Q ++ [b, Sy.one]) ++ [b] by simp, K'_snoc]
  have h1 := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := Q ++ [b, Sy.one])
    (by simp) ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc])
  have e1 : K' q3 (Q ++ [b, Sy.one]) (Rb :: ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc])) =
      K q3 (Q ++ [b]) (Sy.one :: Rb :: ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc])) := by
    rw [show Q ++ [b, Sy.one] = (Q ++ [b]) ++ [Sy.one] by simp, K'_snoc]
  have h2 := sR (p := q3) (q := q3) (x := Sy.one) (y := Sy.one) (by decide) (Q ++ [b])
    (Rb :: ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc]))
  have h3 := sR (p := q3) (q := q3) (x := Rb) (y := b) (by decide) (Q ++ [b] ++ [Sy.one])
    ((δ₁ ++ xc :: δ₂).map pA' ++ [Rc])
  have h4 := swRab (q := q3) pA' pA (W := δ₁)
    (fun a ha => by have := h₁ a ha; cases a <;> simp_all <;> decide)
    (Q ++ [b] ++ [Sy.one] ++ [b]) ((xc :: δ₂).map pA' ++ [Rc])
  refine (Reach.of_eq e0).trans ((Reach.step h1).trans ((Reach.of_eq e1).trans ((Reach.step h2).trans
    ((Reach.step h3).trans ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_)))))))
  · simp
  · simp [pA', map_pA_eq_pA' hδ]

theorem ones_mid (a b : Nat) (R : List Ab) : ones a ++ x1 :: (ones b ++ R) = ones (a + 1 + b) ++ R := by
  induction a with
  | zero => simp [Nat.add_comm, List.replicate_succ]
  | succ a ih =>
    rw [show a + 1 + 1 + b = (a + 1 + b) + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, ih]

theorem SwN_head {l : List Nat} (h : l ≠ []) : SwN l = xc :: (SwN l).tail := by
  cases l with
  | nil => exact absurd rfl h
  | cons m l => simp [SwN_cons]

theorem NoB_tail {l : List Ab} (h : NoB l) : NoB l.tail := by
  cases l with
  | nil => exact h
  | cons a l => exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem SwN_map_cons (m m' : Nat) (l : List Nat) :
    (SwN (m :: m' :: l)).map pA = c :: s1 m ++ c :: s1 m' ++ (SwN l).map pA := by
  simp [SwN_cons, pA]

/-- 1 サイクル（停止しない場合）。テープの左は P_{n+1} … P_{r+1}（Q）、P_r = b 1 b ⟨群の並び⟩、
    P_{r−1} … P_0（塊の並び）、R の領域 1^k。右は符号 c 1^{N_r} c 1^{N_s} …、終端の印 E（c か →c）。
    1 サイクル後、R の領域は 1^{k + N_r + N_s + 2} に伸び、右は A_r A_s を除いて規則の右辺を足した語の符号、
    終端の印は →c。 -/
theorem cycle (Q : List Sy) (n : Nat) (ns : List Nat) (hns : ∀ m ∈ n :: ns, 1 ≤ m)
    (t : Nat) (ts : List Nat) (k Ns : Nat) (ms : List Nat) (E : Sy) (hE : E = c ∨ E = Rc) :
    Reach1 (K q3 (Q ++ [b, Sy.one, b] ++ (flat2 (n :: ns).reverse).map pA ++
          (flat (t :: ts).reverse).map pA ++ s1 k)
        ((SwN ((t :: ts).length :: Ns :: ms)).map pA ++ [E]))
      (K q3 (Q ++ [b, Sy.one, b] ++ (flat2 (n :: ns).reverse).map pA ++
          (flat (t :: ts).reverse).map pA ++ s1 (k + (t :: ts).length + Ns + 2))
        ((SwN (ms ++ n :: ns)).map pA ++ [Rc])) := by
  have hZc : NoC (flat (t :: ts).reverse) := NoC_flat _
  rw [SwN_map_cons]
  have h1 := st1 (Q ++ [b, Sy.one, b] ++ (flat2 (n :: ns).reverse).map pA) t ts k
    (s1 Ns ++ (SwN ms).map pA ++ [E])
  have h2 := swLab (q := q2) pB pC
    (W := flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length))
    (fun a _ => by cases a <;> decide)
    (L := Q ++ [b, Sy.one, b] ++ (flat2 (n :: ns).reverse).map pA) (by simp)
    (R1 :: (s1 Ns ++ (SwN ms).map pA ++ [E]))
  have hX : Rep2 ((flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length)).map pC ++
        R1 :: (s1 Ns ++ (SwN ms).map pA ++ [E]))
      ((flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length) ++ [x1] ++ ones Ns ++ SwN ms) ++
        [xc]) := by
    have a1 := Rep2_pC (flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length))
    have a2 : Rep2 [R1] [x1] := .cons (.inr rfl) .nil
    have a3 := Rep2_pA (NoB_append.mpr ⟨NoB_ones Ns, NoB_SwN ms⟩)
    have a4 : Rep2 [E] [xc] := .cons (by rcases hE with rfl | rfl; exact .inl rfl; exact .inr rfl) .nil
    have := Rep2_append (Rep2_append (Rep2_append a1 a2) a3) a4
    simpa [map_pA_ones, pA] using this
  have h3 := prodLoop (Q ++ [b, Sy.one, b]) (by simp) ns n
    (flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length) ++ [x1] ++ ones Ns ++ SwN ms) _ hns hX
  have hne : ms ++ n :: ns ≠ [] := by simp
  have h4 := st3 Q (δ₁ := flat2 (n :: ns).reverse ++ flat (t :: ts).reverse ++
      ones (k + 1 + (t :: ts).length + 1 + Ns))
    (NoC_append.mpr ⟨NoC_append.mpr ⟨NoC_flat2 _, hZc⟩, NoC_ones _⟩)
    (SwN (ms ++ n :: ns)).tail (NoB_tail (NoB_SwN _))
  refine rtrans1 (Reach.of_eq ?_) (h1.trans ((Reach.of_eq ?_).trans (h2.trans (h3.trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_)))))))
  · simp
  · simp
  · rw [show flat2 (n :: ns).reverse ++ (flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length) ++
          [x1] ++ ones Ns ++ SwN ms) ++ SwN (n :: ns) =
        flat2 (n :: ns).reverse ++ flat (t :: ts).reverse ++
          ones (k + 1 + (t :: ts).length + 1 + Ns) ++ SwN (ms ++ n :: ns) by
        simp [SwN_append, ones_mid]]
    rw [SwN_head hne]; simp
  · rw [SwN_head hne, show k + (t :: ts).length + Ns + 2 = k + 1 + (t :: ts).length + 1 + Ns by omega]
    simp [pA]

/-- 停止配置: q3 が →1 を読む（規則が無い）。 -/
theorem halted_q3 (X : List Sy) : Halted U39 (K q3 [] (R1 :: X)) := Tape.halted_of (by decide) [] X

/-- 停止記号 a_{n+1} のサイクル: P_n … P_0 のすべてに印をつけ、第 2 段の最初の左向きの掃引で
    P_{n+1} = →1 b の b に達し、q3 が →1 を読んで停止する。 -/
theorem haltcyc (t : Nat) (ts : List Nat) (k Ns : Nat) (ms : List Nat) (E : Sy) :
    Reach1 (K q3 ([R1, b] ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        ((SwN ((t :: ts).length :: Ns :: ms)).map pA ++ [E]))
      (K q3 [] (R1 :: Rb :: ((flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length)).map pC ++
        R1 :: (s1 Ns ++ (SwN ms).map pA ++ [E])))) := by
  rw [SwN_map_cons]
  have h1 := st1 [R1, b] t ts k (s1 Ns ++ (SwN ms).map pA ++ [E])
  have h2 := swLab (q := q2) pB pC (W := flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length))
    (fun a _ => by cases a <;> decide) (L := [R1, b]) (by simp)
    (R1 :: (s1 Ns ++ (SwN ms).map pA ++ [E]))
  have h3 := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := [R1]) (by simp)
    ((flat (t :: ts).reverse ++ ones (k + 1 + (t :: ts).length)).map pC ++
      R1 :: (s1 Ns ++ (SwN ms).map pA ++ [E]))
  refine rtrans1 (Reach.of_eq ?_) (h1.trans (h2.trans ((Reach.of_eq ?_).trans ((Reach.step h3).trans
    (Reach.of_eq ?_)))))
  · simp
  · rw [show ([R1, b] : List Sy) = [R1] ++ [b] from rfl, K'_snoc]
  · rw [show ([R1] : List Sy) = [] ++ [R1] from rfl, K'_snoc]

end UTM.KR39
