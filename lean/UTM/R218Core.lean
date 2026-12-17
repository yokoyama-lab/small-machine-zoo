/-
  Rogozhin の小型万能チューリング機械 UTM(2,18) の機械語レベルの補題。

  出典: Yu. Rogozhin, "Small universal Turing machines", Theoretical Computer Science 168 (1996) 215–240。
  §10（pp. 236–239）。表は p. 237（`R218Table.lean`、書き写した TSV からの生成物）。

  記号は ←1（空白、`L1`）, 1, →1, ←1₁, →1₁, b, ←b, →b, ←b₁, →b₁, b₂, b₃, c, ←c, →c, ←c₁, →c₁, c₂。
  状態 q1, q2。規則の無い組 (q1, ←c₁) で停止する（35 規則）。

  テープの見方（この形式化の要点）:
  * 第 1 段（q1）: A_r の 1 を 1 個読むたびに、左の符号の領域の印 b を右から 1 個ずつ ←b に替える
    （塊 b 1^t を相 M: b ↦ ←b, 1 ↦ ←1 に写す）。P_0 の 2 つ目の b には読む前に印がつく（原典 p. 221）。
  * 第 2 段・第 3 段: P_r より右のセルは 3 種の字句（単位 U、印 M、区切り S）で、どれも 1 セル。
    相は A（1, b, c）、A'（1, →b, c）、X（→1, →b, →c）、Y（←1, ←b, ←c）、Z（←1₁, ←b₁, ←c）、
    W（→1₁, →b₁, →c₁）、V（←1₁, ←b₁, c₂）。
    q2 右: X・A' → Y、q2 左: Y → X、q1 右: X → Z、q1 左: Z → W、q2 右: W → V、q2 左: V → A'、
    第 3 段の q1 右: W → A。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R218Table
import UTM.Tape

namespace UTM.R218

open URTM URTM.KState URTM.CTSH.Sim
open UTM.Tape (rep_snoc rep_cons rep_add_app)

open Sy St

/-! ## 1. 配置 `K q L R` と 1 ステップ（`Tape.lean` の補題を UTM(2,18)・空白 ←1 に特化） -/

/-- 配置: 状態 q、ヘッドより左（左から並べる）L、ヘッド位置から右 R（R が空ならヘッドは空白 ←1）。 -/
abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.L1 q L R

/-- ヘッドが L の最後の記号にある配置。 -/
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.L1 q L R

abbrev Reach := URTM.CTSH.Sim.Reach U
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U

theorem K'_snoc (q : St) (L R : List Sy) (x : Sy) : K' q (L ++ [x]) R = K q L (x :: R) :=
  Tape.K'_snoc q L R x
theorem rtrans1 {a b e : Cfg St Empty Sy} (h₁ : Reach a b) (h₂ : Reach1 b e) : Reach1 a e :=
  Tape.rtrans1 h₁ h₂
theorem sR {p q : St} {x y : Sy} (hr : R p x y .R q ∈ U) (L Rt : List Sy) :
    Step U (K p L (x :: Rt)) (K q (L ++ [y]) Rt) := Tape.sR hr L Rt
theorem sLn {p q : St} {x y : Sy} (hr : R p x y .L q ∈ U) {L : List Sy} (hL : L ≠ [])
    (Rt : List Sy) : Step U (K p L (x :: Rt)) (K' q L (y :: Rt)) := Tape.sLn hr hL Rt
theorem sL0n {p q : St} {y : Sy} (hr : R p L1 y .L q ∈ U) {L : List Sy} (hL : L ≠ []) :
    Step U (K p L []) (K' q L [y]) := Tape.sL0n hr hL
theorem swR {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .R q ∈ U)
    (L Rt : List Sy) : Reach (K q L (X ++ Rt)) (K q (L ++ X.map f) Rt) := Tape.swR f hX L Rt
theorem swL {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .L q ∈ U)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ X) Rt) (K' q L (X.map f ++ Rt)) := Tape.swL f hX hL Rt

abbrev s1 (n : Nat) : List Sy := List.replicate n Sy.one
abbrev sL1 (n : Nat) : List Sy := List.replicate n Sy.L1

/-! ## 2. 第 1 段（索引） -/

inductive Pa where
  | xb | x1
  deriving DecidableEq, Repr

open Pa

/-- 相 A: 原典の表記どおり。 -/
def pA : Pa → Sy | .xb => b | .x1 => Sy.one
/-- 相 M: 第 1 段で印をつけた後（b ↦ ←b, 1 ↦ ←1）。 -/
def pM : Pa → Sy | .xb => Lb | .x1 => L1

def chk (t : Nat) : List Pa := xb :: List.replicate t x1

def flat (ts : List Nat) : List Pa := (ts.map chk).flatten

theorem flat_append (ts us' : List Nat) : flat (ts ++ us') = flat ts ++ flat us' := by simp [flat]
theorem flat_singleton (t : Nat) : flat [t] = chk t := by simp [flat]

def f1L : Sy → Sy | Sy.one => c2 | L1 => c2 | Lb => b | x => x
def f1R : Sy → Sy | c2 => L1 | b => Lb | x => x

def OZ (Y : List Sy) : Prop := ∀ y ∈ Y, y = Sy.one ∨ y = L1

theorem f1R_f1L_pM (V : List Pa) : ((V.map pM).map f1L).map f1R = V.map pM := by
  induction V with
  | nil => rfl
  | cons a V ih => simp only [List.map_cons, ih]; cases a <;> rfl

theorem f1R_f1L_OZ {Y : List Sy} (h : OZ Y) : (Y.map f1L).map f1R = sL1 Y.length := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem OZ_sL1 (n : Nat) : OZ (sL1 n) := by
  intro y hy; simp [List.mem_replicate] at hy; exact .inr hy.2

/-- 第 1 段の 1 往復: A_r の 1 を 1 個読み（←1 にし）、左の塊 b 1^t に印をつける。 -/
theorem zig1 (L0 : List Sy) (t : Nat) (V : List Pa) {Y : List Sy} (hY : OZ Y) (Rt : List Sy) :
    Reach1 (K q1 (L0 ++ [b] ++ s1 t ++ V.map pM ++ Y) (Sy.one :: Rt))
      (K q1 (L0 ++ (chk t ++ V).map pM ++ sL1 (Y.length + 1)) Rt) := by
  have h1 := sLn (p := q1) (q := q1) (x := Sy.one) (y := c2) (by decide)
    (L := L0 ++ [b] ++ s1 t ++ V.map pM ++ Y) (by simp) Rt
  have h2 := swL (q := q1) f1L (X := s1 t ++ V.map pM ++ Y)
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_map] at hx
      rcases hx with (⟨_, rfl⟩ | ⟨a, _, rfl⟩) | hy
      · decide
      · cases a <;> decide
      · rcases hY x hy with rfl | rfl <;> decide)
    (L := L0 ++ [b]) (by simp) (c2 :: Rt)
  rw [K'_snoc] at h2
  have h3 := sR (p := q1) (q := q1) (x := b) (y := Lb) (by decide) L0
    ((s1 t ++ V.map pM ++ Y).map f1L ++ c2 :: Rt)
  have h4 := swR (q := q1) f1R (X := (s1 t ++ V.map pM ++ Y).map f1L ++ [c2])
    (fun x hx => by
      simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨y, ((⟨_, rfl⟩ | ⟨a, _, rfl⟩) | hy), rfl⟩ | rfl
      · decide
      · cases a <;> decide
      · rcases hY y hy with rfl | rfl <;> decide
      · decide)
    (L0 ++ [Lb]) Rt
  refine Reach1.of_step h1 ((Reach.of_eq ?_).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp
  · simp
  · simp only [List.map_append, List.map_map]
    have e1 : (s1 t).map (f1R ∘ f1L) = sL1 t := by simp [List.map_replicate, f1L, f1R]
    have e2 : V.map (f1R ∘ f1L ∘ pM) = V.map pM := by
      have := f1R_f1L_pM V; simpa [List.map_map] using this
    have e3 : Y.map (f1R ∘ f1L) = sL1 Y.length := by rw [← List.map_map, f1R_f1L_OZ hY]
    rw [e1, e2, e3]
    simp [chk, pM, f1R, List.replicate_succ', List.map_replicate]

/-- 第 1 段の往復の繰り返し（塊の並びを右から、1 往復に 1 塊）。ts は右から並べたもの。 -/
theorem stage1 (L0 : List Sy) (Rt : List Sy) : ∀ (ts : List Nat) (V : List Pa) (m : Nat),
    Reach (K q1 (L0 ++ (flat ts.reverse).map pA ++ V.map pM ++ sL1 m) (s1 ts.length ++ Rt))
      (K q1 (L0 ++ (flat ts.reverse ++ V).map pM ++ sL1 (m + ts.length)) Rt) := by
  intro ts
  induction ts with
  | nil => intro V m; simpa [flat] using Reach.refl _
  | cons t ts ih =>
    intro V m
    have h1 := zig1 (L0 ++ (flat ts.reverse).map pA) t V (OZ_sL1 m) (s1 ts.length ++ Rt)
    have h2 := ih (chk t ++ V) (m + 1)
    refine (Reach.of_eq ?_).trans (h1.reach.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
    · simp [flat_append, flat_singleton, chk, pA, List.map_replicate, List.replicate_succ]
    · simp
    · simp [flat_append, flat_singleton, Nat.add_assoc, Nat.add_comm 1]

/-- 第 1 段の全体: P_0 の 2 つ目の b（印つき ←b）の右の跡 ←1^m から始め、A_r の 1 を読み尽くし、
    A_r の後の c を →1 にして q2 で左へ。 -/
theorem st1 (L0 : List Sy) (ts : List Nat) (m : Nat) (Rest : List Sy) :
    Reach1 (K q1 (L0 ++ (flat ts.reverse).map pA ++ [Lb] ++ sL1 m) (s1 ts.length ++ c :: Rest))
      (K' q2 (L0 ++ (flat ts.reverse ++ [xb]).map pM ++ sL1 (m + ts.length)) (R1 :: Rest)) := by
  have h1 := stage1 L0 (c :: Rest) ts [xb] m
  have h2 := sLn (p := q1) (q := q2) (x := c) (y := R1) (by decide)
    (L := L0 ++ (flat ts.reverse ++ [xb]).map pM ++ sL1 (m + ts.length)) (by simp [pM]) Rest
  exact rtrans1 ((Reach.of_eq (by simp [pM])).trans h1) (Reach1.of_step h2 (Reach.refl _))

/-! ## 3. 第 2 段・第 3 段: 字句と相 -/

inductive Tk where
  | U | M | S
  deriving DecidableEq, Repr

open Tk

def tA : Tk → Sy | .U => Sy.one | .M => b | .S => c
def tA' : Tk → Sy | .U => Sy.one | .M => Rb | .S => c
def tX : Tk → Sy | .U => R1 | .M => Rb | .S => Rc
def tY : Tk → Sy | .U => L1 | .M => Lb | .S => Lc
def tZ : Tk → Sy | .U => L11 | .M => Lb1 | .S => Lc
def tW : Tk → Sy | .U => R11 | .M => Rb1 | .S => Rc1
def tV : Tk → Sy | .U => L11 | .M => Lb1 | .S => c2

abbrev us (n : Nat) : List Tk := List.replicate n Tk.U

/-- 字句の右への掃引。 -/
theorem swRt {q : St} (φ ψ : Tk → Sy) {W : List Tk} (hW : ∀ a ∈ W, R q (φ a) (ψ a) .R q ∈ U)
    (L Rt : List Sy) : Reach (K q L (W.map φ ++ Rt)) (K q (L ++ W.map ψ) Rt) := by
  induction W generalizing L with
  | nil => simpa using Reach.refl _
  | cons a W ih =>
    have h1 := sR (hW a (List.mem_cons_self ..)) L (W.map φ ++ Rt)
    have h2 := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (L ++ [ψ a])
    simp only [List.map_cons, List.append_assoc, List.cons_append] at h2 ⊢
    exact (Reach.step h1).trans h2

/-- 字句の左への掃引。 -/
theorem swLt {q : St} (φ ψ : Tk → Sy) {W : List Tk} (hW : ∀ a ∈ W, R q (φ a) (ψ a) .L q ∈ U)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ W.map φ) Rt) (K' q L (W.map ψ ++ Rt)) := by
  induction W generalizing L Rt with
  | nil => simpa using Reach.refl _
  | cons a W ih =>
    have h1 := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (L := L ++ [φ a]) (by simp) Rt
    rw [K'_snoc] at h1
    have h2 := sLn (hW a (List.mem_cons_self ..)) hL (W.map ψ ++ Rt)
    simp only [List.append_assoc, List.map_cons, List.cons_append] at h1 ⊢
    exact h1.trans (Reach.step h2)

/-- q2 の右向きの掃引で Y に写る列（各セルは相 X か相 A'）。 -/
inductive Rep : List Sy → List Tk → Prop
  | nil : Rep [] []
  | cons {x : Sy} {a : Tk} {X : List Sy} {W : List Tk} : (x = tX a ∨ x = tA' a) → Rep X W →
      Rep (x :: X) (a :: W)

def f2R : Sy → Sy | R1 => L1 | Rb => Lb | Rc => Lc | Sy.one => L1 | c => Lc | x => x

theorem Rep.rules {X : List Sy} {W : List Tk} (h : Rep X W) :
    (∀ x ∈ X, R q2 x (f2R x) .R q2 ∈ U) ∧ X.map f2R = W.map tY := by
  induction h with
  | nil => exact ⟨by simp, rfl⟩
  | @cons x a X W hxa _ ih =>
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rcases hxa with rfl | rfl <;> cases a <;> decide
      · exact ih.1 y hy
    · simp only [List.map_cons, ih.2]
      rcases hxa with rfl | rfl <;> cases a <;> rfl

theorem Rep_append {X Y : List Sy} {V W : List Tk} (h1 : Rep X V) (h2 : Rep Y W) : Rep (X ++ Y) (V ++ W) := by
  induction h1 with
  | nil => simpa using h2
  | cons h _ ih => exact .cons h ih

theorem Rep_tX (W : List Tk) : Rep (W.map tX) W := by
  induction W with
  | nil => exact .nil
  | cons a W ih => exact .cons (.inl rfl) ih

theorem Rep_tA' (W : List Tk) : Rep (W.map tA') W := by
  induction W with
  | nil => exact .nil
  | cons a W ih => exact .cons (.inr rfl) ih

/-- 単位の往復: P_r の未消費の 1 を ←1 にし、右端に →1 を書いて戻る。右は相 X に揃う。 -/
theorem zigU {L : List Sy} (hL : L ≠ []) {X : List Sy} {W : List Tk} (hX : Rep X W) :
    Reach (K' q2 (L ++ [Sy.one]) X) (K' q2 L ((Tk.U :: W ++ [Tk.U]).map tX)) := by
  obtain ⟨hr, hm⟩ := hX.rules
  rw [K'_snoc]
  have h1 := sR (p := q2) (q := q2) (x := Sy.one) (y := L1) (by decide) L X
  have h2 := swR (q := q2) f2R hr (L ++ [L1]) []
  have h3 := sL0n (p := q2) (q := q2) (y := R1) (by decide) (L := L ++ [L1] ++ X.map f2R) (by simp)
  have h4 := swLt (q := q2) tY tX (W := Tk.U :: W) (fun a _ => by cases a <;> decide) hL [R1]
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · rw [hm]; simp [tY]
  · simp [tX]

/-- 1^{j+1} を右から読む往復の繰り返し。 -/
theorem zigsU {L : List Sy} (hL : L ≠ []) : ∀ (j : Nat) (X : List Sy) (W : List Tk), Rep X W →
    Reach (K' q2 (L ++ s1 (j + 1)) X) (K' q2 L ((us (j + 1) ++ W ++ us (j + 1)).map tX)) := by
  intro j
  induction j with
  | zero => intro X W hX; simpa using zigU hL hX
  | succ j ih =>
    intro X W hX
    have h1 := zigU (L := L ++ s1 (j + 1)) (by simp [hL]) hX
    have h2 := ih _ (Tk.U :: W ++ [Tk.U]) (Rep_tX _)
    refine (Reach.of_eq ?_).trans (h1.trans (h2.trans (Reach.of_eq ?_)))
    · simp [List.replicate_succ']
    · simp [List.replicate_succ, rep_cons]

/-- 区切りの書込みの前半: q1 が右へ X → Z、右端に c₂、左へ Z → W。 -/
theorem wc2 {L : List Sy} (hL : L ≠ []) (W : List Tk) :
    Reach (K q1 L (W.map tX)) (K' q1 L (W.map tW ++ [c2])) := by
  have h1 := swRt (q := q1) tX tZ (W := W) (fun a _ => by cases a <;> decide) L []
  have h2 := sL0n (p := q1) (q := q1) (y := c2) (by decide) (L := L ++ W.map tZ) (by simp [hL])
  have h3 := swLt (q := q1) tZ tW (W := W) (fun a _ => by cases a <;> decide) hL [c2]
  exact (Reach.of_eq (by simp)).trans (h1.trans ((Reach.step h2).trans h3))

/-- 対 1 b の往復（P_r で左へ進み b に達する。左隣は 1）: 右端に区切り c を書き、1 b を消費する。 -/
theorem zigC {L : List Sy} (hL : L ≠ []) (W : List Tk) :
    Reach (K' q2 (L ++ [Sy.one, b]) (W.map tX))
      (K' q2 L (R1 :: (Tk.M :: W ++ [Tk.S]).map tA')) := by
  rw [show L ++ [Sy.one, b] = (L ++ [Sy.one]) ++ [b] by simp, K'_snoc]
  have h1 := sR (p := q2) (q := q1) (x := b) (y := b2) (by decide) (L ++ [Sy.one]) (W.map tX)
  have h2 := wc2 (L := L ++ [Sy.one] ++ [b2]) (by simp) W
  rw [K'_snoc] at h2
  have h3 := sLn (p := q1) (q := q2) (x := b2) (y := b3) (by decide) (L := L ++ [Sy.one]) (by simp)
    (W.map tW ++ [c2])
  rw [K'_snoc] at h3
  have h4 := sR (p := q2) (q := q2) (x := Sy.one) (y := L1) (by decide) L (b3 :: (W.map tW ++ [c2]))
  have h5 := sR (p := q2) (q := q2) (x := b3) (y := Lb1) (by decide) (L ++ [L1]) (W.map tW ++ [c2])
  have h6 := swRt (q := q2) tW tV (W := W) (fun a _ => by cases a <;> decide) (L ++ [L1] ++ [Lb1]) [c2]
  have h7 := sLn (p := q2) (q := q2) (x := c2) (y := c) (by decide)
    (L := L ++ [L1] ++ [Lb1] ++ W.map tV) (by simp) []
  have h8 := swLt (q := q2) tV tA' (W := Tk.M :: W) (fun a _ => by cases a <;> decide)
    (L := L ++ [L1]) (by simp) [c]
  rw [K'_snoc] at h8
  have h9 := sLn (p := q2) (q := q2) (x := L1) (y := R1) (by decide) hL ((Tk.M :: W).map tA' ++ [c])
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.step h3).trans
    ((Reach.step h4).trans ((Reach.step h5).trans (h6.trans ((Reach.step h7).trans
    ((Reach.of_eq ?_).trans (h8.trans ((Reach.step h9).trans (Reach.of_eq ?_)))))))))))
  · simp [tV]
  · simp [tA']

/-- P_r の群 1 b 1^g（g ≥ 1）。 -/
def grp (g : Nat) : List Sy := [Sy.one, b] ++ s1 g

/-- 1 群ぶん: 右端に 1^g c（相 A' の区切り）を書く。 -/
theorem grp1 {L : List Sy} (hL : L ≠ []) (j : Nat) {X : List Sy} {W : List Tk} (hX : Rep X W) :
    ∃ X', Rep X' ([Tk.U, Tk.M] ++ us (j + 1) ++ W ++ us (j + 1) ++ [Tk.S]) ∧
      Reach (K' q2 (L ++ grp (j + 1)) X) (K' q2 L X') := by
  have h1 := zigsU (L := L ++ [Sy.one, b]) (by simp) j X W hX
  have h2 := zigC hL (us (j + 1) ++ W ++ us (j + 1))
  refine ⟨_, ?_, (Reach.of_eq (by simp [grp])).trans (h1.trans h2)⟩
  have := Rep.cons (x := R1) (a := Tk.U) (.inl rfl) (Rep_tA' (Tk.M :: (us (j + 1) ++ W ++ us (j + 1)) ++ [Tk.S]))
  simpa using this

def Gtok (gs : List Nat) : List Tk := gs.flatMap (fun g => [Tk.U, Tk.M] ++ us g)
def Stok (ns : List Nat) : List Tk := ns.flatMap (fun n => us n ++ [Tk.S])

theorem Stok_append (a c' : List Nat) : Stok (a ++ c') = Stok a ++ Stok c' := by simp [Stok]
theorem Stok_cons (n : Nat) (ns : List Nat) : Stok (n :: ns) = us n ++ [Tk.S] ++ Stok ns := by
  simp [Stok]

/-- 群の並び（テープの順 gs、右から読む。どの群も 1 以上）。 -/
theorem grps {L : List Sy} (hL : L ≠ []) : ∀ (gs : List Nat), (∀ g ∈ gs, 1 ≤ g) →
    ∀ (X : List Sy) (W : List Tk), Rep X W →
    ∃ X', Rep X' (Gtok gs ++ W ++ Stok gs.reverse) ∧
      Reach (K' q2 (L ++ (gs.map grp).flatten) X) (K' q2 L X') := by
  intro gs
  induction gs generalizing L with
  | nil => intro _ X W hX; exact ⟨X, by simpa [Gtok, Stok] using hX, by simpa using Reach.refl _⟩
  | cons g gs ih =>
    intro hg X W hX
    obtain ⟨X1, hX1, h1⟩ := ih (L := L ++ grp g) (by simp [grp]) (fun x hx => hg x (by simp [hx])) X W hX
    obtain ⟨j, rfl⟩ : ∃ j, g = j + 1 := ⟨g - 1, by have := hg g (by simp); omega⟩
    obtain ⟨X2, hX2, h2⟩ := grp1 hL j hX1
    refine ⟨X2, ?_, (Reach.of_eq (by simp)).trans (h1.trans h2)⟩
    simpa [Gtok, Stok] using hX2

/-- 印つきの塊（相 M）の字句: M と単位 t 個。 -/
def tch (ts : List Nat) : List Tk := ts.flatMap (fun t => Tk.M :: us t)

theorem tch_pM (ts : List Nat) : (flat ts).map pM = (tch ts).map tY := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [flat, List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
    simp only [tch, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; simp [chk, pM, tY, List.map_replicate]

theorem tch_pA (ts : List Nat) : (flat ts).map pA = (tch ts).map tA := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [flat, List.map_cons, List.flatten_cons, List.map_append] at ih ⊢
    simp only [tch, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; simp [chk, pA, tA, List.map_replicate]

/-- 区切りを含まない。 -/
def NoS (W : List Tk) : Prop := ∀ a ∈ W, a ≠ Tk.S
/-- 印を含まない。 -/
def NoM (W : List Tk) : Prop := ∀ a ∈ W, a ≠ Tk.M

theorem NoM_tA' {W : List Tk} (h : NoM W) : W.map tA' = W.map tA := by
  apply List.map_congr_left
  intro a ha; have := h a ha; cases a <;> simp_all [tA, tA']

/-- 第 2 段の終わりと第 3 段: P_r の頭 b b 1^{j+1} を読み、第 3 段で右の領域を戻して、
    最初の区切りを ←c₁ にする（サイクルの境目）。 -/
theorem st3 (Q : List Sy) (_hQ : Q ≠ []) (j : Nat) {X : List Sy} {W : List Tk} (hX : Rep X W)
    {W1 W2 : List Tk} (h1 : NoS W1) (h2 : NoM W2) (hW : us (j + 1) ++ W ++ us (j + 1) = W1 ++ Tk.S :: W2) :
    Reach1 (K' q2 (Q ++ [b, b] ++ s1 (j + 1)) X)
      (K q2 (Q ++ [b, b] ++ W1.map tA) (Lc1 :: (W2.map tA ++ [c]))) := by
  have z := zigsU (L := Q ++ [b, b]) (by simp) j X W hX
  rw [hW] at z
  -- (b): L b b₂(b b) R
  have e0 : K' q2 (Q ++ [b, b]) ((W1 ++ Tk.S :: W2).map tX) =
      K q2 (Q ++ [b]) (b :: (W1 ++ Tk.S :: W2).map tX) := by
    rw [show Q ++ [b, b] = (Q ++ [b]) ++ [b] by simp, K'_snoc]
  have s1' := sR (p := q2) (q := q1) (x := b) (y := b2) (by decide) (Q ++ [b]) ((W1 ++ Tk.S :: W2).map tX)
  have s2 := wc2 (L := Q ++ [b] ++ [b2]) (by simp) (W1 ++ Tk.S :: W2)
  rw [K'_snoc] at s2
  have s3 := sLn (p := q1) (q := q2) (x := b2) (y := b3) (by decide) (L := Q ++ [b]) (by simp)
    ((W1 ++ Tk.S :: W2).map tW ++ [c2])
  rw [K'_snoc] at s3
  have s4 := sR (p := q2) (q := q1) (x := b) (y := b2) (by decide) Q (b3 :: ((W1 ++ Tk.S :: W2).map tW ++ [c2]))
  have s5 := sLn (p := q1) (q := q2) (x := b3) (y := Rb1) (by decide) (L := Q ++ [b2]) (by simp)
    ((W1 ++ Tk.S :: W2).map tW ++ [c2])
  rw [K'_snoc] at s5
  have s6 := sR (p := q2) (q := q1) (x := b2) (y := b) (by decide) Q (Rb1 :: ((W1 ++ Tk.S :: W2).map tW ++ [c2]))
  have s7 := sR (p := q1) (q := q1) (x := Rb1) (y := b) (by decide) (Q ++ [b]) ((W1 ++ Tk.S :: W2).map tW ++ [c2])
  -- 第 3 段: q1 右 W → A（最初の区切りまで）
  have s8 := swRt (q := q1) tW tA (W := W1)
    (fun a ha => by have := h1 a ha; cases a <;> simp_all <;> decide) (Q ++ [b] ++ [b])
    (Rc1 :: (W2.map tW ++ [c2]))
  have s9 := sR (p := q1) (q := q2) (x := Rc1) (y := Lc1) (by decide) (Q ++ [b] ++ [b] ++ W1.map tA)
    (W2.map tW ++ [c2])
  have s10 := swRt (q := q2) tW tV (W := W2) (fun a _ => by cases a <;> decide)
    (Q ++ [b] ++ [b] ++ W1.map tA ++ [Lc1]) [c2]
  have s11 := sLn (p := q2) (q := q2) (x := c2) (y := c) (by decide)
    (L := Q ++ [b] ++ [b] ++ W1.map tA ++ [Lc1] ++ W2.map tV) (by simp) []
  have s12 := swLt (q := q2) tV tA' (W := W2) (fun a _ => by cases a <;> decide)
    (L := Q ++ [b] ++ [b] ++ W1.map tA ++ [Lc1]) (by simp) [c]
  rw [K'_snoc] at s12
  refine rtrans1 (z.trans (Reach.of_eq e0)) (Reach1.of_step s1' ?_)
  refine (Reach.of_eq (by simp)).trans (s2.trans ((Reach.step s3).trans ((Reach.step s4).trans ?_)))
  refine (Reach.of_eq (by simp)).trans ((Reach.step s5).trans ((Reach.step s6).trans ?_))
  refine (Reach.step s7).trans ((Reach.of_eq (by simp [tW])).trans (s8.trans ?_))
  refine (Reach.step s9).trans (s10.trans ((Reach.step s11).trans ?_))
  refine s12.trans (Reach.of_eq ?_)
  rw [NoM_tA' h2]; simp

/-! ## 4. 1 サイクルと停止のサイクル -/

/-- P_r（テープの順）: b b 1^{g0} (1 b 1^{g})…。 -/
def Pr (g0 : Nat) (gs : List Nat) : List Sy := [b, b] ++ s1 g0 ++ (gs.map grp).flatten

theorem NoS_append {V W : List Tk} (h1 : NoS V) (h2 : NoS W) : NoS (V ++ W) := by
  intro a ha; rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h
theorem NoM_append {V W : List Tk} (h1 : NoM V) (h2 : NoM W) : NoM (V ++ W) := by
  intro a ha; rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h
theorem NoS_us (n : Nat) : NoS (us n) := by intro a ha hC; subst hC; simp [List.mem_replicate] at ha
theorem NoM_us (n : Nat) : NoM (us n) := by intro a ha hC; subst hC; simp [List.mem_replicate] at ha
theorem NoS_Gtok (gs : List Nat) : NoS (Gtok gs) := by
  intro a ha hC; subst hC; simp [Gtok, List.mem_flatMap, List.mem_replicate] at ha
theorem NoS_tch (ts : List Nat) : NoS (tch ts) := by
  intro a ha hC; subst hC; simp [tch, List.mem_flatMap, List.mem_replicate] at ha
theorem NoM_Stok (ns : List Nat) : NoM (Stok ns) := by
  intro a ha hC; subst hC; simp [Stok, List.mem_flatMap, List.mem_replicate] at ha

theorem tA_Gtok (gs : List Nat) : (Gtok gs).map tA = (gs.map grp).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    show (([Tk.U, Tk.M] ++ us g) ++ Gtok gs).map tA = _
    rw [List.map_append, ih]; simp [tA, grp, List.map_replicate]
theorem tA_us (n : Nat) : (us n).map tA = s1 n := by simp [List.map_replicate, tA]

/-- 1 サイクル（停止しない場合）。サイクルの始め（P_0 の 2 つ目の b に印、その右に跡 ←1^m、ヘッドは A_r の
    左端で q1）から、サイクルの境目（跡は 1^{m + N_r + 1 + N_s}、その右の ←c₁ をヘッドが q2 で読む）まで。
    右の符号は A_r A_s を除き、P_r の書く語 A_{g_1} … A_{g_k} A_{g0}（区切り c つき）を足したもの。 -/
theorem cycle (Q : List Sy) (hQ : Q ≠ []) (j0 : Nat) (gs : List Nat) (hgs : ∀ g ∈ gs, 1 ≤ g)
    (ts : List Nat) (m Ns : Nat) (restN : List Nat) :
    Reach1 (K q1 (Q ++ Pr (j0 + 1) gs ++ (flat ts.reverse).map pA ++ [Lb] ++ sL1 m)
        (s1 ts.length ++ c :: (Stok (Ns :: restN)).map tA))
      (K q2 (Q ++ Pr (j0 + 1) gs ++ (flat ts.reverse).map pA ++ [b] ++ s1 (m + ts.length + 1 + Ns))
        (Lc1 :: (Stok (restN ++ gs.reverse ++ [j0 + 1])).map tA)) := by
  have hL : Q ++ Pr (j0 + 1) gs ≠ [] := by simp [hQ]
  have h1 := st1 (Q ++ Pr (j0 + 1) gs) ts m ((Stok (Ns :: restN)).map tA)
  have h2 := swLt (q := q2) tY tX (W := tch (ts.reverse ++ [0]) ++ us (m + ts.length))
    (fun a _ => by cases a <;> decide) hL (R1 :: (Stok (Ns :: restN)).map tA)
  have hX : Rep ((tch (ts.reverse ++ [0]) ++ us (m + ts.length)).map tX ++
      R1 :: (Stok (Ns :: restN)).map tA)
      (tch (ts.reverse ++ [0]) ++ us (m + ts.length) ++ [Tk.U] ++ Stok (Ns :: restN)) := by
    have a1 := Rep_tX (tch (ts.reverse ++ [0]) ++ us (m + ts.length))
    have a2 : Rep [R1] [Tk.U] := .cons (.inl rfl) .nil
    have a3 := Rep_tA' (Stok (Ns :: restN))
    rw [NoM_tA' (NoM_Stok _)] at a3
    simpa using Rep_append (Rep_append a1 a2) a3
  obtain ⟨X1, hX1, h3⟩ := grps (L := Q ++ [b, b] ++ s1 (j0 + 1)) (by simp) gs hgs _ _ hX
  have hW1 : NoS (us (j0 + 1) ++ Gtok gs ++ tch (ts.reverse ++ [0]) ++ us (m + ts.length) ++ [Tk.U] ++
      us Ns) := by
    refine NoS_append (NoS_append (NoS_append (NoS_append (NoS_append (NoS_us _) (NoS_Gtok _))
      (NoS_tch _)) (NoS_us _)) ?_) (NoS_us _)
    intro a ha; simp at ha; rw [ha]; decide
  have hW2 : NoM (Stok restN ++ Stok gs.reverse ++ us (j0 + 1)) :=
    NoM_append (NoM_append (NoM_Stok _) (NoM_Stok _)) (NoM_us _)
  have h4 := st3 Q hQ j0 hX1 hW1 hW2 (by simp [Stok_cons])
  refine h1.trans ((Reach.of_eq ?_).trans (h2.trans ((Reach.of_eq ?_).trans (h3.trans
    ((Reach.of_eq ?_).trans (h4.reach.trans (Reach.of_eq ?_)))))))
  · rw [show flat ts.reverse ++ [xb] = flat (ts.reverse ++ [0]) by simp [flat_append, flat_singleton, chk],
      tch_pM]; simp [tY]
  · simp [Pr]
  · simp
  · congr 1
    · simp only [List.map_append, tA_us, tA_Gtok, ← tch_pA]
      simp [Pr, flat_append, flat_singleton, chk, pA, tA, rep_cons, rep_add_app, Nat.add_assoc]
      rw [show m + (ts.length + (1 + Ns)) = m + (ts.length + Ns) + 1 by omega]; rfl
    · simp [Stok_append, Stok, tA, List.map_replicate]

/-- サイクルの境目から次のサイクルの始めへ: ←c₁ を c₂ にし、跡 1^k を ←1 にして P_0 の 2 つ目の b に印。 -/
theorem bnd (Pd : List Sy) (_hP : Pd ≠ []) (k : Nat) (Rest : List Sy) :
    Reach1 (K q2 (Pd ++ [b] ++ s1 k) (Lc1 :: Rest)) (K q1 (Pd ++ [Lb] ++ sL1 (k + 1)) Rest) := by
  have h1 := sLn (p := q2) (q := q1) (x := Lc1) (y := c2) (by decide) (L := Pd ++ [b] ++ s1 k) (by simp) Rest
  have h2 := swL (q := q1) (fun _ => c2) (X := s1 k) (fun x hx => by
    simp [List.mem_replicate] at hx; rw [hx.2]; decide) (L := Pd ++ [b]) (by simp) (c2 :: Rest)
  rw [K'_snoc] at h2
  have h3 := sR (p := q1) (q := q1) (x := b) (y := Lb) (by decide) Pd ((s1 k).map (fun _ => c2) ++ c2 :: Rest)
  have h4 := swR (q := q1) (fun _ => L1) (X := (s1 k).map (fun _ => c2) ++ [c2]) (fun x hx => by
    simp [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩ | rfl <;> decide) (Pd ++ [Lb]) Rest
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans ((Reach.of_eq (by simp)).trans
    (h4.trans (Reach.of_eq ?_)))))
  simp [List.map_replicate, List.replicate_succ']

/-- 停止記号 a_{n+1} のサイクル: P_n … P_0 のすべてに印をつけ、第 2 段の最初の左向きの掃引で
    P_{n+1} = ←c₁ ←c₁ に達し、q2 が ←c₁ を c₂ にして q1 で左へ、q1 が ←c₁ を読んで停止する。 -/
theorem haltcyc (ts : List Nat) (m Ns : Nat) (restN : List Nat) :
    Reach1 (K q1 ([Lc1, Lc1] ++ (flat ts.reverse).map pA ++ [Lb] ++ sL1 m)
        (s1 ts.length ++ c :: (Stok (Ns :: restN)).map tA))
      (K q1 [] (Lc1 :: c2 :: ((tch (ts.reverse ++ [0]) ++ us (m + ts.length)).map tX ++
        R1 :: (Stok (Ns :: restN)).map tA))) := by
  have h1 := st1 [Lc1, Lc1] ts m ((Stok (Ns :: restN)).map tA)
  have h2 := swLt (q := q2) tY tX (W := tch (ts.reverse ++ [0]) ++ us (m + ts.length))
    (fun a _ => by cases a <;> decide) (L := [Lc1, Lc1]) (by simp) (R1 :: (Stok (Ns :: restN)).map tA)
  rw [show ([Lc1, Lc1] : List Sy) = [Lc1] ++ [Lc1] from rfl, K'_snoc] at h2
  have h3 := sLn (p := q2) (q := q1) (x := Lc1) (y := c2) (by decide) (L := [Lc1]) (by simp)
    ((tch (ts.reverse ++ [0]) ++ us (m + ts.length)).map tX ++ R1 :: (Stok (Ns :: restN)).map tA)
  rw [show ([Lc1] : List Sy) = [] ++ [Lc1] from rfl, K'_snoc] at h3
  refine rtrans1 (Reach.refl _) (Reach1.trans h1 ((Reach.of_eq ?_).trans (h2.trans (Reach.step h3))))
  rw [show flat ts.reverse ++ [xb] = flat (ts.reverse ++ [0]) by simp [flat_append, flat_singleton, chk],
    tch_pM]; simp [tY]

/-- 停止配置: q1 が ←c₁ を読む（規則が無い）。 -/
theorem halted_q1 (X : List Sy) : Halted U (K q1 [] (Lc1 :: X)) := Tape.halted_of (by decide) [] X

end UTM.R218
