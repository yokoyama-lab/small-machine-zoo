/-
  Rogozhin の小型万能チューリング機械 UTM(4,6) の機械語レベルの補題。

  出典: Yu. Rogozhin, "Small universal Turing machines", Theoretical Computer Science 168 (1996) 215–240。
  §8（pp. 231–233）。表は p. 232（`R46Table.lean`、書き写した TSV からの生成物）。

  記号は 0（空白、ここでは `z`）, 1, b, ←b（`Lb`）, →b（`Rb`）, c。状態 q1 … q4。
  規則の無い組 (q3, ←b)・(q4, ←b) で停止する（22 規則）。

  テープの見方（この形式化の要点）:
  * 第 1 段（q1）: A_r の 1 を 1 個読むたびに、左の符号の領域の印 b を右から 1 個ずつ →b に替える
    （塊 b 1^t を相 M: b ↦ →b, 1 ↦ 0 に写す）。
  * 第 2 段: 右の領域のセルを 3 種の字句（単位 U、消費済みの印 M、区切りつき単位 C = 単位 + 区切り）で見る。
    左向きの掃引の後は相 X（U = 1, M = →b, 区切り = c）、右向きの掃引の後は相 Y（U = 0, M = ←b, 区切り = b）。
    q2 の左向きの掃引は Y → X（区切り b は左隣の 0 と組んで 5 ステップの往復で c に戻る）、
    q2・q4 の右向きの掃引は X → Y。右端の空白に q2 は 1 を、q4 は c を書く。
  * 第 3 段（q3）: X の印 →b を b に戻しながら右へ進み、最初の c を 1 にして次のサイクル（q1）へ。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R46Table
import UTM.Tape

namespace UTM.R46

open URTM URTM.KState URTM.CTSH.Sim
open UTM.Tape (rep_snoc rep_cons rep_add_app)

open Sy St

/-! ## 1. 配置 `K q L R` と 1 ステップ（`Tape.lean` の補題を UTM(4,6)・空白 0 に特化） -/

/-- 配置: 状態 q、ヘッドより左（左から並べる）L、ヘッド位置から右 R（R が空ならヘッドは空白 0）。 -/
abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.z q L R

/-- ヘッドが L の最後の記号にある配置。 -/
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.z q L R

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
theorem sL0n {p q : St} {y : Sy} (hr : R p z y .L q ∈ U) {L : List Sy} (hL : L ≠ []) :
    Step U (K p L []) (K' q L [y]) := Tape.sL0n hr hL
theorem swR {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .R q ∈ U)
    (L Rt : List Sy) : Reach (K q L (X ++ Rt)) (K q (L ++ X.map f) Rt) := Tape.swR f hX L Rt
theorem swL {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .L q ∈ U)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ X) Rt) (K' q L (X.map f ++ Rt)) := Tape.swL f hX hL Rt

abbrev s1 (n : Nat) : List Sy := List.replicate n Sy.one
abbrev zs (n : Nat) : List Sy := List.replicate n Sy.z

/-! ## 2. 第 1 段（索引） -/

/-- 左の符号の領域の抽象的な文字（印 b と 1）。 -/
inductive Pa where
  | xb | x1
  deriving DecidableEq, Repr

open Pa

/-- 相 A: 原典の表記どおり。 -/
def pA : Pa → Sy | .xb => b | .x1 => Sy.one
/-- 相 M: 第 1 段で印をつけた後（b ↦ →b, 1 ↦ 0）。 -/
def pM : Pa → Sy | .xb => Rb | .x1 => z

/-- 塊: b 1^t。 -/
def chk (t : Nat) : List Pa := xb :: List.replicate t x1

def flat (ts : List Nat) : List Pa := (ts.map chk).flatten

theorem flat_append (ts us : List Nat) : flat (ts ++ us) = flat ts ++ flat us := by simp [flat]
theorem flat_singleton (t : Nat) : flat [t] = chk t := by simp [flat]

def f1L : Sy → Sy | Sy.one => Lb | z => Lb | Rb => b | x => x
def f1R : Sy → Sy | Lb => z | b => Rb | x => x

/-- 1 と 0 だけの列。 -/
def OZ (Y : List Sy) : Prop := ∀ y ∈ Y, y = Sy.one ∨ y = z

theorem f1R_f1L_pM (V : List Pa) : ((V.map pM).map f1L).map f1R = V.map pM := by
  induction V with
  | nil => rfl
  | cons a V ih => simp only [List.map_cons, ih]; cases a <;> rfl

theorem f1R_f1L_OZ {Y : List Sy} (h : OZ Y) : (Y.map f1L).map f1R = zs Y.length := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rcases h y (List.mem_cons_self ..) with rfl | rfl <;> rfl

theorem OZ_zs (n : Nat) : OZ (zs n) := by
  intro y hy; simp [List.mem_replicate] at hy; exact .inr hy.2
theorem OZ_s1 (n : Nat) : OZ (s1 n) := by
  intro y hy; simp [List.mem_replicate] at hy; exact .inl hy.2

/-- 第 1 段の 1 往復: A_r の 1 を 1 個読み（0 にし）、左の塊 b 1^t に印をつける。 -/
theorem zig1 (L0 : List Sy) (t : Nat) (V : List Pa) {Y : List Sy} (hY : OZ Y) (Rt : List Sy) :
    Reach1 (K q1 (L0 ++ [b] ++ s1 t ++ V.map pM ++ Y) (Sy.one :: Rt))
      (K q1 (L0 ++ (chk t ++ V).map pM ++ zs (Y.length + 1)) Rt) := by
  have h1 := sLn (p := q1) (q := q1) (x := Sy.one) (y := Lb) (by decide)
    (L := L0 ++ [b] ++ s1 t ++ V.map pM ++ Y) (by simp) Rt
  have h2 := swL (q := q1) f1L (X := s1 t ++ V.map pM ++ Y)
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_map] at hx
      rcases hx with (⟨_, rfl⟩ | ⟨a, _, rfl⟩) | hy
      · decide
      · cases a <;> decide
      · rcases hY x hy with rfl | rfl <;> decide)
    (L := L0 ++ [b]) (by simp) (Lb :: Rt)
  rw [K'_snoc] at h2
  have h3 := sR (p := q1) (q := q1) (x := b) (y := Rb) (by decide) L0
    ((s1 t ++ V.map pM ++ Y).map f1L ++ Lb :: Rt)
  have h4 := swR (q := q1) f1R (X := (s1 t ++ V.map pM ++ Y).map f1L ++ [Lb])
    (fun x hx => by
      simp only [List.mem_append, List.mem_map, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨y, ((⟨_, rfl⟩ | ⟨a, _, rfl⟩) | hy), rfl⟩ | rfl
      · decide
      · cases a <;> decide
      · rcases hY y hy with rfl | rfl <;> decide
      · decide)
    (L0 ++ [Rb]) Rt
  refine Reach1.of_step h1 ((Reach.of_eq ?_).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp
  · simp
  · simp only [List.map_append, List.map_map]
    have e1 : (s1 t).map (f1R ∘ f1L) = zs t := by simp [List.map_replicate, f1L, f1R]
    have e2 : V.map (f1R ∘ f1L ∘ pM) = V.map pM := by
      have := f1R_f1L_pM V; simpa [List.map_map] using this
    have e3 : Y.map (f1R ∘ f1L) = zs Y.length := by rw [← List.map_map, f1R_f1L_OZ hY]
    rw [e1, e2, e3]
    simp [chk, pM, f1R, List.replicate_succ', List.map_replicate]

/-- 第 1 段の残りの往復（塊の並びを右から、1 往復に 1 塊）。ts は右から並べたもの。 -/
theorem stage1 (L0 : List Sy) (Rt : List Sy) : ∀ (ts : List Nat) (V : List Pa) (m : Nat),
    Reach (K q1 (L0 ++ (flat ts.reverse).map pA ++ V.map pM ++ zs m) (s1 ts.length ++ Rt))
      (K q1 (L0 ++ (flat ts.reverse ++ V).map pM ++ zs (m + ts.length)) Rt) := by
  intro ts
  induction ts with
  | nil => intro V m; simpa [flat] using Reach.refl _
  | cons t ts ih =>
    intro V m
    have h1 := zig1 (L0 ++ (flat ts.reverse).map pA) t V (OZ_zs m) (s1 ts.length ++ Rt)
    have h2 := ih (chk t ++ V) (m + 1)
    refine (Reach.of_eq ?_).trans (h1.reach.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
    · simp [flat_append, flat_singleton, chk, pA, List.map_replicate, List.replicate_succ]
    · simp
    · simp [flat_append, flat_singleton, Nat.add_assoc, Nat.add_comm 1]

/-- 第 1 段の全体: A_r（塊の個数 = N_r 個の 1）を読み、右端の塊から N_r 個に印をつけ、
    A_r の後の c を 0 にして q4 に入る。 -/
theorem st1 (L0 : List Sy) (t : Nat) (ts : List Nat) (k : Nat) (Rest : List Sy) :
    Reach1 (K q1 (L0 ++ (flat (t :: ts).reverse).map pA ++ s1 k) (s1 (t :: ts).length ++ c :: Rest))
      (K q4 (L0 ++ (flat (t :: ts).reverse).map pM ++ zs (k + (t :: ts).length + 1)) Rest) := by
  have h1 := zig1 (L0 ++ (flat ts.reverse).map pA) t [] (OZ_s1 k) (s1 ts.length ++ c :: Rest)
  have h2 := stage1 L0 (c :: Rest) ts (chk t) (k + 1)
  have h3 := sR (p := q1) (q := q4) (x := c) (y := z) (by decide)
    (L0 ++ (flat ts.reverse ++ chk t).map pM ++ zs (k + 1 + ts.length)) Rest
  refine rtrans1 (Reach.of_eq ?_) (h1.trans ((Reach.of_eq ?_).trans (h2.trans ((Reach.step h3).trans
    (Reach.of_eq ?_)))))
  · simp [flat_append, flat_singleton, chk, pA, List.map_replicate, List.replicate_succ]
  · simp
  · simp only [flat_append, flat_singleton, List.reverse_cons, List.length_cons, List.map_append,
      List.append_assoc]
    rw [show k + (ts.length + 1) + 1 = k + 1 + ts.length + 1 by omega]
    simp [List.replicate_succ']

/-! ## 3. 第 2 段（印字）: 字句と相 -/

/-- 右の領域の字句: 単位 U、消費済みの印 M、区切りつき単位 C（単位の直後に区切り）。 -/
inductive Tk where
  | U | M | C
  deriving DecidableEq, Repr

open Tk

/-- 相 X（左向きの掃引の後）。 -/
def tX : Tk → List Sy | .U => [Sy.one] | .M => [Rb] | .C => [Sy.one, c]
/-- 相 Y（右向きの掃引の後）。 -/
def tY : Tk → List Sy | .U => [z] | .M => [Lb] | .C => [z, b]

def fX (W : List Tk) : List Sy := W.flatMap tX
def fY (W : List Tk) : List Sy := W.flatMap tY

@[simp] theorem fX_nil : fX [] = [] := rfl
@[simp] theorem fY_nil : fY [] = [] := rfl
@[simp] theorem fX_cons (a : Tk) (W : List Tk) : fX (a :: W) = tX a ++ fX W := by simp [fX]
@[simp] theorem fY_cons (a : Tk) (W : List Tk) : fY (a :: W) = tY a ++ fY W := by simp [fY]
@[simp] theorem fX_append (V W : List Tk) : fX (V ++ W) = fX V ++ fX W := by simp [fX]
@[simp] theorem fY_append (V W : List Tk) : fY (V ++ W) = fY V ++ fY W := by simp [fY]

abbrev us (n : Nat) : List Tk := List.replicate n Tk.U

theorem fX_us (n : Nat) : fX (us n) = s1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, tX]
theorem fY_us (n : Nat) : fY (us n) = zs n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, tY]

/-- 右向きの掃引の書換（q2・q4 で共通）。 -/
def f2R : Sy → Sy | Sy.one => z | Rb => Lb | c => b | x => x

theorem fX_map_f2R (W : List Tk) : (fX W).map f2R = fY W := by
  induction W with
  | nil => rfl
  | cons a W ih => cases a <;> simp [ih, tX, tY, f2R]

/-- 右向きの掃引（q2 または q4）: 相 X → 相 Y。 -/
theorem rsw {q : St} (hq : q = q2 ∨ q = q4)
    (L0 : List Sy) (W : List Tk) (Rt : List Sy) :
    Reach (K q L0 (fX W ++ Rt)) (K q (L0 ++ fY W) Rt) := by
  have := swR (q := q) f2R (X := fX W) (fun x hx => by
    simp only [fX, List.mem_flatMap] at hx
    obtain ⟨a, _, hx⟩ := hx
    rcases hq with rfl | rfl <;> cases a <;> simp [tX] at hx <;>
      rcases hx with rfl | rfl <;> decide) L0 Rt
  rwa [fX_map_f2R] at this

/-- 左向きの掃引（q2）: 相 Y → 相 X。区切り b は左隣の 0 と組んで 5 ステップで c に戻る。 -/
theorem lsw (W : List Tk) : ∀ {L : List Sy}, L ≠ [] → ∀ Rt : List Sy,
    Reach (K' q2 (L ++ fY W) Rt) (K' q2 L (fX W ++ Rt)) := by
  induction W with
  | nil => intro L _ Rt; simpa using Reach.refl _
  | cons a W ih =>
    intro L hL Rt
    have h1 := ih (L := L ++ tY a) (by simp [hL]) Rt
    simp only [fY_cons, fX_cons, List.append_assoc] at h1 ⊢
    refine h1.trans ?_
    cases a with
    | U =>
      rw [show tY Tk.U = [z] from rfl, ← List.append_assoc, K'_snoc]
      exact Reach.step (sLn (p := q2) (q := q2) (x := z) (y := Sy.one) (by decide) hL _)
    | M =>
      rw [show tY Tk.M = [Lb] from rfl, ← List.append_assoc, K'_snoc]
      exact Reach.step (sLn (p := q2) (q := q2) (x := Lb) (y := Rb) (by decide) hL _)
    | C =>
      rw [show tY Tk.C = [z, b] from rfl, show L ++ [z, b] = (L ++ [z]) ++ [b] by simp, K'_snoc]
      have s1' := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := L ++ [z]) (by simp)
        (fX W ++ Rt)
      rw [K'_snoc] at s1'
      have s2 := sR (p := q3) (q := q1) (x := z) (y := c) (by decide) L (Rb :: (fX W ++ Rt))
      have s3 := sLn (p := q1) (q := q1) (x := Rb) (y := b) (by decide) (L := L ++ [c]) (by simp)
        (fX W ++ Rt)
      rw [K'_snoc] at s3
      have s4 := sR (p := q1) (q := q4) (x := c) (y := z) (by decide) L (b :: (fX W ++ Rt))
      have s5 := sLn (p := q4) (q := q2) (x := b) (y := c) (by decide) (L := L ++ [z]) (by simp)
        (fX W ++ Rt)
      rw [K'_snoc] at s5
      have s6 := sLn (p := q2) (q := q2) (x := z) (y := Sy.one) (by decide) hL (c :: (fX W ++ Rt))
      exact (Reach.step s1').trans ((Reach.step s2).trans ((Reach.step s3).trans ((Reach.step s4).trans
        ((Reach.step s5).trans ((Reach.step s6).trans (Reach.of_eq (by simp [tX])))))))

/-! ## 4. 第 2 段の往復 -/

/-- 未消費の印 →b（第 1 段で印をつけた塊の頭）に達した往復: 印を消費し、右端に 1 を書く。 -/
theorem zigM {L : List Sy} (hL : L ≠ []) (W : List Tk) :
    Reach (K' q2 (L ++ [Rb]) (fX W)) (K' q2 L (fX (M :: W ++ [Tk.U]))) := by
  rw [K'_snoc]
  have h1 := sR (p := q2) (q := q2) (x := Rb) (y := Lb) (by decide) L (fX W)
  have h2 := rsw (q := q2) (.inl rfl) (L ++ [Lb]) W []
  have h3 := sL0n (p := q2) (q := q2) (y := Sy.one) (by decide) (L := L ++ [Lb] ++ fY W) (by simp)
  have h4 := lsw (Tk.M :: W) hL [Sy.one]
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp [tY]
  · simp [tX]

/-- P_r の未消費の 1 に達した往復: 1 を消費し（0 にし）、右端に 1 を書く。 -/
theorem zigO {L : List Sy} (hL : L ≠ []) (W : List Tk) :
    Reach (K' q2 (L ++ [Sy.one]) (fX W)) (K' q2 L (fX (Tk.U :: W ++ [Tk.U]))) := by
  rw [K'_snoc]
  have h1 := sR (p := q2) (q := q2) (x := Sy.one) (y := z) (by decide) L (fX W)
  have h2 := rsw (q := q2) (.inl rfl) (L ++ [z]) W []
  have h3 := sL0n (p := q2) (q := q2) (y := Sy.one) (by decide) (L := L ++ [z] ++ fY W) (by simp)
  have h4 := lsw (Tk.U :: W) hL [Sy.one]
  refine (Reach.step h1).trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans (Reach.of_eq ?_))))))
  · simp [tY]
  · simp [tX]

/-- P_r の対 b b に達した往復: 2 つの印を消費し、右端に区切り c を書く（直前の単位と組んで C）。 -/
theorem zigC {L : List Sy} (hL : L ≠ []) (W : List Tk) :
    Reach (K' q2 (L ++ [b, b]) (fX (W ++ [Tk.U]))) (K' q2 L (fX (M :: M :: W ++ [Tk.C]))) := by
  rw [show L ++ [b, b] = (L ++ [b]) ++ [b] by simp, K'_snoc]
  have h1 := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := L ++ [b]) (by simp)
    (fX (W ++ [Tk.U]))
  rw [K'_snoc] at h1
  have h2 := sR (p := q3) (q := q4) (x := b) (y := Lb) (by decide) L (Rb :: fX (W ++ [Tk.U]))
  have h3 := sR (p := q4) (q := q4) (x := Rb) (y := Lb) (by decide) (L ++ [Lb]) (fX (W ++ [Tk.U]))
  have h4 := rsw (q := q4) (.inr rfl) (L ++ [Lb] ++ [Lb]) (W ++ [Tk.U]) []
  have h5 := sL0n (p := q4) (q := q2) (y := c) (by decide)
    (L := L ++ [Lb] ++ [Lb] ++ fY (W ++ [Tk.U])) (by simp)
  have h6 := lsw (Tk.M :: Tk.M :: W ++ [Tk.U]) hL [c]
  refine (Reach.step h1).trans ((Reach.step h2).trans ((Reach.step h3).trans
    ((Reach.of_eq (by simp)).trans (h4.trans ((Reach.step h5).trans
    ((Reach.of_eq ?_).trans (h6.trans (Reach.of_eq ?_))))))))
  · simp [tY]
  · simp [tX]

/-- 1^g を右から読む往復の繰り返し。 -/
theorem zigsO {L : List Sy} (hL : L ≠ []) : ∀ (g : Nat) (W : List Tk),
    Reach (K' q2 (L ++ s1 g) (fX W)) (K' q2 L (fX (us g ++ W ++ us g))) := by
  intro g
  induction g with
  | zero => intro W; simpa using Reach.refl _
  | succ g ih =>
    intro W
    have h1 := zigO (L := L ++ s1 g) (by simp [hL]) W
    have h2 := ih (Tk.U :: W ++ [Tk.U])
    refine (Reach.of_eq ?_).trans (h1.trans (h2.trans (Reach.of_eq ?_)))
    · simp [List.replicate_succ']
    · simp [fX_us, tX, rep_cons, List.replicate_succ]

/-- 区切りつきの群: n ≥ 1 個の単位と区切り（相 X では 1^n c）。 -/
def blk (n : Nat) : List Tk := us (n - 1) ++ [Tk.C]

theorem fX_blk {n : Nat} (hn : 1 ≤ n) : fX (blk n) = s1 n ++ [c] := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp [blk, fX_us, tX, List.replicate_succ']

/-- P_r の群 b b 1^g。 -/
def grp (g : Nat) : List Sy := [b, b] ++ s1 g

/-- 1 群ぶん（右端の単位 u 個と合わせて u + g ≥ 1 個の単位の後に区切り）。 -/
theorem grpStep {L : List Sy} (hL : L ≠ []) (g u : Nat) (hug : 1 ≤ u + g) (V : List Tk) :
    Reach (K' q2 (L ++ grp g) (fX (V ++ us u)))
      (K' q2 L (fX (M :: M :: us g ++ V ++ blk (u + g)))) := by
  have h1 := zigsO (L := L ++ [b, b]) (by simp) g (V ++ us u)
  obtain ⟨j, hj⟩ : ∃ j, u + g = j + 1 := ⟨u + g - 1, by omega⟩
  have h2 := zigC hL (us g ++ V ++ us j)
  refine (Reach.of_eq (by simp [grp])).trans (h1.trans ((Reach.of_eq ?_).trans (h2.trans (Reach.of_eq ?_))))
  · congr 2
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.replicate_append_replicate, hj,
      List.replicate_succ']
    simp
  · simp [blk, hj]

def Ptok (gs : List Nat) : List Tk := gs.flatMap (fun g => M :: M :: us g)
def sTok (ns : List Nat) : List Tk := ns.flatMap blk

/-- 群の並び（テープの順 gs、右から読む。どの群も 1 以上）。 -/
theorem grps {L : List Sy} (hL : L ≠ []) : ∀ (gs : List Nat), (∀ g ∈ gs, 1 ≤ g) → ∀ V : List Tk,
    Reach (K' q2 (L ++ (gs.map grp).flatten) (fX V))
      (K' q2 L (fX (Ptok gs ++ V ++ sTok gs.reverse))) := by
  intro gs
  induction gs generalizing L with
  | nil => intro _ V; simpa [Ptok, sTok] using Reach.refl _
  | cons g gs ih =>
    intro hg V
    have h1 := ih (L := L ++ grp g) (by simp [grp]) (fun x hx => hg x (by simp [hx])) V
    have h2 := grpStep hL g 0 (by have := hg g (by simp); omega) (Ptok gs ++ V ++ sTok gs.reverse)
    refine (Reach.of_eq (by simp)).trans (h1.trans ((Reach.of_eq (by simp)).trans
      (h2.trans (Reach.of_eq ?_))))
    simp [Ptok, sTok]

/-- 塊の字句（消費済み）: M と単位 t 個。 -/
def tch (ts : List Nat) : List Tk := ts.flatMap (fun t => M :: us t)

/-- 第 1 段で印をつけた塊を右から 1 つずつ消費する（1 つにつき右端に 1 を 1 個）。 -/
theorem stage2M {L : List Sy} (hL : L ≠ []) : ∀ (cs : List Nat) (W : List Tk),
    Reach (K' q2 (L ++ (flat cs.reverse).map pM) (fX W))
      (K' q2 L (fX (tch cs.reverse ++ W ++ us cs.length))) := by
  intro cs
  induction cs with
  | nil => intro W; simpa [flat, tch] using Reach.refl _
  | cons t ts ih =>
    intro W
    have e : L ++ (flat (t :: ts).reverse).map pM = (L ++ (flat ts.reverse).map pM ++ [Rb]) ++ fY (us t) := by
      simp [flat_append, flat_singleton, chk, pM, fY_us, List.map_replicate]
    have h1 := lsw (us t) (L := L ++ (flat ts.reverse).map pM ++ [Rb]) (by simp) (fX W)
    have h2 := zigM (L := L ++ (flat ts.reverse).map pM) (by simp [hL]) (us t ++ W)
    have h3 := ih (Tk.M :: (us t ++ W) ++ [Tk.U])
    refine (Reach.of_eq (by rw [e])).trans (h1.trans ((Reach.of_eq (by simp)).trans (h2.trans
      ((Reach.of_eq (by simp)).trans (h3.trans (Reach.of_eq ?_))))))
    simp [tch, fX_us, tX, List.replicate_succ]

/-! ## 5. 第 3 段（復元） -/

/-- 区切りを含まない字句の列。 -/
def NoC (W : List Tk) : Prop := ∀ a ∈ W, a ≠ Tk.C

/-- 復元（U ↦ 1, M ↦ b）。 -/
def rsT : Tk → Sy | .M => b | _ => Sy.one

def f3R : Sy → Sy | Rb => b | x => x

theorem fX_NoC {W : List Tk} (h : NoC W) : fX W = W.map (fun a => if a = Tk.M then Rb else Sy.one) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    have ha := h a (List.mem_cons_self ..)
    rw [fX_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    cases a <;> simp_all [tX]

/-- 第 3 段: P_r の頭 b 1 b に達し、q3 が右へ印を b に戻し、最初の区切り c を 1 にして q1 に入る。 -/
theorem st3 (Q : List Sy) {W1 : List Tk} (h1 : NoC W1) (W2 : List Tk) :
    Reach1 (K' q2 (Q ++ [b, Sy.one, b]) (fX (W1 ++ Tk.C :: W2)))
      (K q1 (Q ++ [b, Sy.one, b] ++ W1.map rsT ++ [Sy.one, Sy.one]) (fX W2)) := by
  rw [show Q ++ [b, Sy.one, b] = (Q ++ [b, Sy.one]) ++ [b] by simp, K'_snoc,
    show Q ++ [b, Sy.one] = Q ++ [b] ++ [Sy.one] by simp]
  have s1' := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := Q ++ [b] ++ [Sy.one])
    (by simp) (fX (W1 ++ Tk.C :: W2))
  rw [K'_snoc] at s1'
  have s2 := sR (p := q3) (q := q3) (x := Sy.one) (y := Sy.one) (by decide) (Q ++ [b])
    (Rb :: fX (W1 ++ Tk.C :: W2))
  have s3 := sR (p := q3) (q := q3) (x := Rb) (y := b) (by decide) (Q ++ [b] ++ [Sy.one])
    (fX (W1 ++ Tk.C :: W2))
  have s4 := swR (q := q3) f3R (X := fX W1) (fun x hx => by
      rw [fX_NoC h1] at hx
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      split <;> decide)
    (Q ++ [b] ++ [Sy.one] ++ [b]) (Sy.one :: c :: fX W2)
  have s5 := sR (p := q3) (q := q3) (x := Sy.one) (y := Sy.one) (by decide)
    (Q ++ [b] ++ [Sy.one] ++ [b] ++ (fX W1).map f3R) (c :: fX W2)
  have s6 := sR (p := q3) (q := q1) (x := c) (y := Sy.one) (by decide)
    (Q ++ [b] ++ [Sy.one] ++ [b] ++ (fX W1).map f3R ++ [Sy.one]) (fX W2)
  have e : (fX W1).map f3R = W1.map rsT := by
    rw [fX_NoC h1, List.map_map]
    apply List.map_congr_left
    intro a ha
    have := h1 a ha
    cases a <;> simp_all [rsT, f3R]
  refine Reach1.of_step s1' ((Reach.step s2).trans ((Reach.step s3).trans ((Reach.of_eq ?_).trans
    (s4.trans ((Reach.step s5).trans ((Reach.step s6).trans (Reach.of_eq ?_)))))))
  · simp [tX]
  · rw [e]; simp

/-! ## 6. 1 サイクルと停止のサイクル -/

theorem sTok_append (a c' : List Nat) : sTok (a ++ c') = sTok a ++ sTok c' := by simp [sTok]
theorem sTok_cons (n : Nat) (ns : List Nat) : sTok (n :: ns) = blk n ++ sTok ns := by simp [sTok]

/-- 語の符号の後半（相 X、各数 ≥ 1）: 1^n c 1^{n'} c … に末尾の c を足すと sTok。 -/
theorem cells_sTok : ∀ (n : Nat) (ns : List Nat), 1 ≤ n → (∀ m ∈ ns, 1 ≤ m) →
    s1 n ++ ns.flatMap (fun m => c :: s1 m) ++ [c] = fX (sTok (n :: ns)) := by
  intro n ns
  induction ns generalizing n with
  | nil => intro hn _; simp [sTok, fX_blk hn]
  | cons m ns ih =>
    intro hn hm
    rw [sTok_cons, fX_append, fX_blk hn, ← ih m (hm m (by simp)) (fun x hx => hm x (by simp [hx]))]
    simp

theorem sTok_last {ns : List Nat} (h : ns ≠ []) : ∃ W0, sTok ns = W0 ++ [Tk.C] := by
  obtain ⟨ns0, x, rfl⟩ := List.eq_nil_or_concat ns |>.resolve_left h
  exact ⟨sTok ns0 ++ us (x - 1), by simp [sTok_append, sTok, blk]⟩

theorem NoC_us (n : Nat) : NoC (us n) := by
  intro a ha hC; subst hC; simp [List.mem_replicate] at ha
theorem NoC_append {V W : List Tk} (h1 : NoC V) (h2 : NoC W) : NoC (V ++ W) := by
  intro a ha; rcases List.mem_append.mp ha with h | h
  · exact h1 a h
  · exact h2 a h
theorem NoC_Ptok (gs : List Nat) : NoC (Ptok gs) := by
  intro a ha hC; subst hC; simp [Ptok, List.mem_flatMap, List.mem_replicate] at ha
theorem NoC_tch (ts : List Nat) : NoC (tch ts) := by
  intro a ha hC; subst hC; simp [tch, List.mem_flatMap, List.mem_replicate] at ha

theorem rsT_us (n : Nat) : (us n).map rsT = s1 n := by simp [List.map_replicate, rsT]
theorem rsT_Ptok (gs : List Nat) : (Ptok gs).map rsT = (gs.map grp).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    show ((M :: M :: us g) ++ Ptok gs).map rsT = _
    rw [List.map_append, ih]; simp [rsT, grp, List.map_replicate]
theorem rsT_tch (ts : List Nat) : (tch ts).map rsT = (flat ts).map pA := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [tch, List.flatMap_cons] at ih ⊢
    simp [ih, rsT, flat, chk, pA, List.map_replicate]

/-- 第 1 段と第 2 段の前半（P_r に入るまで）: 語 a_r a_s … の A_r を読み、右端の塊 N_r 個を消費する。 -/
theorem st12 (L : List Sy) (hL : L ≠ []) (t : Nat) (ts : List Nat) (k Ns : Nat) (hNs : 1 ≤ Ns)
    (restN : List Nat) (hrest : ∀ m ∈ restN, 1 ≤ m) :
    Reach1 (K q1 (L ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        (s1 (t :: ts).length ++ c :: (s1 Ns ++ restN.flatMap (fun m => c :: s1 m))))
      (K' q2 L (fX (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++ sTok (Ns :: restN) ++
        us (t :: ts).length))) := by
  obtain ⟨W0, hW0⟩ := sTok_last (ns := Ns :: restN) (by simp)
  have hc : s1 Ns ++ restN.flatMap (fun m => c :: s1 m) = fX (W0 ++ [Tk.U]) := by
    have := cells_sTok Ns restN hNs hrest
    rw [hW0] at this
    simp only [fX_append] at this
    have e : fX [Tk.C] = fX [Tk.U] ++ [c] := rfl
    rw [e, ← List.append_assoc] at this
    simpa using List.append_cancel_right this
  have h1 := st1 L t ts k (s1 Ns ++ restN.flatMap (fun m => c :: s1 m))
  rw [hc] at h1 ⊢
  have hL' : L ++ (flat (t :: ts).reverse).map pM ≠ [] := by simp [hL]
  have h2 := rsw (q := q4) (.inr rfl)
    (L ++ (flat (t :: ts).reverse).map pM ++ zs (k + (t :: ts).length + 1)) (W0 ++ [Tk.U]) []
  have h3 := sL0n (p := q4) (q := q2) (y := c) (by decide)
    (L := L ++ (flat (t :: ts).reverse).map pM ++ zs (k + (t :: ts).length + 1) ++ fY (W0 ++ [Tk.U]))
    (by simp [hL])
  have h4 := lsw (us (k + (t :: ts).length + 1) ++ W0 ++ [Tk.U]) hL' [c]
  have h5 := stage2M hL (t :: ts) (us (k + (t :: ts).length + 1) ++ sTok (Ns :: restN))
  refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.step h3).trans
    ((Reach.of_eq ?_).trans (h4.trans ((Reach.of_eq ?_).trans (h5.trans (Reach.of_eq ?_))))))))
  · simp [fY_us]
  · rw [hW0]; simp [tX]
  · simp

/-- P_r（テープの順）: b 1 b 1^{h0} (b b 1^{h})… b b 1^g。 -/
def Pr (h0 : Nat) (hs : List Nat) (g : Nat) : List Sy :=
  [b, Sy.one, b] ++ s1 h0 ++ (hs.map grp).flatten ++ grp g

/-- 1 サイクル（停止しない場合）。テープの左は P_{n+1} … P_{r+1}（Q）、P_r、P_{r−1} … P_0（塊の並び）、
    読み終えた記号の跡 1^k。右は A_r A_s … の符号。サイクル後、跡は 1^{k + N_r + N_s + 2} に伸び、
    右は A_r A_s を除いて、P_r が書く語（A_{len+g} = A_n、群の値、最後に 1^{h0}）を足したもの。 -/
theorem cycle (Q : List Sy) (h0 : Nat) (hs : List Nat) (hhs : ∀ m ∈ hs, 1 ≤ m) (g : Nat)
    (t : Nat) (ts : List Nat) (k Ns : Nat) (hNs : 1 ≤ Ns) (restN : List Nat)
    (hrest : ∀ m ∈ restN, 1 ≤ m) :
    Reach1 (K q1 (Q ++ Pr h0 hs g ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        (s1 (t :: ts).length ++ c :: (s1 Ns ++ restN.flatMap (fun m => c :: s1 m))))
      (K q1 (Q ++ Pr h0 hs g ++ (flat (t :: ts).reverse).map pA ++ s1 (k + (t :: ts).length + Ns + 2))
        (fX (sTok (restN ++ [(t :: ts).length + g] ++ hs.reverse) ++ us h0))) := by
  have h1 := st12 (Q ++ Pr h0 hs g) (by simp [Pr]) t ts k Ns hNs restN hrest
  have h6 := grpStep (L := Q ++ [b, Sy.one, b] ++ s1 h0 ++ (hs.map grp).flatten) (by simp) g
    (t :: ts).length (by simp only [List.length_cons]; omega)
    (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++ sTok (Ns :: restN))
  have h7 := grps (L := Q ++ [b, Sy.one, b] ++ s1 h0) (by simp) hs hhs
    (M :: M :: us g ++ (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++ sTok (Ns :: restN)) ++
      blk ((t :: ts).length + g))
  have h8 := zigsO (L := Q ++ [b, Sy.one, b]) (by simp) h0
    (Ptok hs ++ (M :: M :: us g ++ (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++
      sTok (Ns :: restN)) ++ blk ((t :: ts).length + g)) ++ sTok hs.reverse)
  have hW1 : NoC (us h0 ++ Ptok hs ++ [M, M] ++ us g ++ tch (t :: ts).reverse ++
      us (k + (t :: ts).length + 1) ++ us (Ns - 1)) := by
    refine NoC_append (NoC_append (NoC_append (NoC_append (NoC_append (NoC_append (NoC_us _)
      (NoC_Ptok _)) ?_) (NoC_us _)) (NoC_tch _)) (NoC_us _)) (NoC_us _)
    intro a ha; simp at ha; rw [ha]; decide
  have h9 := st3 Q hW1 (sTok restN ++ blk ((t :: ts).length + g) ++ sTok hs.reverse ++ us h0)
  refine h1.trans ((Reach.of_eq ?_).trans (h6.trans (h7.trans (h8.trans
    ((Reach.of_eq ?_).trans (h9.reach.trans (Reach.of_eq ?_)))))))
  · simp [Pr, grp]
  · congr 2
    simp [sTok_cons, blk]
    rw [← List.append_assoc, List.replicate_append_replicate]
  · have e1 : (us h0 ++ Ptok hs ++ [M, M] ++ us g ++ tch (t :: ts).reverse ++
        us (k + (t :: ts).length + 1) ++ us (Ns - 1)).map rsT ++ [Sy.one, Sy.one] =
        s1 h0 ++ (hs.map grp).flatten ++ grp g ++ (flat (t :: ts).reverse).map pA ++
          s1 (k + (t :: ts).length + Ns + 2) := by
      simp only [List.map_append, rsT_us, rsT_Ptok, rsT_tch]
      have e2 : ([M, M] : List Tk).map rsT ++ s1 g = grp g := rfl
      have e3 : s1 (k + (t :: ts).length + 1) ++ s1 (Ns - 1) ++ [Sy.one, Sy.one] =
          s1 (k + (t :: ts).length + Ns + 2) := by
        rw [show ([Sy.one, Sy.one] : List Sy) = List.replicate 2 Sy.one from rfl]
        simp only [s1, List.replicate_append_replicate]
        congr 1; omega
      rw [← e3, ← e2]; simp
    rw [List.append_assoc (Q ++ [b, Sy.one, b]), e1]
    simp [Pr, sTok_append, sTok]

/-- 停止記号 a_{n+1} のサイクル: P_n … P_0 のすべてに印をつけ、第 2 段ですべて消費した後、
    P_{n+1} = ←b b の b に達し、q3 が ←b を読んで停止する。 -/
theorem haltcyc (t : Nat) (ts : List Nat) (k Ns : Nat) (hNs : 1 ≤ Ns) (restN : List Nat)
    (hrest : ∀ m ∈ restN, 1 ≤ m) :
    Reach1 (K q1 ([Lb, b] ++ (flat (t :: ts).reverse).map pA ++ s1 k)
        (s1 (t :: ts).length ++ c :: (s1 Ns ++ restN.flatMap (fun m => c :: s1 m))))
      (K q3 [] (Lb :: Rb :: fX (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++
        sTok (Ns :: restN) ++ us (t :: ts).length))) := by
  have h1 := st12 [Lb, b] (by simp) t ts k Ns hNs restN hrest
  rw [show ([Lb, b] : List Sy) = [Lb] ++ [b] from rfl, K'_snoc] at h1
  have h2 := sLn (p := q2) (q := q3) (x := b) (y := Rb) (by decide) (L := [Lb]) (by simp)
    (fX (tch (t :: ts).reverse ++ us (k + (t :: ts).length + 1) ++ sTok (Ns :: restN) ++
      us (t :: ts).length))
  rw [show ([Lb] : List Sy) = [] ++ [Lb] from rfl, K'_snoc] at h2
  exact rtrans1 (Reach.of_eq (by simp)) (Reach1.trans h1 (Reach.step h2))

/-- 停止配置: q3 が ←b を読む（規則が無い）。 -/
theorem halted_q3 (X : List Sy) : Halted U (K q3 [] (Lb :: X)) := Tape.halted_of (by decide) [] X

end UTM.R46
