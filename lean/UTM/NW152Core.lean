/-
  Neary–Woods の小型万能チューリング機械 U_{15,2} の機械語レベルの補題。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126, §3.5, Table 16 (p. 121)。
  MCU 2007 版には無い（MCU 版は U_{18,2}）。Neary の博士論文（2008）の Table 6.2.14 と同一
  （2 つの PDF から語の座標で機械的に取り出して照合。`tools/nw_extract.py`）。

  記号 c（空白）・b、状態 u1..u15。規則の無い組は (u10, b) だけ。

  テープは記号の対（位置 0 から 2 個ずつ）で読む。対の 2 番目の記号を並べたリスト s に対し、
  印の無い対の列 `unm s`（c y）と印のある対の列 `mrk s`（b y）を使う。
  * サイクル 1（索引）: u1/u2/u3 が右へ進み ccb を cbc に（語の記号の対 cb を読んで bc に）、
    u4/u5/u6 が左へ戻りながら cc の対を bc に変え、最初の cb の対を bb にして u1 に戻る。
  * 語の記号を読み終えると u1 が右端まで進み cb を印字、u7 で左へ。
  * サイクル 2（印字）: u7/u8 が左へ進み最初の cc（規則の符号の cc の対）を bc にし、u9 が左を見る:
    ccc なら右端へ cb（u1/u2）、ccbcc なら右端の最初の c を b（u12/u13）、bcbcc ならサイクル 3。
  * サイクル 3（復元）: u14/u15 が右へ進み bb を cb、bc を cc に戻し、次の記号の c で u3・u5 が
    語の記号の区切り bb を新しい G = bc にして u1 に戻る。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.Tape

namespace UTM.NW152

open URTM URTM.KState URTM.CTSH.Sim UTM.Tape

/-! ## 0. 機械 -/

inductive Sy where
  | c
  | b
  deriving DecidableEq, Repr

inductive St where
  | u1 | u2 | u3 | u4 | u5 | u6 | u7 | u8 | u9 | u10 | u11 | u12 | u13 | u14 | u15
  deriving DecidableEq, Repr

open Sy St

abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- U_{15,2} の表（Neary–Woods 2009, Table 16）。29 本。(u10, b) は未定義。 -/
def U152 : Machine St Empty Sy :=
  [ R u1 c c .R u2,  R u1 b b .R u1,
    R u2 c b .R u3,  R u2 b b .R u1,
    R u3 c c .L u7,  R u3 b c .L u5,
    R u4 c c .L u6,  R u4 b b .L u5,
    R u5 c b .R u1,  R u5 b b .L u4,
    R u6 c b .L u4,  R u6 b b .L u4,
    R u7 c c .L u8,  R u7 b b .L u7,
    R u8 c b .L u9,  R u8 b b .L u7,
    R u9 c c .R u1,  R u9 b b .L u10,
    R u10 c b .L u11,
    R u11 c c .R u12, R u11 b b .R u14,
    R u12 c c .R u13, R u12 b b .R u12,
    R u13 c c .L u2,  R u13 b b .R u12,
    R u14 c c .L u3,  R u14 b c .R u15,
    R u15 c c .R u14, R u15 b b .R u14 ]

theorem U152_length : U152.length = 29 := rfl

theorem U152_det : Deterministic U152 := by decide

abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.c q L R
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.c q L R
theorem K'_snoc' (q : St) (L R : List Sy) (z : Sy) : K' q (L ++ [z]) R = K q L (z :: R) :=
  Tape.K'_snoc q L R z
abbrev Reach := URTM.CTSH.Sim.Reach U152
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U152

/-! ## 1. 対の列と「cc を含まない」 -/

abbrev rb (n : Nat) : List Sy := List.replicate n b
abbrev rc (n : Nat) : List Sy := List.replicate n c

/-- 印の無い対の列 c y₁ c y₂ …。 -/
def unm (s : List Sy) : List Sy := s.flatMap (fun y => [c, y])
/-- 印のある対の列 b y₁ b y₂ …。 -/
def mrk (s : List Sy) : List Sy := s.flatMap (fun y => [b, y])

@[simp] theorem unm_nil : unm [] = [] := rfl
@[simp] theorem mrk_nil : mrk [] = [] := rfl
@[simp] theorem unm_cons (y : Sy) (s : List Sy) : unm (y :: s) = c :: y :: unm s := rfl
@[simp] theorem mrk_cons (y : Sy) (s : List Sy) : mrk (y :: s) = b :: y :: mrk s := rfl
theorem unm_append (s t : List Sy) : unm (s ++ t) = unm s ++ unm t := by simp [unm]
theorem mrk_append (s t : List Sy) : mrk (s ++ t) = mrk s ++ mrk t := by simp [mrk]

theorem rc_succ' (n : Nat) : rc (n + 1) = rc n ++ [c] := List.replicate_succ'
theorem rb_succ' (n : Nat) : rb (n + 1) = rb n ++ [b] := List.replicate_succ'
theorem rc_add (n m : Nat) : rc (n + m) = rc n ++ rc m := List.replicate_append_replicate.symm
theorem rb_add (n m : Nat) : rb (n + m) = rb n ++ rb m := List.replicate_append_replicate.symm

/-- (b c)^n b = b (c b)^n。 -/
theorem mrk_rc_b : ∀ n, mrk (rc n) ++ [b] = [b] ++ unm (rb n)
  | 0 => rfl
  | n + 1 => by
    rw [show rc (n + 1) = c :: rc n from rfl, show rb (n + 1) = b :: rb n from rfl, mrk_cons, unm_cons,
      List.cons_append, List.cons_append, mrk_rc_b n]
    rfl

theorem mrk_rc_b' (n : Nat) (T : List Sy) : mrk (rc n) ++ b :: T = b :: (unm (rb n) ++ T) := by
  have := congrArg (· ++ T) (mrk_rc_b n)
  simpa using this

/-- 末尾で場合分け。 -/
theorem snoc_cases {α : Type} (l : List α) : l = [] ∨ ∃ l' x, l = l' ++ [x] := by
  rcases List.eq_nil_or_concat l with h | ⟨l', x, h⟩
  · exact .inl h
  · exact .inr ⟨l', x, by rw [h, List.concat_eq_append]⟩

/-- cc を含まない。 -/
def NC : List Sy → Prop
  | [] => True
  | x :: l => (x = c → l.head? ≠ some c) ∧ NC l

theorem NC_cons_b (l : List Sy) : NC (b :: l) ↔ NC l := by simp [NC]

theorem NC_append : ∀ {A B : List Sy}, NC A → NC B → (A.getLast? = some c → B.head? ≠ some c) →
    NC (A ++ B)
  | [], _, _, hB, _ => hB
  | [x], B, hA, hB, hj => ⟨fun hx => hj (by simp [hx]), hB⟩
  | x :: y :: A, B, hA, hB, hj => ⟨fun hx => by simpa using hA.1 hx, NC_append (A := y :: A) hA.2 hB
      (fun h => hj (by simpa using h))⟩

theorem NC_left : ∀ {A B : List Sy}, NC (A ++ B) → NC A
  | [], _, _ => trivial
  | [x], B, h => ⟨fun _ => by simp, trivial⟩
  | x :: y :: A, B, h => ⟨fun hx => by simpa using h.1 hx, NC_left (A := y :: A) h.2⟩

theorem NC_right : ∀ {A B : List Sy}, NC (A ++ B) → NC B
  | [], _, h => h
  | _ :: A, B, h => NC_right (A := A) h.2

theorem NC_mrk : ∀ s, NC (mrk s)
  | [] => trivial
  | y :: s => ⟨by simp, ⟨fun hy => by cases s <;> simp, NC_mrk s⟩⟩

theorem NC_rb (n : Nat) : NC (rb n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨by simp, ih⟩

theorem NC_unm_rb (n : Nat) : NC (unm (rb n)) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => by simp, ⟨by simp, ih⟩⟩

/-! ## 2. 掃引 -/

/-- 右への掃引（状態 p1・p2 の組、cc を含まず c で終わらない語）。 -/
theorem rscan {p1 p2 : St} (h1 : R p1 b b .R p1 ∈ U152) (h2 : R p1 c c .R p2 ∈ U152)
    (h3 : R p2 b b .R p1 ∈ U152) : ∀ (n : Nat) (W : List Sy), W.length ≤ n → NC W →
    W.getLast? ≠ some c → ∀ L Rt, Reach (K p1 L (W ++ Rt)) (K p1 (L ++ W) Rt) := by
  intro n
  induction n with
  | zero =>
    intro W hn _ _ L Rt
    have : W = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simpa using Reach.refl _
  | succ n ih =>
    intro W hn hW hl L Rt
    match W, hn, hW, hl with
    | [], _, _, _ => simpa using Reach.refl _
    | b :: W', hn, hW, hl =>
      have s1 := sR (bk := Sy.c) (M := U152) h1 L (W' ++ Rt)
      have s2 := ih W' (by simp at hn; omega) hW.2
        (by cases W' with | nil => simp | cons _ _ => simpa using hl) (L ++ [b]) Rt
      exact (Reach.step s1).trans (s2.trans (Reach.of_eq (by simp)))
    | [c], _, _, hl => simp at hl
    | c :: c :: _, _, hW, _ => exact absurd rfl (hW.1 rfl)
    | c :: b :: W', hn, hW, hl =>
      have s1 := sR (bk := Sy.c) (M := U152) h2 L (b :: W' ++ Rt)
      have s2 := sR (bk := Sy.c) (M := U152) h3 (L ++ [c]) (W' ++ Rt)
      have s3 := ih W' (by simp at hn; omega) hW.2.2
        (by cases W' with | nil => simp | cons _ _ => simpa using hl) (L ++ [c] ++ [b]) Rt
      exact (Reach.step s1).trans ((Reach.step s2).trans (s3.trans (Reach.of_eq (by simp))))

theorem rscan' {p1 p2 : St} (h1 : R p1 b b .R p1 ∈ U152) (h2 : R p1 c c .R p2 ∈ U152)
    (h3 : R p2 b b .R p1 ∈ U152) {W : List Sy} (hW : NC W) (hl : W.getLast? ≠ some c) (L Rt : List Sy) :
    Reach (K p1 L (W ++ Rt)) (K p1 (L ++ W) Rt) :=
  rscan h1 h2 h3 W.length W (Nat.le_refl _) hW hl L Rt

/-- u7/u8 の左への掃引（cc を含まず c で始まらない語）。 -/
theorem lscan : ∀ (n : Nat) (Z : List Sy), Z.length ≤ n → NC Z → Z.head? ≠ some c →
    ∀ (L : List Sy), L ≠ [] → ∀ Rt, Reach (K' u7 (L ++ Z) Rt) (K' u7 L (Z ++ Rt)) := by
  intro n
  induction n with
  | zero =>
    intro Z hn _ _ L _ Rt
    have : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simpa using Reach.refl _
  | succ n ih =>
    intro Z hn hZ hh L hL Rt
    rcases snoc_cases Z with rfl | ⟨Z', y, rfl⟩
    · simpa using Reach.refl _
    · cases y with
      | b =>
        have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u7) (x := b) (y := b) (by decide)
          (A := L ++ Z') (by simp [hL]) Rt
        have s2 := ih Z' (by simp at hn; omega) (NC_left hZ)
          (by cases Z' with | nil => simp | cons _ _ => simpa using hh) L hL (b :: Rt)
        refine (Reach.of_eq (by simp)).trans ((Reach.step s1).trans (s2.trans (Reach.of_eq (by simp))))
      | c =>
        rcases snoc_cases Z' with rfl | ⟨Z'', y', rfl⟩
        · simp at hh
        · have hy' : y' = b := by
            cases y' with
            | b => rfl
            | c =>
              have := NC_right (A := Z'') (B := [c, c]) (by simpa using hZ)
              exact absurd rfl (this.1 rfl)
          subst hy'
          have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u8) (x := c) (y := c) (by decide)
            (A := L ++ Z'' ++ [b]) (by simp) Rt
          have s2 := sL'n (bk := Sy.c) (M := U152) (p := u8) (q := u7) (x := b) (y := b) (by decide)
            (A := L ++ Z'') (by simp [hL]) (c :: Rt)
          have hZ'' : NC Z'' := NC_left (A := Z'') (B := [b, c]) (by simpa using hZ)
          have s3 := ih Z'' (by simp at hn; omega) hZ''
            (by cases Z'' with | nil => simp | cons _ _ => simpa using hh) L hL (b :: c :: Rt)
          refine (Reach.of_eq (by simp)).trans ((Reach.step s1).trans ((Reach.step s2).trans
            (s3.trans (Reach.of_eq (by simp)))))

theorem lscan' {Z : List Sy} (hZ : NC Z) (hh : Z.head? ≠ some c) {L : List Sy} (hL : L ≠ [])
    (Rt : List Sy) : Reach (K' u7 (L ++ Z) Rt) (K' u7 L (Z ++ Rt)) :=
  lscan Z.length Z (Nat.le_refl _) hZ hh L hL Rt

/-! ## 3. サイクル 1（索引） -/

/-- 群: 対 cb の後に cc の対が r 個（2 番目の記号の並び b c^r）。 -/
def gs1 (r : Nat) : List Sy := b :: rc r

/-- 群の並びの 2 番目の記号の並び。 -/
def secs (gs : List Nat) : List Sy := gs.flatMap gs1

theorem secs_nil : secs [] = [] := rfl
theorem secs_cons (r : Nat) (gs : List Nat) : secs (r :: gs) = gs1 r ++ secs gs := by simp [secs]
theorem secs_append (gs hs : List Nat) : secs (gs ++ hs) = secs gs ++ secs hs := by simp [secs]

/-- サイクル 1 の途中: 左の領域 X ++ mrk Y（Y に印）、語の左端の記号の対 cb を k 個読んだ（bc）。
    ヘッドは最後に読んだ対（または G）の c の上（u1）。 -/
def Acfg (X Y : List Sy) (k j : Nat) (rest : List Sy) : Cfg St Empty Sy :=
  K u1 (X ++ mrk Y ++ [b] ++ unm (rb k)) (c :: (unm (rb j) ++ rest))

/-- u4 が印のある対を左へ通り過ぎる。 -/
theorem pass_mrk : ∀ (M : List Sy) {L : List Sy}, L ≠ [] → ∀ (Rt : List Sy),
    Reach (K' u4 (L ++ mrk M) Rt) (K' u4 L (mrk M ++ Rt))
  | [], L, _, Rt => by simpa using Reach.refl _
  | y :: M, L, hL, Rt => by
    have ih := pass_mrk M (L := L ++ [b, y]) (by simp) Rt
    have s12 : Reach (K' u4 (L ++ [b, y]) (mrk M ++ Rt)) (K' u4 L (b :: y :: (mrk M ++ Rt))) := by
      cases y with
      | c =>
        have s1 := sL'n (bk := Sy.c) (M := U152) (p := u4) (q := u6) (x := c) (y := c) (by decide)
          (A := L ++ [b]) (by simp) (mrk M ++ Rt)
        have s2 := sL'n (bk := Sy.c) (M := U152) (p := u6) (q := u4) (x := b) (y := b) (by decide)
          (A := L) hL (c :: (mrk M ++ Rt))
        exact (Reach.of_eq (by simp)).trans ((Reach.step s1).trans (Reach.step s2))
      | b =>
        have s1 := sL'n (bk := Sy.c) (M := U152) (p := u4) (q := u5) (x := b) (y := b) (by decide)
          (A := L ++ [b]) (by simp) (mrk M ++ Rt)
        have s2 := sL'n (bk := Sy.c) (M := U152) (p := u5) (q := u4) (x := b) (y := b) (by decide)
          (A := L) hL (b :: (mrk M ++ Rt))
        exact (Reach.of_eq (by simp)).trans ((Reach.step s1).trans (Reach.step s2))
    refine (Reach.of_eq (by simp)).trans (ih.trans (s12.trans (Reach.of_eq (by simp))))

/-- u4 が cc の対を bc にしながら左へ通り過ぎる。 -/
theorem pass_cc {L : List Sy} (hL : L ≠ []) : ∀ (r : Nat) (Rt : List Sy),
    Reach (K' u4 (L ++ unm (rc r)) Rt) (K' u4 L (mrk (rc r) ++ Rt))
  | 0, Rt => by simpa using Reach.refl _
  | r + 1, Rt => by
    rw [rc_succ', unm_append]
    have s1 := sL'n (bk := Sy.c) (M := U152) (p := u4) (q := u6) (x := c) (y := c) (by decide)
      (A := L ++ unm (rc r) ++ [c]) (by simp) Rt
    have s2 := sL'n (bk := Sy.c) (M := U152) (p := u6) (q := u4) (x := c) (y := b) (by decide)
      (A := L ++ unm (rc r)) (by simp [hL]) (c :: Rt)
    refine (Reach.of_eq (by simp [unm])).trans ((Reach.step s1).trans ((Reach.step s2).trans
      ((pass_cc hL r (b :: c :: Rt)).trans (Reach.of_eq ?_))))
    rw [mrk_append]; simp [mrk]

theorem u1_b : R u1 b b .R u1 ∈ U152 := by decide
theorem u1_c : R u1 c c .R u2 ∈ U152 := by decide
theorem u2_b : R u2 b b .R u1 ∈ U152 := by decide
theorem u12_b : R u12 b b .R u12 ∈ U152 := by decide
theorem u12_c : R u12 c c .R u13 ∈ U152 := by decide
theorem u13_b : R u13 b b .R u12 ∈ U152 := by decide

theorem NC_bmb (s : List Sy) : NC (b :: mrk s ++ [b]) := by
  refine ⟨by simp, NC_append (NC_mrk s) (by exact ⟨by simp, trivial⟩) ?_⟩
  intro _; simp

theorem last_bmb (s : List Sy) : (b :: mrk s ++ [b]).getLast? ≠ some c := by
  rw [show b :: mrk s ++ [b] = (b :: mrk s) ++ [b] from rfl, List.getLast?_concat]; simp

/-- 1 群ぶんの索引。 -/
theorem G1 (X : List Sy) (r : Nat) (Y : List Sy) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (X ++ unm (gs1 r)) Y k (j + 1) rest) (Acfg X (gs1 r ++ Y) (k + 1) j rest) := by
  simp only [Acfg, gs1]
  rw [show unm (rb (j + 1)) ++ rest = c :: b :: (unm (rb j) ++ rest) by simp [List.replicate_succ]]
  have s1 := sR (bk := Sy.c) (M := U152) u1_c
    (X ++ unm (b :: rc r) ++ mrk Y ++ [b] ++ unm (rb k)) (c :: b :: (unm (rb j) ++ rest))
  have s2 := sR (bk := Sy.c) (M := U152) (p := u2) (q := u3) (x := c) (y := b) (by decide)
    (X ++ unm (b :: rc r) ++ mrk Y ++ [b] ++ unm (rb k) ++ [c]) (b :: (unm (rb j) ++ rest))
  have s3 := sLn (bk := Sy.c) (M := U152) (p := u3) (q := u5) (x := b) (y := c) (by decide)
    (L := X ++ unm (b :: rc r) ++ mrk Y ++ [b] ++ unm (rb k) ++ [c] ++ [b]) (by simp)
    (unm (rb j) ++ rest)
  have s4 := sL'n (bk := Sy.c) (M := U152) (p := u5) (q := u4) (x := b) (y := b) (by decide)
    (A := X ++ unm (b :: rc r) ++ mrk Y ++ [b] ++ unm (rb k) ++ [c]) (by simp)
    (c :: (unm (rb j) ++ rest))
  -- u4 が読んだ対・G・印のある対・cc の対を通り、cb の対を bb にする
  have e1 : X ++ unm (b :: rc r) ++ mrk Y ++ [b] ++ unm (rb k) ++ [c] =
      (X ++ [c, b]) ++ unm (rc r) ++ mrk (Y ++ rc (k + 1)) := by
    have := mrk_rc_b k
    rw [mrk_append]
    simp only [unm_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [rc_succ', mrk_append]
    have h2 : [b] ++ unm (rb k) ++ [c] = mrk (rc k) ++ mrk [c] := by
      rw [← this]; simp [mrk]
    simp only [List.append_assoc] at h2 ⊢
    rw [List.singleton_append] at h2
    rw [h2]
  have s5 := pass_mrk (Y ++ rc (k + 1)) (L := X ++ [c, b] ++ unm (rc r)) (by simp)
    (b :: c :: (unm (rb j) ++ rest))
  have s6 := pass_cc (L := X ++ [c, b]) (by simp) r (mrk (Y ++ rc (k + 1)) ++ b :: c :: (unm (rb j) ++ rest))
  have s7 := sL'n (bk := Sy.c) (M := U152) (p := u4) (q := u5) (x := b) (y := b) (by decide)
    (A := X ++ [c]) (by simp) (mrk (rc r) ++ (mrk (Y ++ rc (k + 1)) ++ b :: c :: (unm (rb j) ++ rest)))
  have s8 := sR' (bk := Sy.c) (M := U152) (p := u5) (q := u1) (x := c) (y := b) (by decide) X
    (b :: (mrk (rc r) ++ (mrk (Y ++ rc (k + 1)) ++ b :: c :: (unm (rb j) ++ rest))))
  have hW : NC (b :: mrk (rc r ++ Y ++ rc (k + 1)) ++ [b]) := NC_bmb _
  have s9 := rscan' u1_b u1_c u2_b hW (last_bmb _) (X ++ [b]) (c :: (unm (rb j) ++ rest))
  refine Reach1.of_step s1 ((Reach.step s2).trans ((Reach.step s3).trans ((Reach.step s4).trans
    ((Reach.of_eq ?_).trans (s5.trans (s6.trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s7).trans ((Reach.step s8).trans ((Reach.of_eq ?_).trans
    (s9.trans (Reach.of_eq ?_))))))))))))
  · rw [e1]
  · simp [mrk_append]
  · congr 1
    rw [mrk_append, mrk_append]
    have := mrk_rc_b (k + 1)
    simp only [List.append_assoc, gs1, mrk_cons, List.cons_append, List.nil_append] at this ⊢
    rw [this, mrk_append]; simp

/-- 群の並び gs をまとめて索引する。 -/
theorem C1 (rest : List Sy) : ∀ (gs : List Nat) (X Y : List Sy) (k j : Nat),
    Reach (Acfg (X ++ unm (secs gs)) Y k (j + gs.length) rest)
      (Acfg X (secs gs ++ Y) (k + gs.length) j rest)
  | [], X, Y, k, j => by simpa [secs_nil] using Reach.refl _
  | r :: gs, X, Y, k, j => by
    have h1 := C1 rest gs (X ++ unm (gs1 r)) Y k (j + 1)
    have h2 := G1 X r (secs gs ++ Y) (k + gs.length) j rest
    rw [secs_cons, unm_append, ← List.append_assoc]
    rw [show j + (r :: gs).length = j + 1 + gs.length by simp; omega]
    refine h1.trans (h2.reach.trans (Reach.of_eq ?_))
    simp only [Acfg, List.length_cons, List.append_assoc, Nat.add_assoc]

/-- サイクル 1 の終わり: 区切りの bb を越えて右端まで進み cb を印字し、u7 に入る。 -/
theorem end1 (X Y : List Sy) (n : Nat) {R' : List Sy} (hR : NC (b :: R'))
    (hl : (b :: R').getLast? ≠ some c) :
    Reach1 (Acfg X Y n 0 ([b, b] ++ R'))
      (K' u7 (X ++ mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]) []) := by
  simp only [Acfg, List.replicate_zero, unm_nil, List.nil_append]
  have s1 := sR (bk := Sy.c) (M := U152) u1_c (X ++ mrk Y ++ [b] ++ unm (rb n)) (b :: b :: R')
  have s2 := sR (bk := Sy.c) (M := U152) u2_b (X ++ mrk Y ++ [b] ++ unm (rb n) ++ [c]) (b :: R')
  have s3 := rscan' u1_b u1_c u2_b hR hl (X ++ mrk Y ++ [b] ++ unm (rb n) ++ [c] ++ [b]) []
  have s4 := sR0 (bk := Sy.c) (M := U152) u1_c (X ++ mrk Y ++ [b] ++ unm (rb n) ++ [c] ++ [b] ++ (b :: R'))
  have s5 := sR0 (bk := Sy.c) (M := U152) (p := u2) (q := u3) (y := b) (by decide)
    (X ++ mrk Y ++ [b] ++ unm (rb n) ++ [c] ++ [b] ++ (b :: R') ++ [c])
  have s6 := sL0n (bk := Sy.c) (M := U152) (p := u3) (q := u7) (y := c) (by decide)
    (L := X ++ mrk Y ++ [b] ++ unm (rb n) ++ [c] ++ [b] ++ (b :: R') ++ [c] ++ [b]) (by simp)
  simp only [List.append_nil] at s3
  refine Reach1.of_step s1 ((Reach.step s2).trans (s3.trans ((Reach.step s4).trans
    ((Reach.step s5).trans ((Reach.step s6).trans (Reach.of_eq ?_))))))
  rw [show ([c] : List Sy) = [] ++ [c] from rfl, K'_trail]
  congr 1
  rw [rc_succ', mrk_append]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, mrk_cons,
    mrk_nil]
  rw [mrk_rc_b']

theorem NC_mrk_b (A : List Sy) : NC (mrk A ++ [b]) :=
  NC_append (NC_mrk A) ⟨by simp, trivial⟩ (fun _ => by simp)

theorem Z0_NC (Y : List Sy) (n : Nat) {R' : List Sy} (hR : NC (b :: R'))
    (hl : (b :: R').getLast? ≠ some c) :
    NC (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]) := by
  have e : mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b] =
      (mrk (Y ++ rc (n + 1)) ++ [b]) ++ ((b :: R') ++ [c, b]) := by simp [mrk_append]
  rw [e]
  refine NC_append (NC_mrk_b _) (NC_append hR ⟨fun _ => by simp, ⟨by simp, trivial⟩⟩ ?_) ?_
  · intro h; exact absurd h hl
  · intro h; simp at h

/-- 停止: 索引が H の cb まで使い切ると、u7 が H の cc を見つけ、u9・u10 が H の bb を読んで止まる。 -/
theorem halt1 (Y : List Sy) (n : Nat) {R' : List Sy} (hR : NC (b :: R'))
    (hl : (b :: R').getLast? ≠ some c) :
    Reach1 (Acfg [b, b, c, c] Y n 0 ([b, b] ++ R'))
      (K u10 [] (b :: b :: b :: c :: (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]))) := by
  have h1 := end1 [b, b, c, c] Y n hR hl
  have hZ := Z0_NC Y n hR hl
  have h2 := lscan' hZ (by cases Y <;> simp [mrk, List.replicate_succ]) (L := [b, b, c, c]) (by simp) []
  have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u8) (x := c) (y := c) (by decide)
    (A := [b, b, c]) (by simp) (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b])
  have s2 := sL'n (bk := Sy.c) (M := U152) (p := u8) (q := u9) (x := c) (y := b) (by decide)
    (A := [b, b]) (by simp) (c :: (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]))
  have s3 := sL'n (bk := Sy.c) (M := U152) (p := u9) (q := u10) (x := b) (y := b) (by decide)
    (A := [b]) (by simp) (b :: c :: (mrk Y ++ mrk (rc (n + 1)) ++ [b, b] ++ R' ++ [c, b]))
  refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s1).trans ((Reach.of_eq (by simp)).trans ((Reach.step s2).trans
    ((Reach.of_eq (by simp)).trans ((Reach.step s3).trans (Reach.of_eq ?_)))))))))
  simp [Tape.K']

theorem halted_u10 (L : List Sy) (R : List Sy) : Halted U152 (K u10 L (b :: R)) :=
  halted_of (by decide) L R

/-! ## 4. サイクル 2（印字） -/

/-- 右の領域の条件: cc を含まず、b で始まり b で終わる。 -/
def Good (Z : List Sy) : Prop := NC Z ∧ Z.head? = some b ∧ Z.getLast? = some b

theorem Good_hd {Z : List Sy} (h : Good Z) : Z.head? ≠ some c := by rw [h.2.1]; simp
theorem Good_last {Z : List Sy} (h : Good Z) : Z.getLast? ≠ some c := by rw [h.2.2]; simp
theorem Good_ne {Z : List Sy} (h : Good Z) : Z ≠ [] := by rintro rfl; simp [Good] at h

/-- 印字 A（ccc）: 規則の符号の cc の対の左の対が c で終わるとき、その対を bc にして右端へ cb。 -/
theorem pA (L s : List Sy) {Z : List Sy} (hZ : Good Z) :
    Reach (K' u7 (L ++ unm (s ++ [c, c]) ++ Z) [])
      (K' u7 (L ++ unm (s ++ [c]) ++ mrk [c] ++ Z ++ unm [b]) []) := by
  have e : L ++ unm (s ++ [c, c]) = (L ++ unm s ++ [c, c, c]) ++ [c] := by simp [unm_append]
  have h1 := lscan' hZ.1 (Good_hd hZ) (L := L ++ unm (s ++ [c, c])) (by simp [unm_append]) []
  rw [e] at h1
  have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u8) (x := c) (y := c) (by decide)
    (A := L ++ unm s ++ [c, c, c]) (by simp) (Z ++ [])
  have s2 := sL'n (bk := Sy.c) (M := U152) (p := u8) (q := u9) (x := c) (y := b) (by decide)
    (A := L ++ unm s ++ [c, c]) (by simp) (c :: (Z ++ []))
  have s3 := sR' (bk := Sy.c) (M := U152) (p := u9) (q := u1) (x := c) (y := c) (by decide)
    (L ++ unm s ++ [c]) (b :: c :: (Z ++ []))
  have hW : NC (b :: c :: Z) := ⟨by simp, ⟨fun _ => Good_hd hZ, hZ.1⟩⟩
  have hl : (b :: c :: Z).getLast? ≠ some c := by
    have := List.getLast?_append (l := [b, c]) (l' := Z)
    simp only [List.cons_append, List.nil_append] at this
    rw [this, hZ.2.2]; simp
  have s4 := rscan' u1_b u1_c u2_b hW hl (L ++ unm s ++ [c] ++ [c]) []
  have s5 := sR0 (bk := Sy.c) (M := U152) u1_c (L ++ unm s ++ [c] ++ [c] ++ (b :: c :: Z))
  have s6 := sR0 (bk := Sy.c) (M := U152) (p := u2) (q := u3) (y := b) (by decide)
    (L ++ unm s ++ [c] ++ [c] ++ (b :: c :: Z) ++ [c])
  have s7 := sL0n (bk := Sy.c) (M := U152) (p := u3) (q := u7) (y := c) (by decide)
    (L := L ++ unm s ++ [c] ++ [c] ++ (b :: c :: Z) ++ [c] ++ [b]) (by simp)
  simp only [List.append_nil] at h1 s1 s2 s3 s4
  refine (Reach.of_eq (by simp [unm_append])).trans (h1.trans ((Reach.of_eq (by simp)).trans ((Reach.step s1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s2).trans ((Reach.of_eq (by simp)).trans ((Reach.step s3).trans ((Reach.of_eq (by simp)).trans
    (s4.trans ((Reach.step s5).trans ((Reach.step s6).trans ((Reach.step s7).trans
    (Reach.of_eq ?_)))))))))))))
  rw [show ([c] : List Sy) = [] ++ [c] from rfl, K'_trail]
  simp [unm_append]

/-- 印字 B1（ccbcc）: 規則の符号の cc の対の左が cb、さらに左が c で終わる対のとき、
    cb を bb、cc を bc にして右端の最初の空白を b にする。 -/
theorem pB1 (L s : List Sy) {Z : List Sy} (hZ : Good Z) :
    Reach (K' u7 (L ++ unm (s ++ [c, b, c]) ++ Z) [])
      (K' u7 (L ++ unm (s ++ [c]) ++ mrk [b, c] ++ Z ++ [b]) []) := by
  have e : L ++ unm (s ++ [c, b, c]) = (L ++ unm s ++ [c, c, c, b, c]) ++ [c] := by simp [unm_append]
  have h1 := lscan' hZ.1 (Good_hd hZ) (L := L ++ unm (s ++ [c, b, c])) (by simp [unm_append]) []
  rw [e] at h1
  have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u8) (x := c) (y := c) (by decide)
    (A := L ++ unm s ++ [c, c, c, b, c]) (by simp) (Z ++ [])
  have s2 := sL'n (bk := Sy.c) (M := U152) (p := u8) (q := u9) (x := c) (y := b) (by decide)
    (A := L ++ unm s ++ [c, c, c, b]) (by simp) (c :: (Z ++ []))
  have s3 := sL'n (bk := Sy.c) (M := U152) (p := u9) (q := u10) (x := b) (y := b) (by decide)
    (A := L ++ unm s ++ [c, c, c]) (by simp) (b :: c :: (Z ++ []))
  have s4 := sL'n (bk := Sy.c) (M := U152) (p := u10) (q := u11) (x := c) (y := b) (by decide)
    (A := L ++ unm s ++ [c, c]) (by simp) (b :: b :: c :: (Z ++ []))
  have s5 := sR' (bk := Sy.c) (M := U152) (p := u11) (q := u12) (x := c) (y := c) (by decide)
    (L ++ unm s ++ [c]) (b :: b :: b :: c :: (Z ++ []))
  have hW : NC ([b, b, b, c] ++ Z) := NC_append (by exact ⟨by simp, ⟨by simp, ⟨by simp, ⟨fun _ => by simp, trivial⟩⟩⟩⟩)
    hZ.1 (fun _ => Good_hd hZ)
  have hl : ([b, b, b, c] ++ Z).getLast? ≠ some c := by
    rw [List.getLast?_append, hZ.2.2]; simp
  have s6 := rscan' u12_b u12_c u13_b hW hl (L ++ unm s ++ [c] ++ [c]) []
  have s7 := sR0 (bk := Sy.c) (M := U152) u12_c (L ++ unm s ++ [c] ++ [c] ++ ([b, b, b, c] ++ Z))
  have s8 := sL0n (bk := Sy.c) (M := U152) (p := u13) (q := u2) (y := c) (by decide)
    (L := L ++ unm s ++ [c] ++ [c] ++ ([b, b, b, c] ++ Z) ++ [c]) (by simp)
  have s9 := sR' (bk := Sy.c) (M := U152) (p := u2) (q := u3) (x := c) (y := b) (by decide)
    (L ++ unm s ++ [c] ++ [c] ++ ([b, b, b, c] ++ Z)) [c]
  have s10 := sL0n (bk := Sy.c) (M := U152) (p := u3) (q := u7) (y := c) (by decide)
    (L := L ++ unm s ++ [c] ++ [c] ++ ([b, b, b, c] ++ Z) ++ [b]) (by simp)
  simp only [List.append_nil] at h1 s1 s2 s3 s4 s5 s6
  refine (Reach.of_eq (by simp [unm_append])).trans <| h1.trans ((Reach.of_eq (by simp)).trans ((Reach.step s1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s2).trans ((Reach.of_eq (by simp)).trans ((Reach.step s3).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s4).trans ((Reach.of_eq (by simp)).trans ((Reach.step s5).trans ((Reach.of_eq (by simp)).trans
    (s6.trans ((Reach.step s7).trans ((Reach.step s8).trans ((Reach.of_eq ?_).trans
    ((Reach.step s9).trans ((Reach.of_eq ?_).trans ((Reach.step s10).trans (Reach.of_eq ?_)))))))))))))))))))
  · rfl
  · rw [show ([c] : List Sy) = [] ++ [c] from rfl, Tape.K_trail]
  · rw [show ([c] : List Sy) = [] ++ [c] from rfl, K'_trail]
    simp [unm_append]

/-- サイクル 3 の始まり B2（bcbcc）: 規則の符号の cc の対の左が cb、さらに左が b で終わる対のとき、
    cb を bb、cc を bc にして u14 で右へ。 -/
theorem pB2 (L s : List Sy) {Z : List Sy} (hZ : Good Z) :
    Reach (K' u7 (L ++ unm (s ++ [b, b, c]) ++ Z) [])
      (K u14 (L ++ unm (s ++ [b])) (mrk [b, c] ++ Z)) := by
  have e : L ++ unm (s ++ [b, b, c]) = (L ++ unm s ++ [c, b, c, b, c]) ++ [c] := by simp [unm_append]
  have h1 := lscan' hZ.1 (Good_hd hZ) (L := L ++ unm (s ++ [b, b, c])) (by simp [unm_append]) []
  rw [e] at h1
  have s1 := sL'n (bk := Sy.c) (M := U152) (p := u7) (q := u8) (x := c) (y := c) (by decide)
    (A := L ++ unm s ++ [c, b, c, b, c]) (by simp) (Z ++ [])
  have s2 := sL'n (bk := Sy.c) (M := U152) (p := u8) (q := u9) (x := c) (y := b) (by decide)
    (A := L ++ unm s ++ [c, b, c, b]) (by simp) (c :: (Z ++ []))
  have s3 := sL'n (bk := Sy.c) (M := U152) (p := u9) (q := u10) (x := b) (y := b) (by decide)
    (A := L ++ unm s ++ [c, b, c]) (by simp) (b :: c :: (Z ++ []))
  have s4 := sL'n (bk := Sy.c) (M := U152) (p := u10) (q := u11) (x := c) (y := b) (by decide)
    (A := L ++ unm s ++ [c, b]) (by simp) (b :: b :: c :: (Z ++ []))
  have s5 := sR' (bk := Sy.c) (M := U152) (p := u11) (q := u14) (x := b) (y := b) (by decide)
    (L ++ unm s ++ [c]) (b :: b :: b :: c :: (Z ++ []))
  simp only [List.append_nil] at h1 s1 s2 s3 s4 s5
  refine (Reach.of_eq (by simp [unm_append])).trans <| h1.trans ((Reach.of_eq (by simp)).trans ((Reach.step s1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s2).trans ((Reach.of_eq (by simp)).trans ((Reach.step s3).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step s4).trans ((Reach.of_eq (by simp)).trans ((Reach.step s5).trans (Reach.of_eq ?_)))))))))))
  simp [unm_append, mrk]

theorem Good_A {Z : List Sy} (h : Good Z) : Good (mrk [c] ++ Z ++ unm [b]) := by
  refine ⟨NC_append (NC_append (NC_mrk [c]) h.1 (fun _ => Good_hd h)) ⟨fun _ => by simp, ⟨by simp, trivial⟩⟩
    ?_, by simp [mrk], by simp only [List.getLast?_append, unm_cons, unm_nil]; simp⟩
  intro hl
  rw [List.getLast?_append, h.2.2] at hl
  simp at hl

theorem Good_B1 {Z : List Sy} (h : Good Z) : Good (mrk [b, c] ++ Z ++ [b]) := by
  refine ⟨NC_append (NC_append (NC_mrk [b, c]) h.1 (fun _ => Good_hd h)) ⟨by simp, trivial⟩
    (fun _ => by simp), by simp [mrk], by simp only [List.getLast?_append]; simp⟩

/-- 印字 A を n 回（cc の対の並び）。 -/
theorem pAs (L s : List Sy) : ∀ (n : Nat) {Z : List Sy}, Good Z →
    Reach (K' u7 (L ++ unm (s ++ rc (n + 1)) ++ Z) [])
      (K' u7 (L ++ unm (s ++ [c]) ++ mrk (rc n) ++ Z ++ unm (rb n)) [])
  | 0, Z, _ => by simpa using Reach.refl _
  | n + 1, Z, hZ => by
    have e : s ++ rc (n + 1 + 1) = (s ++ rc n) ++ [c, c] := by
      rw [rc_succ', rc_succ']; simp
    rw [e]
    have h1 := pA L (s ++ rc n) hZ
    have e2 : s ++ rc n ++ [c] = s ++ rc (n + 1) := by rw [rc_succ']; simp
    rw [e2] at h1
    have h2 := pAs L s n (Good_A hZ)
    refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq ?_)))
    congr 1
    rw [rc_succ', mrk_append, show rb (n + 1) = [b] ++ rb n from rfl, unm_append]
    simp

theorem Good_As {Z : List Sy} (h : Good Z) : ∀ n, Good (mrk (rc n) ++ Z ++ unm (rb n))
  | 0 => by simpa using h
  | n + 1 => by
    have := Good_As (Good_A h) n
    rw [rc_succ', mrk_append, show rb (n + 1) = [b] ++ rb n from rfl, unm_append]
    simpa [List.append_assoc] using this

/-! ## 5. サイクル 3（復元） -/

theorem restore : ∀ (s : List Sy) (L Rt : List Sy),
    Reach (K u14 L (mrk s ++ Rt)) (K u14 (L ++ unm s) Rt)
  | [], L, Rt => by simpa using Reach.refl _
  | y :: s, L, Rt => by
    have s1 := sR (bk := Sy.c) (M := U152) (p := u14) (q := u15) (x := b) (y := c) (by decide) L
      (y :: (mrk s ++ Rt))
    have s2 : Step U152 (K u15 (L ++ [c]) (y :: (mrk s ++ Rt))) (K u14 (L ++ [c] ++ [y]) (mrk s ++ Rt)) := by
      cases y
      · exact sR (bk := Sy.c) (M := U152) (p := u15) (q := u14) (x := c) (y := c) (by decide) _ _
      · exact sR (bk := Sy.c) (M := U152) (p := u15) (q := u14) (x := b) (y := b) (by decide) _ _
    have s3 := restore s (L ++ [c] ++ [y]) Rt
    exact (Reach.step s1).trans ((Reach.step s2).trans (s3.trans (Reach.of_eq (by simp))))

theorem fin3 (L Rt : List Sy) : Reach (K u14 (L ++ [c, b]) (c :: Rt)) (K u1 (L ++ [b]) (c :: c :: Rt)) := by
  have s1 := sLn (bk := Sy.c) (M := U152) (p := u14) (q := u3) (x := c) (y := c) (by decide)
    (L := L ++ [c, b]) (by simp) Rt
  have s2 := sL'n (bk := Sy.c) (M := U152) (p := u3) (q := u5) (x := b) (y := c) (by decide)
    (A := L ++ [c]) (by simp) (c :: Rt)
  have s3 := sR' (bk := Sy.c) (M := U152) (p := u5) (q := u1) (x := c) (y := b) (by decide) L
    (c :: c :: Rt)
  exact (Reach.step s1).trans ((Reach.of_eq (by simp)).trans ((Reach.step s2).trans
    ((Reach.step s3).trans (Reach.of_eq (by simp)))))

end UTM.NW152
