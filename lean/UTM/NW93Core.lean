/-
  Neary–Woods の小型万能チューリング機械 U_{9,3} の機械語レベルの補題（第 1 部）。

  出典: T. Neary and D. Woods, "Four Small Universal Turing Machines",
  Fundamenta Informaticae 91(1) (2009) 105–126, §3.2, Table 4 (p. 114)。
  MCU 2007 (LNCS 4664, pp. 242–254) の Table 3 と同一。

  記号 c（空白）・b・δ（ここでは `d`）、状態 u1..u9。規則の無い組 (u5, b) で停止する。

  ここではテープを「左から並べたリスト L・ヘッドから右のリスト R」で表す配置 `K q L R` と、
  その上の 1 ステップ・掃引の補題、U_{9,3} の 3 つのサイクル（索引・印字・復元）の
  部品の補題を示す。bi-tag 系の定義と符号化、主定理は `NW93.lean`。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.Tape

namespace UTM.NW93

open URTM URTM.KState URTM.CTSH.Sim

/-! ## 0. 機械 -/

/-- テープ記号。`c` が空白、`d` が δ。 -/
inductive Sy where
  | c
  | b
  | d
  deriving DecidableEq, Repr

/-- 状態 u1..u9。 -/
inductive St where
  | u1 | u2 | u3 | u4 | u5 | u6 | u7 | u8 | u9
  deriving DecidableEq, Repr

open Sy St

/-- 規則 `(p, s) ↦ (t, D, q)`。疑似状態は使わない（型 `Empty`）。 -/
abbrev R (p : St) (s t : Sy) (dr : Dir) (q : St) : Rule St Empty Sy := ⟨p, s, t, dr, .go q⟩

/-- U_{9,3} の表（Neary–Woods 2009, Table 4）。26 本。(u5, b) は未定義。 -/
def U93 : Machine St Empty Sy :=
  [ R u1 c b .R u1, R u1 b c .L u2, R u1 d d .R u3,
    R u2 c c .L u3, R u2 b c .L u2, R u2 d d .L u2,
    R u3 c c .L u3, R u3 b b .L u4, R u3 d d .R u1,
    R u4 c b .L u9, R u4 b b .L u4, R u4 d d .L u4,
    R u5 c c .R u6,                  R u5 d d .L u8,
    R u6 c b .L u4, R u6 b b .R u6, R u6 d d .R u6,
    R u7 c d .L u4, R u7 b b .R u7, R u7 d d .R u7,
    R u8 c c .R u7, R u8 b c .R u9, R u8 d d .R u8,
    R u9 c b .L u5, R u9 b c .R u8, R u9 d c .R u1 ]

theorem U93_length : U93.length = 26 := rfl

theorem U93_det : Deterministic U93 := by decide

/-! ## 1. 配置 `K q L R` と 1 ステップ（`Tape.lean` の補題を U_{9,3}・空白 c に特化） -/

/-- 配置: 状態 q、ヘッドより左（左から並べる）L、ヘッド位置から右 R（R が空ならヘッドは空白）。
    L より左、R より右は空白 c。 -/
abbrev K (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K Sy.c q L R

/-- ヘッドが L の最後の記号にある配置（左へ動いた直後の形）。L ≠ [] で使う。 -/
abbrev K' (q : St) (L R : List Sy) : Cfg St Empty Sy := Tape.K' Sy.c q L R

abbrev Reach := URTM.CTSH.Sim.Reach U93
abbrev Reach1 := URTM.CTSH.Sim.Reach1 U93

theorem K'_snoc (q : St) (L R : List Sy) (z : Sy) : K' q (L ++ [z]) R = K q L (z :: R) :=
  Tape.K'_snoc q L R z
theorem rtrans1 {a b e : Cfg St Empty Sy} (h₁ : Reach a b) (h₂ : Reach1 b e) : Reach1 a e :=
  Tape.rtrans1 h₁ h₂
theorem sR {p q : St} {x y : Sy} (hr : R p x y .R q ∈ U93) (L Rt : List Sy) :
    Step U93 (K p L (x :: Rt)) (K q (L ++ [y]) Rt) := Tape.sR hr L Rt
theorem sR' {p q : St} {x y : Sy} (hr : R p x y .R q ∈ U93) (L Rt : List Sy) :
    Step U93 (K' p (L ++ [x]) Rt) (K q (L ++ [y]) Rt) := Tape.sR' hr L Rt
theorem sL' {p q : St} {x y : Sy} (hr : R p x y .L q ∈ U93) (L : List Sy) (z : Sy) (Rt : List Sy) :
    Step U93 (K' p (L ++ [z, x]) Rt) (K' q (L ++ [z]) (y :: Rt)) := Tape.sL' hr L z Rt
theorem sLn {p q : St} {x y : Sy} (hr : R p x y .L q ∈ U93) {L : List Sy} (hL : L ≠ [])
    (Rt : List Sy) : Step U93 (K p L (x :: Rt)) (K' q L (y :: Rt)) := Tape.sLn hr hL Rt
theorem sL0n {p q : St} {y : Sy} (hr : R p c y .L q ∈ U93) {L : List Sy} (hL : L ≠ []) :
    Step U93 (K p L []) (K' q L [y]) := Tape.sL0n hr hL
theorem swR {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .R q ∈ U93)
    (L Rt : List Sy) : Reach (K q L (X ++ Rt)) (K q (L ++ X.map f) Rt) := Tape.swR f hX L Rt
theorem swL {q : St} (f : Sy → Sy) {X : List Sy} (hX : ∀ x ∈ X, R q x (f x) .L q ∈ U93)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ X) Rt) (K' q L (X.map f ++ Rt)) := Tape.swL f hX hL Rt

/-! ## 2. 印（mark: c ↦ b）と復元（erase: b ↦ c） -/

def mark : Sy → Sy
  | c => b
  | x => x

def erase : Sy → Sy
  | b => c
  | x => x

abbrev rc (n : Nat) : List Sy := List.replicate n c
abbrev rb (n : Nat) : List Sy := List.replicate n b
abbrev rd (n : Nat) : List Sy := List.replicate n d

/-- b を含まない。 -/
def CD (X : List Sy) : Prop := ∀ x ∈ X, x ≠ b
/-- c を含まない。 -/
def BD (X : List Sy) : Prop := ∀ x ∈ X, x ≠ c

theorem CD_append {X Y : List Sy} : CD (X ++ Y) ↔ CD X ∧ CD Y := List.forall_mem_append
theorem BD_append {X Y : List Sy} : BD (X ++ Y) ↔ BD X ∧ BD Y := List.forall_mem_append
theorem CD_cons {x : Sy} {X : List Sy} : CD (x :: X) ↔ x ≠ b ∧ CD X := List.forall_mem_cons
theorem BD_cons {x : Sy} {X : List Sy} : BD (x :: X) ↔ x ≠ c ∧ BD X := List.forall_mem_cons
theorem CD_nil : CD [] := by simp [CD]
theorem BD_nil : BD [] := by simp [BD]
theorem CD_rc (n : Nat) : CD (rc n) := by simp [CD, List.mem_replicate]
theorem CD_rd (n : Nat) : CD (rd n) := by simp [CD, List.mem_replicate]
theorem BD_rb (n : Nat) : BD (rb n) := by simp [BD, List.mem_replicate]

theorem BD_mark (X : List Sy) : BD (X.map mark) := by
  intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; cases y <;> simp [mark]

theorem erase_mark {X : List Sy} (h : CD X) : (X.map mark).map erase = X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [CD_cons] at h
    simp only [List.map_cons, ih h.2]
    cases x <;> simp_all [mark, erase]

theorem map_mark_rc (n : Nat) : (rc n).map mark = rb n := by simp [List.map_replicate, mark]
theorem map_mark_rd (n : Nat) : (rd n).map mark = rd n := by simp [List.map_replicate, mark]
theorem map_erase_rb (n : Nat) : (rb n).map erase = rc n := by simp [List.map_replicate, erase]
theorem map_erase_rd (n : Nat) : (rd n).map erase = rd n := by simp [List.map_replicate, erase]

/-- b・d の上で状態 q が左右に素通りする規則があれば、BD の語を掃引できる。 -/
theorem swR_bd {q : St} (hb : R q b b .R q ∈ U93) (hd : R q d d .R q ∈ U93) {X : List Sy}
    (hX : BD X) (L Rt : List Sy) : Reach (K q L (X ++ Rt)) (K q (L ++ X) Rt) := by
  have := swR (q := q) id (X := X) (fun x hx => by
    have := hX x hx; cases x <;> simp_all) L Rt
  simpa using this

theorem swL_bd {q : St} (hb : R q b b .L q ∈ U93) (hd : R q d d .L q ∈ U93) {X : List Sy}
    (hX : BD X) {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach (K' q (L ++ X) Rt) (K' q L (X ++ Rt)) := by
  have := swL (q := q) id (X := X) (fun x hx => by
    have := hX x hx; cases x <;> simp_all) hL Rt
  simpa using this

/-! ## 3. サイクル 1（索引） -/

/-- 行進: u1 が c・d だけの語 W（末尾が d でない）を右へ、c を b に変えながら進み、末尾まで進む（後ろ Rt は何でもよい）。 -/
theorem march : ∀ (n : Nat) (W : List Sy), W.length ≤ n → CD W → W.getLast? ≠ some d →
    ∀ (L Rt : List Sy), Reach (K u1 L (W ++ Rt)) (K u1 (L ++ W.map mark) Rt) := by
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
    | c :: W', hn, hW, hl =>
      have h1 := sR (p := u1) (q := u1) (x := c) (y := b) (by decide) L (W' ++ Rt)
      have h2 := ih W' (by simp at hn; omega) (CD_cons.mp hW).2
        (by cases W' <;> simp_all) (L ++ [b]) Rt
      simpa [mark] using (Reach.step h1).trans h2
    | d :: c :: W', hn, hW, hl =>
      have h1 := sR (p := u1) (q := u3) (x := d) (y := d) (by decide) L (c :: W' ++ Rt)
      have h2 := sLn (p := u3) (q := u3) (x := c) (y := c) (by decide) (L := L ++ [d])
        (by simp) (W' ++ Rt)
      rw [K'_snoc] at h2
      have h3 := sR (p := u3) (q := u1) (x := d) (y := d) (by decide) L (c :: W' ++ Rt)
      have h4 := sR (p := u1) (q := u1) (x := c) (y := b) (by decide) (L ++ [d]) (W' ++ Rt)
      have h5 := ih W' (by simp at hn; omega) (CD_cons.mp (CD_cons.mp hW).2).2
        (by cases W' <;> simp_all) (L ++ [d] ++ [b]) Rt
      have := (Reach.step h1).trans ((Reach.step h2).trans ((Reach.step h3).trans
        ((Reach.step h4).trans h5)))
      simpa [mark] using this
    | d :: d :: W', hn, hW, hl =>
      have h1 := sR (p := u1) (q := u3) (x := d) (y := d) (by decide) L (d :: W' ++ Rt)
      have h2 := sR (p := u3) (q := u1) (x := d) (y := d) (by decide) (L ++ [d]) (W' ++ Rt)
      have h5 := ih W' (by simp at hn; omega) (CD_cons.mp (CD_cons.mp hW).2).2
        (by cases W' <;> simp_all) (L ++ [d] ++ [d]) Rt
      have := (Reach.step h1).trans ((Reach.step h2).trans h5)
      simpa [mark] using this
    | [d], _, _, hl => simp at hl
    | d :: b :: _, _, hW, _ => simp [CD] at hW
    | b :: _, _, hW, _ => simp [CD] at hW

theorem march' {W : List Sy} (hW : CD W) (hl : W.getLast? ≠ some d) (L Rt : List Sy) :
    Reach (K u1 L (W ++ Rt)) (K u1 (L ++ W.map mark) Rt) :=
  march W.length W (Nat.le_refl _) hW hl L Rt

/-- 群（group）: δ c^{2m+2} δ^r。符号化された規則の並びを右から数える単位。 -/
def grp (g : Nat × Nat) : List Sy := d :: (rc (2 * g.1 + 2) ++ rd g.2)

/-- 群の並びを平らにしたもの。 -/
def flat (gs : List (Nat × Nat)) : List Sy := (gs.map grp).flatten

theorem flat_nil : flat [] = [] := rfl
theorem flat_cons (g : Nat × Nat) (gs : List (Nat × Nat)) : flat (g :: gs) = grp g ++ flat gs := by
  simp [flat]
theorem flat_append (gs hs : List (Nat × Nat)) : flat (gs ++ hs) = flat gs ++ flat hs := by
  simp [flat]

theorem CD_grp (g : Nat × Nat) : CD (grp g) := by
  simp only [grp, CD_cons, CD_append]; exact ⟨by decide, CD_rc _, CD_rd _⟩
theorem CD_flat (gs : List (Nat × Nat)) : CD (flat gs) := by
  induction gs with
  | nil => exact CD_nil
  | cons g gs ih => rw [flat_cons, CD_append]; exact ⟨CD_grp g, ih⟩

/-- サイクル 1 の途中の配置: 左の領域 P ++ Q のうち Q に印がつき、ブロックの b を k 個読んだ。
    ヘッドはブロックの残り j 個の b の先頭（u1）。 -/
def Acfg (P Q : List Sy) (k j : Nat) (rest : List Sy) : Cfg St Empty Sy :=
  K u1 (P ++ Q.map mark ++ rb k) (rb j ++ d :: rest)

theorem rc_succ (n : Nat) : rc (n + 1) = rc n ++ [c] := List.replicate_succ'
theorem rc_cons (n : Nat) : rc (n + 1) = c :: rc n := rfl
theorem rc_add (n m : Nat) : rc (n + m) = rc n ++ rc m := List.replicate_append_replicate.symm
theorem rb_add (n m : Nat) : rb (n + m) = rb n ++ rb m := List.replicate_append_replicate.symm
theorem rb_succ (n : Nat) : rb (n + 1) = rb n ++ [b] := List.replicate_succ'

/-- 索引の前半の共通部分: u1 がブロックの b を c にして左へ、u2 が d^r・印のついた Q・b^k を消しながら
    左へ戻り、左の c を読んで u3 に入る（ヘッドは A の最後）。 -/
theorem Gpre (A : List Sy) (hA : A ≠ []) (r : Nat) {Q : List Sy} (hQ : CD Q) (k j : Nat)
    (rest : List Sy) :
    Reach1 (Acfg (A ++ [c] ++ rd r) Q k (j + 1) rest)
      (K' u3 A (c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))) := by
  simp only [Acfg]
  rw [show rb (j + 1) ++ d :: rest = b :: (rb j ++ d :: rest) from rfl,
    show A ++ [c] ++ rd r ++ Q.map mark ++ rb k = A ++ [c] ++ (rd r ++ Q.map mark ++ rb k) by simp]
  have h1 := sLn (p := u1) (q := u2) (x := b) (y := c) (by decide)
    (L := A ++ [c] ++ (rd r ++ Q.map mark ++ rb k)) (by simp) (rb j ++ d :: rest)
  have h2 := swL (q := u2) erase (X := rd r ++ Q.map mark ++ rb k)
    (fun x hx => by
      simp only [List.mem_append, List.mem_replicate, List.mem_map] at hx
      rcases hx with (⟨_, rfl⟩ | ⟨y, _, rfl⟩) | ⟨_, rfl⟩
      · decide
      · cases y <;> decide
      · decide)
    (L := A ++ [c]) (by simp) (c :: (rb j ++ d :: rest))
  rw [K'_snoc] at h2
  have h3 := sLn (p := u2) (q := u3) (x := c) (y := c) (by decide) hA
    ((rd r ++ Q.map mark ++ rb k).map erase ++ c :: (rb j ++ d :: rest))
  refine Reach1.of_step h1 (h2.trans ((Reach.step h3).trans (Reach.of_eq ?_)))
  simp only [List.map_append, map_erase_rd, erase_mark hQ, map_erase_rb]

/-- 1 群ぶんの索引の前半: b を c にして左へ戻り、印を消し、群の δ を見つけて右へ向き直る。 -/
theorem G1pre (P : List Sy) (g : Nat × Nat) {Q : List Sy} (hQ : CD Q) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (P ++ grp g) Q k (j + 1) rest)
      (K u1 (P ++ [d]) (rc (2 * g.1 + 2) ++ rd g.2 ++ Q ++ rc (k + 1) ++ rb j ++ d :: rest)) := by
  obtain ⟨m, r⟩ := g
  rw [show P ++ grp (m, r) = P ++ [d] ++ rc (2 * m + 1) ++ [c] ++ rd r by
    rw [grp, show 2 * m + 2 = 2 * m + 1 + 1 by omega, rc_succ]; simp]
  have h1 := Gpre (P ++ [d] ++ rc (2 * m + 1)) (by simp) r hQ k j rest
  have h4 := swL (q := u3) id (X := rc (2 * m + 1))
    (fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; decide)
    (L := P ++ [d]) (by simp) (c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))
  rw [K'_snoc] at h4
  have h5 := sR (p := u3) (q := u1) (x := d) (y := d) (by decide) P
    ((rc (2 * m + 1)).map id ++ c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))
  refine h1.trans (h4.trans (Reach.step h5 |>.trans (Reach.of_eq ?_)))
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by omega, rc_succ (2 * m + 1), rc_succ k]
  simp

theorem getLast_ne_d (X : List Sy) (k : Nat) : (X ++ rc (k + 1)).getLast? ≠ some d := by
  rw [List.getLast?_append]; simp [List.replicate_succ', List.getLast?_append]

/-- 1 群ぶんの索引（ブロックにまだ b が残る場合）。 -/
theorem G1 (P : List Sy) (g : Nat × Nat) {Q : List Sy} (hQ : CD Q) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (P ++ grp g) Q k (j + 2) rest) (Acfg P (grp g ++ Q) (k + 1) (j + 1) rest) := by
  obtain ⟨m, r⟩ := g
  have h1 := G1pre P (m, r) hQ k (j + 1) rest
  have hW : CD (rc (2 * m + 2) ++ rd r ++ Q ++ rc (k + 1)) := by
    simp only [CD_append]; exact ⟨⟨⟨CD_rc _, CD_rd _⟩, hQ⟩, CD_rc _⟩
  have h2 := march' hW (getLast_ne_d _ k) (P ++ [d]) (b :: (rb j ++ d :: rest))
  refine h1.trans (Reach.of_eq ?_ |>.trans (h2.trans (Reach.of_eq ?_)))
  · simp [List.replicate_succ]
  · simp only [Acfg, grp, List.map_append, List.map_cons, map_mark_rc, map_mark_rd]
    simp [mark, List.replicate_succ]

/-- 最後の 1 群（ブロックの最後の b）。ブロック末の δ の次の b を見て u4 に入る。 -/
theorem G1last (P : List Sy) (g : Nat × Nat) {Q : List Sy} (hQ : CD Q) (k : Nat) (rest : List Sy) :
    Reach1 (Acfg (P ++ grp g) Q k 1 (b :: rest))
      (K' u4 (P ++ (grp g ++ Q).map mark ++ rb (k + 1) ++ [d]) (b :: rest)) := by
  obtain ⟨m, r⟩ := g
  have h1 := G1pre P (m, r) hQ k 0 (b :: rest)
  have hW : CD (rc (2 * m + 2) ++ rd r ++ Q ++ rc (k + 1)) := by
    simp only [CD_append]; exact ⟨⟨⟨CD_rc _, CD_rd _⟩, hQ⟩, CD_rc _⟩
  have h2 := march' hW (getLast_ne_d _ k) (P ++ [d]) (d :: b :: rest)
  have h3 := sR (p := u1) (q := u3) (x := d) (y := d) (by decide)
    (P ++ [d] ++ (rc (2 * m + 2) ++ rd r ++ Q ++ rc (k + 1)).map mark) (b :: rest)
  have h4 := sLn (p := u3) (q := u4) (x := b) (y := b) (by decide)
    (L := P ++ [d] ++ (rc (2 * m + 2) ++ rd r ++ Q ++ rc (k + 1)).map mark ++ [d]) (by simp) rest
  refine h1.trans (Reach.of_eq ?_ |>.trans (h2.trans ((Reach.step h3).trans
    ((Reach.step h4).trans (Reach.of_eq ?_)))))
  · simp
  · simp only [grp, List.map_append, List.map_cons, map_mark_rc, map_mark_rd]
    simp [mark]

/-- 群の並び gs をまとめて索引する（ブロックにはさらに j + 1 個の b が残る）。 -/
theorem C1 (rest : List Sy) : ∀ (gs : List (Nat × Nat)) (P Q : List Sy) (k j : Nat), CD Q →
    Reach (Acfg (P ++ flat gs) Q k (j + gs.length + 1) rest)
      (Acfg P (flat gs ++ Q) (k + gs.length) (j + 1) rest)
  | [], P, Q, k, j, _ => by simpa [flat_nil] using Reach.refl _
  | g :: gs, P, Q, k, j, hQ => by
    have h1 := C1 rest gs (P ++ grp g) Q k (j + 1) hQ
    have h2 := G1 P g (Q := flat gs ++ Q) (CD_append.mpr ⟨CD_flat gs, hQ⟩) (k + gs.length) j rest
    rw [flat_cons, ← List.append_assoc]
    rw [show j + (g :: gs).length + 1 = j + 1 + gs.length + 1 by simp; omega]
    refine h1.trans (Reach.of_eq ?_ |>.trans (h2.reach.trans (Reach.of_eq ?_)))
    · rfl
    · simp only [Acfg, List.length_cons, List.append_assoc, Nat.add_assoc]

/-- サイクル 1 の全体（停止しない場合）: 左の領域の右端 |gs|+1 個の群を索引し、
    ブロック末の δ で u4 に入る。 -/
theorem cycle1 (P : List Sy) (g0 : Nat × Nat) (gs : List (Nat × Nat)) (rest : List Sy) :
    Reach1 (K u1 (P ++ grp g0 ++ flat gs) (rb (gs.length + 1) ++ d :: b :: rest))
      (K' u4 (P ++ (flat (g0 :: gs)).map mark ++ rb (gs.length + 1) ++ [d]) (b :: rest)) := by
  have h1 := C1 (b :: rest) gs (P ++ grp g0) [] 0 0 CD_nil
  have h2 := G1last P g0 (Q := flat gs) (CD_flat gs) gs.length rest
  have e : K u1 (P ++ grp g0 ++ flat gs) (rb (gs.length + 1) ++ d :: b :: rest) =
      Acfg (P ++ grp g0 ++ flat gs) [] 0 (0 + gs.length + 1) (b :: rest) := by
    simp [Acfg]
  rw [e]
  refine rtrans1 (h1.trans (Reach.of_eq ?_)) (h2.trans (Reach.of_eq ?_))
  · simp
  · simp [flat_cons]

/-! ### 停止（索引が H = bccbc に達する） -/

def Hs : List Sy := [b, c, c, b, c]

theorem GH (r : Nat) {Q : List Sy} (hQ : CD Q) (k j : Nat) (rest : List Sy) :
    Reach1 (Acfg (Hs ++ rd r) Q k (j + 1) rest)
      (K u5 [] ([b, b, b, b, c] ++ rd r ++ Q ++ rc (k + 1) ++ rb j ++ d :: rest)) := by
  have h1 := Gpre [b, c, c, b] (by simp) r hQ k j rest
  have h4 := sLn (p := u3) (q := u4) (x := b) (y := b) (by decide) (L := [b, c, c]) (by simp)
    (c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))
  have h5 := sLn (p := u4) (q := u9) (x := c) (y := b) (by decide) (L := [b, c]) (by simp)
    (b :: c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))
  have h6 := sLn (p := u9) (q := u5) (x := c) (y := b) (by decide) (L := [b]) (by simp)
    (b :: b :: c :: (rd r ++ Q ++ rc k ++ c :: (rb j ++ d :: rest)))
  refine h1.trans ((Reach.of_eq (by rfl)).trans ((Reach.step h4).trans ((Reach.of_eq (by rfl)).trans
    ((Reach.step h5).trans ((Reach.of_eq (by rfl)).trans ((Reach.step h6).trans (Reach.of_eq ?_)))))))
  rw [rc_succ k]; simp [Tape.K']

theorem halted_u5 (X : List Sy) : Halted U93 (K u5 [] (b :: X)) := Tape.halted_of (by decide) [] X

/-! ## 4. サイクル 2（印字） -/

/-- c の対を 1 つずつ読み、1 対ごとに右端へ b を 1 個書く（j 対）。左にはもう 1 つ c がある。 -/
theorem pairs (L : List Sy) : ∀ (j : Nat) (Mr : List Sy), BD Mr →
    Reach (K' u4 (L ++ rc (2 * j + 1)) Mr) (K' u4 (L ++ [c]) (rb (2 * j) ++ Mr ++ rb j))
  | 0, Mr, _ => by simpa using Reach.refl _
  | j + 1, Mr, hM => by
    have e1 : L ++ rc (2 * (j + 1) + 1) = (L ++ rc (2 * j + 1)) ++ [c, c] := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, rc_succ, rc_succ]; simp
    have e2 : L ++ rc (2 * j + 1) ++ [c] = (L ++ rc (2 * j)) ++ [c, c] := by
      rw [rc_succ]; simp
    rw [e1]
    have h1 := sL' (p := u4) (q := u9) (x := c) (y := b) (by decide) (L ++ rc (2 * j + 1)) c Mr
    rw [e2] at h1
    have h2 := sL' (p := u9) (q := u5) (x := c) (y := b) (by decide) (L ++ rc (2 * j)) c (b :: Mr)
    have h3 := sR' (p := u5) (q := u6) (x := c) (y := c) (by decide) (L ++ rc (2 * j)) (b :: b :: Mr)
    have hbb : BD (b :: b :: Mr) := BD_cons.mpr ⟨by decide, BD_cons.mpr ⟨by decide, hM⟩⟩
    have h4 := swR_bd (q := u6) (by decide) (by decide) hbb (L ++ rc (2 * j) ++ [c]) []
    have h5 := sL0n (p := u6) (q := u4) (y := b) (by decide)
      (L := L ++ rc (2 * j) ++ [c] ++ (b :: b :: Mr)) (by simp)
    have h6 := swL_bd (q := u4) (by decide) (by decide) hbb (L := L ++ rc (2 * j) ++ [c])
      (by simp) [b]
    have h7 := pairs L j (b :: b :: Mr ++ [b])
      (BD_append.mpr ⟨hbb, BD_cons.mpr ⟨by decide, BD_nil⟩⟩)
    have e3 : L ++ rc (2 * j) ++ [c] = L ++ rc (2 * j + 1) := by rw [rc_succ]; simp
    rw [e3] at h4 h5 h6
    simp only [List.append_nil] at h4
    refine (Reach.step h1).trans ((Reach.step h2).trans ((Reach.step h3).trans ?_))
    rw [e3]
    refine h4.trans ((Reach.step h5).trans (h6.trans (h7.trans (Reach.of_eq ?_))))
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, rb_succ, rb_succ]
    simp [List.replicate_succ]

/-- 対の最後（左が δ、さらに左が c）: 右端へ δ を書く。 -/
theorem dprint (L : List Sy) {Mr : List Sy} (hM : BD Mr) :
    Reach (K' u4 (L ++ [c, d, c, c]) Mr) (K' u4 (L ++ [c]) (d :: b :: b :: Mr ++ [d])) := by
  have h1 := sL' (p := u4) (q := u9) (x := c) (y := b) (by decide) (L ++ [c, d]) c Mr
  have h2 := sL' (p := u9) (q := u5) (x := c) (y := b) (by decide) (L ++ [c]) d (b :: Mr)
  have h3 := sL' (p := u5) (q := u8) (x := d) (y := d) (by decide) L c (b :: b :: Mr)
  have h4 := sR' (p := u8) (q := u7) (x := c) (y := c) (by decide) L (d :: b :: b :: Mr)
  have hX : BD (d :: b :: b :: Mr) :=
    BD_cons.mpr ⟨by decide, BD_cons.mpr ⟨by decide, BD_cons.mpr ⟨by decide, hM⟩⟩⟩
  have h5 := swR_bd (q := u7) (by decide) (by decide) hX (L ++ [c]) []
  have h6 := sL0n (p := u7) (q := u4) (y := d) (by decide) (L := L ++ [c] ++ (d :: b :: b :: Mr))
    (by simp)
  have h7 := swL_bd (q := u4) (by decide) (by decide) hX (L := L ++ [c]) (by simp) [d]
  simp only [List.append_nil] at h5
  refine (Reach.of_eq (by simp)).trans ((Reach.step h1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step h2).trans ((Reach.of_eq (by simp)).trans ((Reach.step h3).trans
    ((Reach.step h4).trans (h5.trans ((Reach.step h6).trans (h7.trans (Reach.of_eq ?_))))))))))
  simp

/-- 規則の終わり（左が δδ）: u8 に入り、印字の対を復元してサイクル 3 へ。 -/
theorem endc (L : List Sy) (Mr : List Sy) :
    Reach (K' u4 (L ++ [d, d, c, c]) Mr) (K u8 (L ++ [d, d, c, c]) Mr) := by
  have h1 := sL' (p := u4) (q := u9) (x := c) (y := b) (by decide) (L ++ [d, d]) c Mr
  have h2 := sL' (p := u9) (q := u5) (x := c) (y := b) (by decide) (L ++ [d]) d (b :: Mr)
  have h3 := sL' (p := u5) (q := u8) (x := d) (y := d) (by decide) L d (b :: b :: Mr)
  have h4 := sR' (p := u8) (q := u8) (x := d) (y := d) (by decide) L (d :: b :: b :: Mr)
  have h5 := sR (p := u8) (q := u8) (x := d) (y := d) (by decide) (L ++ [d]) (b :: b :: Mr)
  have h6 := sR (p := u8) (q := u9) (x := b) (y := c) (by decide) (L ++ [d] ++ [d]) (b :: Mr)
  have h7 := sR (p := u9) (q := u8) (x := b) (y := c) (by decide) (L ++ [d] ++ [d] ++ [c]) Mr
  refine (Reach.of_eq (by simp)).trans ((Reach.step h1).trans ((Reach.of_eq (by simp)).trans
    ((Reach.step h2).trans ((Reach.of_eq (by simp)).trans ((Reach.step h3).trans
    ((Reach.step h4).trans ((Reach.step h5).trans ((Reach.step h6).trans
    ((Reach.step h7).trans (Reach.of_eq (by simp)))))))))))

/-! ## 5. サイクル 3（復元） -/

/-- δ と bb の並び。 -/
inductive EvenTok : List Sy → Prop
  | nil : EvenTok []
  | d {W : List Sy} : EvenTok W → EvenTok (d :: W)
  | bb {W : List Sy} : EvenTok W → EvenTok (b :: b :: W)

theorem EvenTok.append {W V : List Sy} (h : EvenTok W) (hV : EvenTok V) : EvenTok (W ++ V) := by
  induction h with
  | nil => exact hV
  | d _ ih => exact .d ih
  | bb _ ih => exact .bb ih

theorem EvenTok.rb2 : ∀ n, EvenTok (rb (2 * n))
  | 0 => .nil
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    exact EvenTok.bb (EvenTok.rb2 n)

theorem restore {W : List Sy} (hW : EvenTok W) (L Rt : List Sy) :
    Reach (K u8 L (W ++ Rt)) (K u8 (L ++ W.map erase) Rt) := by
  induction hW generalizing L with
  | nil => simpa using Reach.refl _
  | @d W _ ih =>
    have h1 := sR (p := u8) (q := u8) (x := d) (y := d) (by decide) L (W ++ Rt)
    exact (Reach.step h1).trans ((ih _).trans (Reach.of_eq (by simp [erase])))
  | @bb W _ ih =>
    have h1 := sR (p := u8) (q := u9) (x := b) (y := c) (by decide) L (b :: (W ++ Rt))
    have h2 := sR (p := u9) (q := u8) (x := b) (y := c) (by decide) (L ++ [c]) (W ++ Rt)
    exact (Reach.step h1).trans ((Reach.step h2).trans ((ih _).trans (Reach.of_eq (by simp [erase]))))

theorem fin3 (L Rt : List Sy) : Reach (K u8 L (b :: d :: Rt)) (K u1 (L ++ [c, c]) Rt) := by
  have h1 := sR (p := u8) (q := u9) (x := b) (y := c) (by decide) L (d :: Rt)
  have h2 := sR (p := u9) (q := u1) (x := d) (y := c) (by decide) (L ++ [c]) Rt
  exact (Reach.step h1).trans ((Reach.step h2).trans (Reach.of_eq (by simp)))

/-! ## 6. 規則 1 本ぶんの印字（サイクル 2 の全体） -/

theorem BD4 {M : List Sy} (hM : BD M) (n k : Nat) : BD (d :: b :: b :: rb n ++ M ++ rb k ++ [d]) := by
  refine BD_append.mpr ⟨BD_append.mpr ⟨BD_append.mpr ⟨?_, hM⟩, BD_rb _⟩, by simp [BD]⟩
  simp [BD, List.mem_replicate]

/-- c^{2j+2}（左が δ、さらに左が c）を読み、b^j δ を書く。 -/
theorem segd (L : List Sy) (j : Nat) {Mr : List Sy} (hM : BD Mr) :
    Reach (K' u4 (L ++ [c, d] ++ rc (2 * j + 2)) Mr)
      (K' u4 (L ++ [c]) (d :: b :: b :: rb (2 * j) ++ Mr ++ rb j ++ [d])) := by
  have e : L ++ [c, d] ++ rc (2 * j + 2) = (L ++ [c, d, c]) ++ rc (2 * j + 1) := by
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, rc_cons]; simp
  rw [e]
  have h1 := pairs (L ++ [c, d, c]) j Mr hM
  have h2 := dprint L (Mr := rb (2 * j) ++ Mr ++ rb j)
    (BD_append.mpr ⟨BD_append.mpr ⟨BD_rb _, hM⟩, BD_rb _⟩)
  exact h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq (by simp))))

/-- c^{2j+2}（左が δδ）を読み、b^j を書いてサイクル 3 へ。 -/
theorem sege (L : List Sy) (j : Nat) {Mr : List Sy} (hM : BD Mr) :
    Reach (K' u4 (L ++ [d, d] ++ rc (2 * j + 2)) Mr)
      (K u8 (L ++ [d, d, c, c]) (rb (2 * j) ++ Mr ++ rb j)) := by
  have e : L ++ [d, d] ++ rc (2 * j + 2) = (L ++ [d, d, c]) ++ rc (2 * j + 1) := by
    rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, rc_cons]; simp
  rw [e]
  have h1 := pairs (L ++ [d, d, c]) j Mr hM
  have h2 := endc L (rb (2 * j) ++ Mr ++ rb j)
  exact h1.trans ((Reach.of_eq (by simp)).trans h2)

/-- サイクル 2 で読まれる規則の符号化の種類: P(a_i)（回転）、P(e,a) = a_k e_m、P(e,a) = a_v a_k e_m。 -/
inductive Pc where
  | rot (i : Nat)
  | ae (k m : Nat)
  | aae (v k m : Nat)
  deriving DecidableEq, Repr

/-- 規則の符号化（Neary–Woods 2009, Table 2・3 の U_{9,3} の行。q = |A|）。 -/
def encPc (q : Nat) : Pc → List Sy
  | .rot i => [d, d, c, c, d] ++ rc (8 * i)
  | .ae k m => [d, c, c, d, d] ++ rc (8 * (m * q) + 2) ++ [d] ++ rc (8 * k)
  | .aae v k m => [d, d] ++ rc (8 * (m * q) + 2) ++ [d] ++ rc (8 * k) ++ [d] ++ rc (8 * v)

/-- 印字される語（出力の記号の符号化の連結。⟨a_i⟩ = b^{4i−1} δ、⟨e_j⟩ = b^{4jq}）。 -/
def outPc (q : Nat) : Pc → List Sy
  | .rot i => rb (4 * i - 1) ++ [d]
  | .ae k m => rb (4 * k - 1) ++ [d] ++ rb (4 * (m * q))
  | .aae v k m => rb (4 * v - 1) ++ [d] ++ rb (4 * k - 1) ++ [d] ++ rb (4 * (m * q))

/-- a の添字が 1 以上。 -/
def Pc.ok : Pc → Prop
  | .rot i => 1 ≤ i
  | .ae k _ => 1 ≤ k
  | .aae v k _ => 1 ≤ v ∧ 1 ≤ k

/-- サイクル 2 の全体: 規則の符号化を右から読み、出力を右端へ書き、u8 でサイクル 3 に入る。
    印をつけた部分 W は δ と bb の並びで、復元すると元の符号化に戻る。 -/
theorem cyc2 (q : Nat) (x : Pc) (hx : x.ok) (P0 : List Sy) {Mr : List Sy} (hM : BD Mr) :
    ∃ pre W, EvenTok W ∧ pre ++ W.map erase = encPc q x ∧
      Reach (K' u4 (P0 ++ encPc q x) Mr) (K u8 (P0 ++ pre) (W ++ Mr ++ outPc q x)) := by
  match x, hx with
  | .rot i, hi =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp [Pc.ok] at hi; omega⟩
    refine ⟨[d, d, c, c], d :: b :: b :: rb (2 * (4 * i' + 3)), .d (.bb (EvenTok.rb2 _)), ?_, ?_⟩
    · simp only [encPc, List.map_cons, map_erase_rb, erase]
      rw [show 8 * (i' + 1) = 2 * (4 * i' + 3) + 1 + 1 by omega, rc_cons,
        rc_cons]; simp
    · have e : P0 ++ encPc q (.rot (i' + 1)) = (P0 ++ [d, d, c]) ++ [c, d] ++ rc (2 * (4 * i' + 3) + 2) := by
        simp only [encPc]; rw [show 8 * (i' + 1) = 2 * (4 * i' + 3) + 2 by omega]; simp
      rw [e]
      have h1 := segd (P0 ++ [d, d, c]) (4 * i' + 3) hM
      have h2 := endc P0 (d :: b :: b :: rb (2 * (4 * i' + 3)) ++ Mr ++ rb (4 * i' + 3) ++ [d])
      refine h1.trans ((Reach.of_eq (by simp)).trans (h2.trans (Reach.of_eq ?_)))
      simp only [outPc, show 4 * (i' + 1) - 1 = 4 * i' + 3 by omega]; simp
  | .ae k m, hk =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hk; omega⟩
    generalize hmq : m * q = t
    refine ⟨[d, c, c, d, d, c, c], rb (2 * (4 * t)) ++ d :: b :: b :: rb (2 * (4 * k' + 3)),
      (EvenTok.rb2 _).append (.d (.bb (EvenTok.rb2 _))), ?_, ?_⟩
    · simp only [encPc, hmq, List.map_append, List.map_cons, map_erase_rb, erase]
      rw [show 8 * (k' + 1) = 2 * (4 * k' + 3) + 1 + 1 by omega,
        show 8 * t + 2 = 2 * (4 * t) + 1 + 1 by omega]
      simp only [rc_cons]; simp
    · have e : P0 ++ encPc q (.ae (k' + 1) m) =
          (P0 ++ [d, c, c, d, d] ++ rc (8 * t + 1)) ++ [c, d] ++ rc (2 * (4 * k' + 3) + 2) := by
        simp only [encPc, hmq]
        rw [show 8 * (k' + 1) = 2 * (4 * k' + 3) + 2 by omega, show 8 * t + 2 = 8 * t + 1 + 1 by omega,
          rc_succ]; simp
      rw [e]
      have h1 := segd (P0 ++ [d, c, c, d, d] ++ rc (8 * t + 1)) (4 * k' + 3) hM
      have e2 : P0 ++ [d, c, c, d, d] ++ rc (8 * t + 1) ++ [c] =
          P0 ++ [d, c, c] ++ [d, d] ++ rc (2 * (4 * t) + 2) := by
        rw [show 2 * (4 * t) + 2 = 8 * t + 1 + 1 by omega, rc_succ (8 * t + 1)]; simp
      have hM1 := BD4 hM (2 * (4 * k' + 3)) (4 * k' + 3)
      have h2 := sege (P0 ++ [d, c, c]) (4 * t) hM1
      rw [← e2] at h2
      refine h1.trans (h2.trans (Reach.of_eq ?_))
      simp only [outPc, hmq, show 4 * (k' + 1) - 1 = 4 * k' + 3 by omega]; simp
  | .aae v k m, hvk =>
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by simp [Pc.ok] at hvk; omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [Pc.ok] at hvk; omega⟩
    generalize hmq : m * q = t
    refine ⟨[d, d, c, c], rb (2 * (4 * t)) ++ d :: b :: b :: rb (2 * (4 * k' + 3)) ++
      d :: b :: b :: rb (2 * (4 * v' + 3)),
      ((EvenTok.rb2 _).append (.d (.bb (EvenTok.rb2 _)))).append (.d (.bb (EvenTok.rb2 _))), ?_, ?_⟩
    · simp only [encPc, hmq, List.map_append, List.map_cons, map_erase_rb, erase]
      rw [show 8 * (k' + 1) = 2 * (4 * k' + 3) + 1 + 1 by omega,
        show 8 * (v' + 1) = 2 * (4 * v' + 3) + 1 + 1 by omega,
        show 8 * t + 2 = 2 * (4 * t) + 1 + 1 by omega]
      simp only [rc_cons]; simp
    · have e1 : P0 ++ encPc q (.aae (v' + 1) (k' + 1) m) =
          (P0 ++ [d, d] ++ rc (8 * t + 2) ++ [d] ++ rc (8 * k' + 7)) ++ [c, d] ++
            rc (2 * (4 * v' + 3) + 2) := by
        simp only [encPc, hmq]
        rw [show 8 * (k' + 1) = 8 * k' + 7 + 1 by omega, rc_succ (8 * k' + 7),
          show 8 * (v' + 1) = 2 * (4 * v' + 3) + 2 by omega]; simp
      rw [e1]
      have h1 := segd (P0 ++ [d, d] ++ rc (8 * t + 2) ++ [d] ++ rc (8 * k' + 7)) (4 * v' + 3) hM
      have hM1 := BD4 hM (2 * (4 * v' + 3)) (4 * v' + 3)
      have e2 : P0 ++ [d, d] ++ rc (8 * t + 2) ++ [d] ++ rc (8 * k' + 7) ++ [c] =
          (P0 ++ [d, d] ++ rc (8 * t + 1)) ++ [c, d] ++ rc (2 * (4 * k' + 3) + 2) := by
        rw [show 8 * t + 2 = 8 * t + 1 + 1 by omega, rc_succ (8 * t + 1),
          show 2 * (4 * k' + 3) + 2 = 8 * k' + 7 + 1 by omega, rc_succ (8 * k' + 7)]; simp
      have h2 := segd (P0 ++ [d, d] ++ rc (8 * t + 1)) (4 * k' + 3) hM1
      rw [← e2] at h2
      have hM2 := BD4 hM1 (2 * (4 * k' + 3)) (4 * k' + 3)
      have e3 : P0 ++ [d, d] ++ rc (8 * t + 1) ++ [c] = P0 ++ [d, d] ++ rc (2 * (4 * t) + 2) := by
        rw [show 2 * (4 * t) + 2 = 8 * t + 1 + 1 by omega, rc_succ (8 * t + 1)]; simp
      have h3 := sege P0 (4 * t) hM2
      rw [← e3] at h3
      refine h1.trans (h2.trans (h3.trans (Reach.of_eq ?_)))
      simp only [outPc, hmq, show 4 * (k' + 1) - 1 = 4 * k' + 3 by omega,
        show 4 * (v' + 1) - 1 = 4 * v' + 3 by omega]; simp

/-! ## 7. 1 サイクル全体 -/

theorem EvenTok.rd : ∀ r, EvenTok (rd r)
  | 0 => .nil
  | r + 1 => .d (EvenTok.rd r)

theorem EvenTok.mark_flat : ∀ gs : List (Nat × Nat), EvenTok ((flat gs).map mark)
  | [] => .nil
  | (m, r) :: gs => by
    rw [flat_cons, List.map_append]
    refine EvenTok.append ?_ (EvenTok.mark_flat gs)
    simp only [grp, List.map_cons, List.map_append, map_mark_rc, map_mark_rd, mark]
    rw [show 2 * m + 2 = 2 * (m + 1) by omega]
    exact .d ((EvenTok.rb2 _).append (EvenTok.rd r))

/-- **1 サイクル（停止しない場合）**。左の領域 P0 · ⟨x⟩ · flat(g0 :: gs) の右端 2t+1 群を
    ブロック b^{2t+1} δ で索引し、規則 x の出力を右端に書き、左の領域を復元して、
    消費したブロックを c に変える。 -/
theorem cycle (q : Nat) (x : Pc) (hx : x.ok) (P0 : List Sy) (g0 : Nat × Nat)
    (gs : List (Nat × Nat)) (t : Nat) (ht : gs.length = 2 * t) {rest : List Sy} (hrest : BD rest) :
    Reach1 (K u1 (P0 ++ encPc q x ++ flat (g0 :: gs)) (rb (2 * t + 1) ++ d :: b :: rest))
      (K u1 (P0 ++ encPc q x ++ flat (g0 :: gs) ++ rc (2 * t + 2)) (b :: rest ++ outPc q x)) := by
  have hP : P0 ++ encPc q x ≠ [] := by cases x <;> simp [encPc]
  have h1 := cycle1 (P0 ++ encPc q x) g0 gs rest
  rw [ht] at h1
  generalize hMdef : (flat (g0 :: gs)).map mark = M at h1
  have hMB : BD M := hMdef ▸ BD_mark _
  have h2 := swL_bd (q := u4) (by decide) (by decide)
    (X := M ++ rb (2 * t + 1) ++ [d]) (BD_append.mpr ⟨BD_append.mpr ⟨hMB, BD_rb _⟩, by simp [BD]⟩)
    hP (b :: rest)
  have hMr : BD (M ++ rb (2 * t + 1) ++ [d] ++ b :: rest) :=
    BD_append.mpr ⟨BD_append.mpr ⟨BD_append.mpr ⟨hMB, BD_rb _⟩, by simp [BD]⟩,
      BD_cons.mpr ⟨by decide, hrest⟩⟩
  obtain ⟨pre, W, hW, hpre, h3⟩ := cyc2 q x hx P0 hMr
  have hW' : EvenTok (W ++ M ++ rb (2 * t)) :=
    (hW.append (hMdef ▸ EvenTok.mark_flat _)).append (EvenTok.rb2 t)
  have h4 := restore hW' (P0 ++ pre) (b :: d :: (b :: rest ++ outPc q x))
  have h5 := fin3 (P0 ++ pre ++ (W ++ M ++ rb (2 * t)).map erase) (b :: rest ++ outPc q x)
  have e0 : P0 ++ encPc q x ++ flat (g0 :: gs) = P0 ++ encPc q x ++ grp g0 ++ flat gs := by
    rw [flat_cons]; simp
  have e1 : P0 ++ encPc q x ++ M ++ rb (2 * t + 1) ++ [d] =
      P0 ++ encPc q x ++ (M ++ rb (2 * t + 1) ++ [d]) := by simp
  have e2 : W ++ (M ++ rb (2 * t + 1) ++ [d] ++ b :: rest) ++ outPc q x =
      (W ++ M ++ rb (2 * t)) ++ b :: d :: (b :: rest ++ outPc q x) := by
    rw [rb_succ]; simp
  have e3 : P0 ++ pre ++ (W ++ M ++ rb (2 * t)).map erase ++ [c, c] =
      P0 ++ encPc q x ++ flat (g0 :: gs) ++ rc (2 * t + 2) := by
    rw [← hpre, ← hMdef, List.map_append, List.map_append, erase_mark (CD_flat _), map_erase_rb,
      show 2 * t + 2 = 2 * t + 1 + 1 by omega, rc_succ, rc_succ]
    simp
  rw [e0] at *
  refine rtrans1 (Reach.refl _) (h1.trans ?_)
  rw [e1]
  exact h2.trans (h3.trans ((Reach.of_eq (by rw [e2])).trans (h4.trans (h5.trans
    (Reach.of_eq (by rw [e3]))))))

/-- **停止**: 索引が左の領域をすべて使い切り、H = bccbc に達すると、(u5, b) で止まる。 -/
theorem haltcyc (r : Nat) (gs : List (Nat × Nat)) (j : Nat) (rest : List Sy) :
    Reach1 (K u1 (Hs ++ rd r ++ flat gs) (rb (j + gs.length + 1) ++ d :: rest))
      (K u5 [] ([b, b, b, b, c] ++ rd r ++ flat gs ++ rc (gs.length + 1) ++ rb j ++ d :: rest)) := by
  have h1 := C1 rest gs (Hs ++ rd r) [] 0 j CD_nil
  have h2 := GH r (Q := flat gs ++ []) (by simpa using CD_flat gs) (0 + gs.length) j rest
  have e : K u1 (Hs ++ rd r ++ flat gs) (rb (j + gs.length + 1) ++ d :: rest) =
      Acfg (Hs ++ rd r ++ flat gs) [] 0 (j + gs.length + 1) rest := by simp [Acfg]
  rw [e]
  exact rtrans1 h1 (h2.trans (Reach.of_eq (by simp)))

end UTM.NW93
