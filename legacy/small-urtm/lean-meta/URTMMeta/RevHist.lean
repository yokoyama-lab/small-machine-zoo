/-
  **1 テープ五つ組 TM の可逆化**（履歴トラック方式。停止の一致だけを保ち、ゴミ＝履歴は消さない）。

  任意の五つ組表 `src`（`find?` の先頭一致で意味を与える。決定性は仮定しない）から、
  **決定的かつ可逆（Morita Def. 5.3/5.4 の字義）な五つ組表 `revT src`** を作り、
    `ZHalts src z ↔ ZHalts (revT src) (encT z)`
  を示す（z のテープの記号が `src` の記号か空白であること）。`encT` は原始再帰的。

  **構成**（Bennett 1973 の履歴を 1 テープの第 2 トラックに置いたもの）。
  セルの記号は 3 トラック ⟨b, h, m⟩（`cell`）:
    b = 模倣するテープの記号、h = 履歴トラック（0 = 空白、1 = 終端 END、それ以外 = 履歴の 1 項）、
    m = 印（0 = なし、それ以外 = 「ここが模倣中のヘッド。戻ったら状態 q・方向 d で再開」）。
  END はつねに模倣中のヘッドより右にある（ヘッドは 1 周期に高々 1 右へ、END はちょうど 1 右へ進む）。
  模倣の 1 歩（src の規則 r = [p, s, t, d, q]、直前の方向 d'）:
    START  sim(p,d') で ⟨s,h,0⟩ を読み、⟨t,h,mk(q,d)⟩ を書いて右へ、out(p,s,d') へ
    OUT    out(p,s,d') は ⟨b,h,0⟩（h ≠ END）を書き戻して右へ進み続ける
    DEP    out(p,s,d') が ⟨b,END,0⟩ を読んだら、⟨b,[p,s,d'],0⟩（履歴の 1 項）を書いて右へ、plant へ
    PLANT  plant は ⟨b,0,0⟩ を ⟨b,END,0⟩ にして左へ、back へ
    BACK   back は ⟨b,h,0⟩（h ≠ END）を書き戻して左へ進み続ける
    LAND   back が印つきの ⟨t,h,mk(q,d)⟩ を読んだら、印を消して d へ動き、sim(q,d) へ
  失われる情報 (p, s, d') は DEP で履歴に書かれる。これで次状態ごとに方向が 1 つに決まり、
  書く記号から規則が 1 つに決まる（`revT_rev`）。
-/
import URTMMeta.Morita

namespace URTM.Meta
open URTM URTM.TwoState StateTransition

/-! ### 記号と状態の符号 -/

/-- セル ⟨b, h, m⟩。空白 ⟨0, 0, 0⟩ は 0。 -/
def cell (b h m : ℕ) : ℕ := Nat.pair b (Nat.pair h m)

/-- 履歴の 1 項 [p, s, d']（直前の状態・読んだ記号・その前の移動方向）。空白 0 と END 1 を避ける。 -/
def hEnt (p s dd : ℕ) : ℕ := Nat.pair p (Nat.pair s dd) + 2

/-- 印 mk(q, d): 戻ったら状態 q で方向 d へ。0（印なし）を避ける。 -/
def mk (q dd : ℕ) : ℕ := Nat.pair q dd + 1

/-- 状態: 模倣 sim(p, d')（d' = 直前の移動方向）。 -/
def sSim (p dd : ℕ) : ℕ := Nat.pair 0 (Nat.pair p dd)
/-- 状態: 履歴 [p, s, d'] を運んで右へ。 -/
def sOut (p s dd : ℕ) : ℕ := Nat.pair 1 (Nat.pair p (Nat.pair s dd))
/-- 状態: END を 1 つ右へ植える。 -/
def sPlant : ℕ := Nat.pair 2 0
/-- 状態: 印まで左へ戻る。 -/
def sBack : ℕ := Nat.pair 3 0

@[simp] theorem cell_inj {b h m b' h' m' : ℕ} :
    cell b h m = cell b' h' m' ↔ b = b' ∧ h = h' ∧ m = m' := by
  simp [cell, Nat.pair_eq_pair]

theorem cell_zero : cell 0 0 0 = 0 := rfl

@[simp] theorem hEnt_inj {p s d p' s' d' : ℕ} :
    hEnt p s d = hEnt p' s' d' ↔ p = p' ∧ s = s' ∧ d = d' := by
  simp [hEnt, Nat.pair_eq_pair]

@[simp] theorem hEnt_ne_one {p s d : ℕ} : hEnt p s d ≠ 1 := by unfold hEnt; omega
@[simp] theorem hEnt_ne_zero {p s d : ℕ} : hEnt p s d ≠ 0 := by unfold hEnt; omega

@[simp] theorem mk_inj {q d q' d' : ℕ} : mk q d = mk q' d' ↔ q = q' ∧ d = d' := by
  simp [mk, Nat.pair_eq_pair]

@[simp] theorem mk_ne_zero {q d : ℕ} : mk q d ≠ 0 := by unfold mk; omega
@[simp] theorem zero_ne_mk {q d : ℕ} : 0 ≠ mk q d := fun h => mk_ne_zero h.symm

@[simp] theorem sSim_inj {p d p' d' : ℕ} : sSim p d = sSim p' d' ↔ p = p' ∧ d = d' := by
  simp [sSim, Nat.pair_eq_pair]

@[simp] theorem sOut_inj {p s d p' s' d' : ℕ} :
    sOut p s d = sOut p' s' d' ↔ p = p' ∧ s = s' ∧ d = d' := by
  simp [sOut, Nat.pair_eq_pair]

@[simp] theorem sSim_ne_sOut {p d p' s' d' : ℕ} : sSim p d ≠ sOut p' s' d' := by
  simp [sSim, sOut, Nat.pair_eq_pair]
@[simp] theorem sOut_ne_sSim {p d p' s' d' : ℕ} : sOut p' s' d' ≠ sSim p d :=
  fun h => sSim_ne_sOut h.symm
@[simp] theorem sSim_ne_sPlant {p d : ℕ} : sSim p d ≠ sPlant := by
  simp [sSim, sPlant, Nat.pair_eq_pair]
@[simp] theorem sPlant_ne_sSim {p d : ℕ} : sPlant ≠ sSim p d := fun h => sSim_ne_sPlant h.symm
@[simp] theorem sSim_ne_sBack {p d : ℕ} : sSim p d ≠ sBack := by
  simp [sSim, sBack, Nat.pair_eq_pair]
@[simp] theorem sBack_ne_sSim {p d : ℕ} : sBack ≠ sSim p d := fun h => sSim_ne_sBack h.symm
@[simp] theorem sOut_ne_sPlant {p s d : ℕ} : sOut p s d ≠ sPlant := by
  simp [sOut, sPlant, Nat.pair_eq_pair]
@[simp] theorem sPlant_ne_sOut {p s d : ℕ} : sPlant ≠ sOut p s d := fun h => sOut_ne_sPlant h.symm
@[simp] theorem sOut_ne_sBack {p s d : ℕ} : sOut p s d ≠ sBack := by
  simp [sOut, sBack, Nat.pair_eq_pair]
@[simp] theorem sBack_ne_sOut {p s d : ℕ} : sBack ≠ sOut p s d := fun h => sOut_ne_sBack h.symm
@[simp] theorem sPlant_ne_sBack : sPlant ≠ sBack := by
  simp [sPlant, sBack, Nat.pair_eq_pair]
@[simp] theorem sBack_ne_sPlant : sBack ≠ sPlant := fun h => sPlant_ne_sBack h.symm

theorem dnum_inj {d d' : Dir} (h : dnum d = dnum d') : d = d' := by
  cases d <;> cases d' <;> simp_all [dnum]

/-! ### 元の表から取り出すもの -/

/-- 元の表の規則のうち、`find?` の先頭一致で実際に使われるもの（重複なし・(p, s) ごとに高々 1 本）。 -/
def keys (src : List Quint) : List Quint :=
  src.dedup.filter fun r => decide (find? src r.p r.s = some r)

theorem mem_keys {src : List Quint} {r : Quint} :
    r ∈ keys src ↔ r ∈ src ∧ find? src r.p r.s = some r := by
  simp [keys, List.mem_filter, List.mem_dedup]

theorem keys_unique {src : List Quint} {r r' : Quint} (h : r ∈ keys src) (h' : r' ∈ keys src)
    (hp : r.p = r'.p) (hs : r.s = r'.s) : r = r' := by
  have a := (mem_keys.mp h).2
  have b := (mem_keys.mp h').2
  rw [hp, hs, b] at a
  exact (Option.some.inj a).symm

theorem find_mem_keys {src : List Quint} {p s : ℕ} {r : Quint} (h : find? src p s = some r) :
    r ∈ keys src := by
  obtain ⟨hr, hp, hs⟩ := find?_spec h
  exact mem_keys.mpr ⟨hr, by rw [hp, hs]; exact h⟩

/-- 模倣するテープの記号（空白と、表の読む・書く記号）。 -/
def syms (src : List Quint) : List ℕ := 0 :: symsOf src

/-- 履歴トラックの END 以外の値（空白と、履歴の項）。 -/
def hs (src : List Quint) : List ℕ :=
  0 :: (keys src).flatMap fun r => [Dir.L, Dir.Z, Dir.R].map fun d => hEnt r.p r.s (dnum d)

theorem zero_mem_syms {src : List Quint} : 0 ∈ syms src := List.mem_cons_self ..
theorem zero_mem_hs {src : List Quint} : 0 ∈ hs src := List.mem_cons_self ..

theorem t_mem_syms {src : List Quint} {r : Quint} (hr : r ∈ src) : r.t ∈ syms src :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)

theorem ne_one_of_mem_hs {src : List Quint} {h : ℕ} (hh : h ∈ hs src) : h ≠ 1 := by
  simp only [hs, List.mem_cons, List.mem_flatMap, List.mem_map] at hh
  rcases hh with rfl | ⟨r, _, d, _, rfl⟩ <;> simp

theorem hEnt_mem_hs {src : List Quint} {r : Quint} (hr : r ∈ keys src) (d : Dir) :
    hEnt r.p r.s (dnum d) ∈ hs src := by
  simp only [hs, List.mem_cons, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨r, hr, d, by cases d <;> simp, rfl⟩

/-! ### 可逆化した表 -/

def qStart (r : Quint) (d : Dir) (h : ℕ) : Quint :=
  ⟨sSim r.p (dnum d), cell r.s h 0, cell r.t h (mk r.q (dnum r.d)), .R, sOut r.p r.s (dnum d)⟩
def qOut (r : Quint) (d : Dir) (b h : ℕ) : Quint :=
  ⟨sOut r.p r.s (dnum d), cell b h 0, cell b h 0, .R, sOut r.p r.s (dnum d)⟩
def qDep (r : Quint) (d : Dir) (b : ℕ) : Quint :=
  ⟨sOut r.p r.s (dnum d), cell b 1 0, cell b (hEnt r.p r.s (dnum d)) 0, .R, sPlant⟩
def qPlant (b : ℕ) : Quint := ⟨sPlant, cell b 0 0, cell b 1 0, .L, sBack⟩
def qBack (b h : ℕ) : Quint := ⟨sBack, cell b h 0, cell b h 0, .L, sBack⟩
def qLand (r : Quint) (h : ℕ) : Quint :=
  ⟨sBack, cell r.t h (mk r.q (dnum r.d)), cell r.t h 0, r.d, sSim r.q (dnum r.d)⟩

/-- 規則の一覧（重複を含みうる）。 -/
def revRaw (src : List Quint) : List Quint :=
  ((keys src).flatMap fun r => [Dir.L, Dir.Z, Dir.R].flatMap fun d => (hs src).map (qStart r d)) ++
  ((keys src).flatMap fun r => [Dir.L, Dir.Z, Dir.R].flatMap fun d =>
    (syms src).flatMap fun b => (hs src).map (qOut r d b)) ++
  ((keys src).flatMap fun r => [Dir.L, Dir.Z, Dir.R].flatMap fun d => (syms src).map (qDep r d)) ++
  (syms src).map qPlant ++
  ((syms src).flatMap fun b => (hs src).map (qBack b)) ++
  ((keys src).flatMap fun r => (hs src).map (qLand r))

/-- **可逆化した五つ組表**。 -/
def revT (src : List Quint) : List Quint := (revRaw src).dedup

theorem mem_dirs (d : Dir) : d ∈ [Dir.L, Dir.Z, Dir.R] := by cases d <;> simp

theorem revT_cases {src : List Quint} {q : Quint} (hq : q ∈ revT src) :
    (∃ r ∈ keys src, ∃ d, ∃ h ∈ hs src, q = qStart r d h) ∨
    (∃ r ∈ keys src, ∃ d, ∃ b ∈ syms src, ∃ h ∈ hs src, q = qOut r d b h) ∨
    (∃ r ∈ keys src, ∃ d, ∃ b ∈ syms src, q = qDep r d b) ∨
    (∃ b ∈ syms src, q = qPlant b) ∨
    (∃ b ∈ syms src, ∃ h ∈ hs src, q = qBack b h) ∨
    (∃ r ∈ keys src, ∃ h ∈ hs src, q = qLand r h) := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map] at hq
  rcases hq with (((((⟨r, hr, d, -, h, hh, rfl⟩ | ⟨r, hr, d, -, b, hb, h, hh, rfl⟩) |
    ⟨r, hr, d, -, b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | ⟨b, hb, h, hh, rfl⟩) | ⟨r, hr, h, hh, rfl⟩)
  · exact Or.inl ⟨r, hr, d, h, hh, rfl⟩
  · exact Or.inr (Or.inl ⟨r, hr, d, b, hb, h, hh, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨r, hr, d, b, hb, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, h, hh, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, h, hh, rfl⟩))))

theorem qStart_mem {src : List Quint} {r : Quint} (hr : r ∈ keys src) (d : Dir) {h : ℕ}
    (hh : h ∈ hs src) : qStart r d h ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨r, hr, d, mem_dirs d, h, hh, rfl⟩))))

theorem qOut_mem {src : List Quint} {r : Quint} (hr : r ∈ keys src) (d : Dir) {b h : ℕ}
    (hb : b ∈ syms src) (hh : h ∈ hs src) : qOut r d b h ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, d, mem_dirs d, b, hb, h, hh, rfl⟩))))

theorem qDep_mem {src : List Quint} {r : Quint} (hr : r ∈ keys src) (d : Dir) {b : ℕ}
    (hb : b ∈ syms src) : qDep r d b ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, d, mem_dirs d, b, hb, rfl⟩)))

theorem qPlant_mem {src : List Quint} {b : ℕ} (hb : b ∈ syms src) : qPlant b ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨b, hb, rfl⟩))

theorem qBack_mem {src : List Quint} {b h : ℕ} (hb : b ∈ syms src) (hh : h ∈ hs src) :
    qBack b h ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inr ⟨b, hb, h, hh, rfl⟩)

theorem qLand_mem {src : List Quint} {r : Quint} (hr : r ∈ keys src) {h : ℕ} (hh : h ∈ hs src) :
    qLand r h ∈ revT src := by
  simp only [revT, revRaw, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨r, hr, h, hh, rfl⟩

/-! ### 決定性と可逆性 -/

theorem allPairs_iff (f : Quint → Quint → Bool) (l : List Quint) :
    allPairs f l = true ↔ l.Pairwise (fun a b => f a b = true) := by
  induction l with
  | nil => simp [allPairs]
  | cons x xs ih => simp [allPairs, List.pairwise_cons, ih, List.all_eq_true]

theorem allPairs_of_nodup {f : Quint → Quint → Bool} {l : List Quint} (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → f a b = true) : allPairs f l = true :=
  (allPairs_iff f l).mpr (hl.pairwise_of_forall_ne h)

/-- 現状態と読む記号が同じ規則は同じ。 -/
theorem revT_det (src : List Quint) :
    ∀ a ∈ revT src, ∀ b ∈ revT src, a.p = b.p → a.s = b.s → a = b := by
  intro a ha b hb hp hs
  rcases revT_cases ha with ⟨r, hr, d, h, hh, rfl⟩ | ⟨r, hr, d, x, hx, h, hh, rfl⟩ |
    ⟨r, hr, d, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, h, hh, rfl⟩ | ⟨r, hr, h, hh, rfl⟩ <;>
  rcases revT_cases hb with ⟨r', hr', d', h', hh', rfl⟩ | ⟨r', hr', d', x', hx', h', hh', rfl⟩ |
    ⟨r', hr', d', x', hx', rfl⟩ | ⟨x', hx', rfl⟩ | ⟨x', hx', h', hh', rfl⟩ | ⟨r', hr', h', hh', rfl⟩ <;>
  simp only [qStart, qOut, qDep, qPlant, qBack, qLand, sSim_inj, sOut_inj, cell_inj,
    sSim_ne_sOut, sOut_ne_sSim, sSim_ne_sPlant, sPlant_ne_sSim, sSim_ne_sBack, sBack_ne_sSim,
    sOut_ne_sPlant, sPlant_ne_sOut, sOut_ne_sBack, sBack_ne_sOut, sPlant_ne_sBack, sBack_ne_sPlant,
    mk_ne_zero, zero_ne_mk, and_false, and_true] at hp hs ⊢
  -- START × START: 元の規則は (p, s) で決まる
  · obtain rfl := keys_unique hr hr' hp.1 hs.1
    rw [dnum_inj hp.2, hs.2]
  -- OUT × OUT
  · rw [hp.1, hp.2.1, hp.2.2, hs.1, hs.2]
  -- OUT × DEP、DEP × OUT: 履歴トラックの END は hs に無い
  · exact absurd hs.2 (ne_one_of_mem_hs hh)
  · exact absurd hs.2.symm (ne_one_of_mem_hs hh')
  -- DEP × DEP
  · rw [hp.1, hp.2.1, hp.2.2, hs]
  -- PLANT × PLANT
  · rw [hs]
  -- BACK × BACK
  · rw [hs.1, hs.2]
  -- LAND × LAND
  · obtain ⟨h1, h2, h3⟩ := hs
    obtain ⟨h4, h5⟩ := mk_inj.mp h3
    rw [h1, h2, h4, dnum_inj h5]

/-- **可逆性の核**: 次状態が同じ規則は方向が同じで、さらに書く記号も同じなら同じ規則。 -/
theorem revT_rev (src : List Quint) :
    ∀ a ∈ revT src, ∀ b ∈ revT src, a.q = b.q → a.d = b.d ∧ (a.t = b.t → a = b) := by
  intro a ha b hb hq
  rcases revT_cases ha with ⟨r, hr, d, h, hh, rfl⟩ | ⟨r, hr, d, x, hx, h, hh, rfl⟩ |
    ⟨r, hr, d, x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, h, hh, rfl⟩ | ⟨r, hr, h, hh, rfl⟩ <;>
  rcases revT_cases hb with ⟨r', hr', d', h', hh', rfl⟩ | ⟨r', hr', d', x', hx', h', hh', rfl⟩ |
    ⟨r', hr', d', x', hx', rfl⟩ | ⟨x', hx', rfl⟩ | ⟨x', hx', h', hh', rfl⟩ | ⟨r', hr', h', hh', rfl⟩ <;>
  simp only [qStart, qOut, qDep, qPlant, qBack, qLand, sSim_inj, sOut_inj, cell_inj, hEnt_inj,
    sSim_ne_sOut, sOut_ne_sSim, sSim_ne_sPlant, sPlant_ne_sSim, sSim_ne_sBack, sBack_ne_sSim,
    sOut_ne_sPlant, sPlant_ne_sOut, sOut_ne_sBack, sBack_ne_sOut, sPlant_ne_sBack, sBack_ne_sPlant,
    mk_ne_zero, zero_ne_mk, and_false, and_true, true_and, false_implies] at hq ⊢
  -- START × START
  · obtain rfl := keys_unique hr hr' hq.1 hq.2.1
    rintro ⟨-, h2, -⟩
    rw [dnum_inj hq.2.2, h2]
  -- OUT × OUT
  · rintro ⟨h1, h2⟩
    rw [hq.1, hq.2.1, hq.2.2, h1, h2]
  -- DEP × DEP: 書く記号に履歴の項 [p, s, d'] が載る
  · rintro ⟨h1, ⟨h2, h3, h4⟩⟩
    rw [h1, h2, h3, h4]
  -- PLANT × PLANT
  · intro h1
    rw [h1]
  -- PLANT × BACK、BACK × PLANT: 書く END は hs に無い
  · rintro ⟨-, h2⟩
    exact absurd h2.symm (ne_one_of_mem_hs hh')
  · rintro ⟨-, h2⟩
    exact absurd h2 (ne_one_of_mem_hs hh)
  -- BACK × BACK
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
  -- LAND × LAND: 次状態 sim(q, d) が方向 d を持つ
  · refine ⟨dnum_inj hq.2, ?_⟩
    rintro ⟨h1, h2⟩
    rw [h1, h2, hq.1, dnum_inj hq.2]

theorem revT_deterministic (src : List Quint) : deterministic (revT src) = true :=
  allPairs_of_nodup (List.nodup_dedup _) fun a ha b hb hne => by
    unfold detPair
    by_contra hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_or,
      not_not] at hc
    exact hne (revT_det src a ha b hb hc.1 hc.2)

/-- **可逆化した表は可逆**（Morita Def. 5.4 の字義、本体の `reversible`）。 -/
theorem revT_reversible (src : List Quint) : reversible (revT src) = true :=
  allPairs_of_nodup (List.nodup_dedup _) fun a ha b hb hne => by
    unfold revPair
    by_cases hq : a.q = b.q
    · obtain ⟨hd, ht⟩ := revT_rev src a ha b hb hq
      have ht' : a.t ≠ b.t := fun e => hne (ht e)
      simp [hd, ht']
    · simp [hq]

/-! ### 表引きと 1 歩 -/

theorem find?_of_mem {T : List Quint}
    (hdet : ∀ a ∈ T, ∀ b ∈ T, a.p = b.p → a.s = b.s → a = b) {r : Quint} (hr : r ∈ T) :
    find? T r.p r.s = some r := by
  cases h : find? T r.p r.s with
  | none =>
    unfold find? at h
    have := List.find?_eq_none.mp h r hr
    simp at this
  | some r' =>
    obtain ⟨hr', hp, hs⟩ := find?_spec h
    rw [hdet r' hr' r hr hp hs]

theorem find?_none_of {T : List Quint} {p s : ℕ} (h : ∀ r ∈ T, r.p = p → r.s = s → False) :
    find? T p s = none := by
  unfold find?
  rw [List.find?_eq_none]
  intro r hr
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  exact fun hp hs => h r hr hp hs

theorem find?_some_of_mem {T : List Quint} {r : Quint} (hr : r ∈ T) :
    ∃ r', find? T r.p r.s = some r' := by
  cases h : find? T r.p r.s with
  | none =>
    unfold find? at h
    have := List.find?_eq_none.mp h r hr
    simp at this
  | some r' => exact ⟨r', rfl⟩

theorem qstep_some {T : List Quint} {c : QConf} {r : Quint}
    (h : find? T c.st (c.tape c.pos) = some r) :
    qstep T c = some ⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ := by
  unfold qstep; rw [h]

theorem qstep_none {T : List Quint} {c : QConf} (h : find? T c.st (c.tape c.pos) = none) :
    qstep T c = none := by
  unfold qstep; rw [h]

theorem revT_step {src : List Quint} {c : QConf} {r : Quint} (hr : r ∈ revT src)
    (hp : c.st = r.p) (hs : c.tape c.pos = r.s) :
    qstep (revT src) c = some ⟨r.q, move r.d c.pos, write c.tape c.pos r.t⟩ := by
  apply qstep_some
  rw [hp, hs]
  exact find?_of_mem (revT_det src) hr

/-! ### テープの書き換え（3 トラックの見方） -/

theorem wr_at (f : ℤ → ℕ) (y : ℤ) (v : ℕ) : write f y v y = v := by
  simp [write]

theorem wr_off (f : ℤ → ℕ) {y z : ℤ} (v : ℕ) (h : z ≠ y) : write f y v z = f z := by
  simp [write, h]

theorem wr_same {f : ℤ → ℕ} {y : ℤ} {v : ℕ} (h : f y = v) : write f y v = f := by
  funext i
  by_cases hi : i = y
  · rw [hi, wr_at, h]
  · rw [wr_off f v hi]

theorem wr_wr (f : ℤ → ℕ) (y : ℤ) (a b : ℕ) : write (write f y a) y b = write f y b := by
  funext i
  by_cases hi : i = y
  · rw [hi, wr_at, wr_at]
  · rw [wr_off _ _ hi, wr_off _ _ hi, wr_off _ _ hi]

/-- 3 トラックのテープ。 -/
def cell3 (σ H M : ℤ → ℕ) : ℤ → ℕ := fun y => cell (σ y) (H y) (M y)

theorem wr_cell3 (σ H M : ℤ → ℕ) (y : ℤ) (a b c : ℕ) :
    write (cell3 σ H M) y (cell a b c) = cell3 (write σ y a) (write H y b) (write M y c) := by
  funext i
  by_cases hi : i = y
  · rw [hi]; simp [cell3, wr_at]
  · simp [cell3, wr_off _ _ hi]

/-! ### 走査のループ -/

/-- 右へ、読んだ記号を書き戻しながら n セル進む。 -/
theorem loopR {src : List Quint} {st : ℕ} {τ : ℤ → ℕ} (x : ℤ) :
    ∀ n : ℕ, (∀ i : ℕ, i < n → (⟨st, τ (x + i), τ (x + i), .R, st⟩ : Quint) ∈ revT src) →
      Reaches (qstep (revT src)) ⟨st, x, τ⟩ ⟨st, x + n, τ⟩
  | 0, _ => by simp only [Nat.cast_zero, add_zero]; exact Relation.ReflTransGen.refl
  | n + 1, h => by
    refine Relation.ReflTransGen.tail (loopR x n fun i hi => h i (by omega)) ?_
    show qstep (revT src) ⟨st, x + n, τ⟩ = some ⟨st, x + ↑(n + 1), τ⟩
    rw [revT_step (h n (by omega)) rfl rfl]
    simp only [move, wr_same rfl]
    push_cast; rw [add_assoc]

/-- 左へ、読んだ記号を書き戻しながら n セル進む。 -/
theorem loopL {src : List Quint} {st : ℕ} {τ : ℤ → ℕ} (x : ℤ) :
    ∀ n : ℕ, (∀ i : ℕ, i < n → (⟨st, τ (x - i), τ (x - i), .L, st⟩ : Quint) ∈ revT src) →
      Reaches (qstep (revT src)) ⟨st, x, τ⟩ ⟨st, x - n, τ⟩
  | 0, _ => by simp only [Nat.cast_zero, sub_zero]; exact Relation.ReflTransGen.refl
  | n + 1, h => by
    refine Relation.ReflTransGen.tail (loopL x n fun i hi => h i (by omega)) ?_
    show qstep (revT src) ⟨st, x - n, τ⟩ = some ⟨st, x - ↑(n + 1), τ⟩
    rw [revT_step (h n (by omega)) rfl rfl]
    simp only [move, wr_same rfl]
    push_cast; rw [sub_sub]

theorem reaches_of_step {T : List Quint} {a b : QConf} (h : qstep T a = some b) :
    Reaches (qstep T) a b := Relation.ReflTransGen.single h

/-! ### 模倣の対応と 1 周期 -/

/-- 元の配置 c と、可逆化した表の配置 c' の対応。c' はヘッドの位置と状態（に直前の方向を添えたもの）を
    共有し、テープは ⟨c のテープ, 履歴 H, 印なし⟩。END は位置 c.pos + 1 + k（ヘッドより右）にあり、
    それより左の履歴は END 以外、右は空白。模倣するテープの記号は `syms src` に入っている。 -/
def SRel (src : List Quint) (c c' : QConf) : Prop :=
  ∃ (d : Dir) (k : ℕ) (H : ℤ → ℕ), c'.st = sSim c.st (dnum d) ∧ c'.pos = c.pos ∧
    c'.tape = cell3 c.tape H (fun _ => 0) ∧ H (c.pos + 1 + k) = 1 ∧
    (∀ y, y < c.pos + 1 + k → H y ∈ hs src) ∧ (∀ y, c.pos + 1 + k < y → H y = 0) ∧
    (∀ y, c.tape y ∈ syms src)

/-- 1 周期のあとの、ヘッドから END までの距離（− 1）。 -/
def kNext : Dir → ℕ → ℕ
  | .L, k => k + 2
  | .Z, k => k + 1
  | .R, k => k

theorem move_kNext (d : Dir) (x : ℤ) (k : ℕ) :
    move d x + 1 + (kNext d k : ℕ) = x + 1 + k + 1 := by
  cases d <;> simp only [move, kNext] <;> push_cast <;> omega

/-- **1 周期**: 元の表が 1 歩進むなら、可逆化した表は START・OUT*・DEP・PLANT・BACK*・LAND の
    1 歩以上で、対応する配置に着く。 -/
theorem sim_step {src : List Quint} {p : ℕ} {x : ℤ} {σ H : ℤ → ℕ} {d : Dir} {k : ℕ} {r : Quint}
    (hE : H (x + 1 + k) = 1) (hlt : ∀ y, y < x + 1 + k → H y ∈ hs src)
    (hgt : ∀ y, x + 1 + k < y → H y = 0) (hsym : ∀ y, σ y ∈ syms src)
    (hr : find? src p (σ x) = some r) :
    ∃ c₂, SRel src ⟨r.q, move r.d x, write σ x r.t⟩ c₂ ∧
      Reaches₁ (qstep (revT src)) ⟨sSim p (dnum d), x, cell3 σ H (fun _ => 0)⟩ c₂ := by
  obtain ⟨hrm, hp, hsx⟩ := find?_spec hr
  have hk : r ∈ keys src := find_mem_keys hr
  subst hp
  have hhx : H x ∈ hs src := hlt x (by omega)
  have hρ : hEnt r.p r.s (dnum d) ∈ hs src := hEnt_mem_hs hk d
  -- 書き換わったトラック
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = write σ x r.t := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = write (fun _ : ℤ => (0 : ℕ)) x (mk r.q (dnum r.d)) := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ H₂, H₂ = write H (x + 1 + k) (hEnt r.p r.s (dnum d)) := ⟨_, rfl⟩
  obtain ⟨H₃, hH₃⟩ : ∃ H₃, H₃ = write H₂ (x + 1 + k + 1) 1 := ⟨_, rfl⟩
  have eσ : ∀ y, y ≠ x → σ' y = σ y := fun y hy => by rw [hσ']; exact wr_off σ _ hy
  have eM : ∀ y, y ≠ x → M₁ y = 0 := fun y hy => by rw [hM₁]; exact wr_off _ _ hy
  -- 1. START: 模倣の 1 歩を書き、印 mk(q, d) を付けて右へ
  have s1 : qstep (revT src) ⟨sSim r.p (dnum d), x, cell3 σ H (fun _ => 0)⟩ =
      some ⟨sOut r.p r.s (dnum d), x + 1, cell3 σ' H M₁⟩ := by
    rw [revT_step (qStart_mem hk d hhx) rfl (by simp [cell3, qStart, hsx])]
    simp only [qStart, move]
    rw [wr_cell3, wr_same (f := H) (y := x) rfl, ← hσ', ← hM₁]
  -- 2. OUT: END まで右へ
  have s2 : Reaches (qstep (revT src)) ⟨sOut r.p r.s (dnum d), x + 1, cell3 σ' H M₁⟩
      ⟨sOut r.p r.s (dnum d), x + 1 + k, cell3 σ' H M₁⟩ := by
    refine loopR (x + 1) k fun i hi => ?_
    have hy : x + 1 + (i : ℤ) ≠ x := by omega
    simp only [cell3, eσ _ hy, eM _ hy]
    exact qOut_mem hk d (hsym _) (hlt _ (by omega))
  -- 3. DEP: END を履歴の項 [p, s, d'] に書き換えて右へ
  have hxe : x + 1 + (k : ℤ) ≠ x := by omega
  have s3 : qstep (revT src) ⟨sOut r.p r.s (dnum d), x + 1 + k, cell3 σ' H M₁⟩ =
      some ⟨sPlant, x + 1 + k + 1, cell3 σ' H₂ M₁⟩ := by
    rw [revT_step (qDep_mem hk d (hsym (x + 1 + k))) rfl
      (by simp [cell3, qDep, eσ _ hxe, eM _ hxe, hE])]
    simp only [qDep, move]
    rw [wr_cell3, ← hH₂, wr_same (eσ _ hxe), wr_same (eM _ hxe)]
  -- 4. PLANT: 1 つ右に END を植えて左へ
  have hxe1 : x + 1 + (k : ℤ) + 1 ≠ x := by omega
  have s4 : qstep (revT src) ⟨sPlant, x + 1 + k + 1, cell3 σ' H₂ M₁⟩ =
      some ⟨sBack, x + 1 + k, cell3 σ' H₃ M₁⟩ := by
    have hH2 : H₂ (x + 1 + k + 1) = 0 := by
      rw [hH₂, wr_off _ _ (by omega)]; exact hgt _ (by omega)
    rw [revT_step (qPlant_mem (hsym (x + 1 + k + 1))) rfl
      (by simp [cell3, qPlant, eσ _ hxe1, eM _ hxe1, hH2])]
    simp only [qPlant, move, add_sub_cancel_right]
    rw [wr_cell3, ← hH₃, wr_same (eσ _ hxe1), wr_same (eM _ hxe1)]
  -- 5. BACK: 印まで左へ
  have s5 : Reaches (qstep (revT src)) ⟨sBack, x + 1 + k, cell3 σ' H₃ M₁⟩
      ⟨sBack, x, cell3 σ' H₃ M₁⟩ := by
    have := loopL (src := src) (st := sBack) (τ := cell3 σ' H₃ M₁) (x + 1 + k) (k + 1)
      fun i hi => by
        have hy : x + 1 + (k : ℤ) - i ≠ x := by omega
        have hy1 : x + 1 + (k : ℤ) - i ≠ x + 1 + k + 1 := by omega
        simp only [cell3, eσ _ hy, eM _ hy, hH₃, wr_off _ _ hy1]
        refine qBack_mem (hsym _) ?_
        rw [hH₂]
        by_cases he : x + 1 + (k : ℤ) - i = x + 1 + k
        · rw [he, wr_at]; exact hρ
        · rw [wr_off _ _ he]; exact hlt _ (by omega)
    have e : x + 1 + (k : ℤ) - ↑(k + 1) = x := by push_cast; omega
    rw [e] at this
    exact this
  -- 6. LAND: 印を消して、元の規則の方向 d へ動き、sim(q, d) へ
  have hσx : σ' x = r.t := by rw [hσ', wr_at]
  have hH3x : H₃ x = H x := by rw [hH₃, hH₂, wr_off _ _ (by omega), wr_off _ _ (by omega)]
  have hMx : M₁ x = mk r.q (dnum r.d) := by rw [hM₁, wr_at]
  have s6 : qstep (revT src) ⟨sBack, x, cell3 σ' H₃ M₁⟩ =
      some ⟨sSim r.q (dnum r.d), move r.d x, cell3 σ' H₃ (fun _ => 0)⟩ := by
    rw [revT_step (qLand_mem hk hhx) rfl (by simp [cell3, qLand, hH3x, hσx, hMx])]
    simp only [qLand]
    rw [wr_cell3, wr_same hσx, wr_same hH3x, hM₁, wr_wr, wr_same (f := fun _ : ℤ => (0 : ℕ)) rfl]
  refine ⟨⟨sSim r.q (dnum r.d), move r.d x, cell3 σ' H₃ (fun _ => 0)⟩, ?_, ?_⟩
  · refine ⟨r.d, kNext r.d k, H₃, rfl, rfl, by rw [hσ'], ?_, ?_, ?_, ?_⟩
    · show H₃ (move r.d x + 1 + (kNext r.d k : ℕ)) = 1
      rw [move_kNext, hH₃, wr_at]
    · intro y hy
      change y < move r.d x + 1 + (kNext r.d k : ℕ) at hy
      rw [move_kNext] at hy
      rw [hH₃, wr_off _ _ (by omega), hH₂]
      by_cases he : y = x + 1 + k
      · rw [he, wr_at]; exact hρ
      · rw [wr_off _ _ he]; exact hlt _ (by omega)
    · intro y hy
      change move r.d x + 1 + (kNext r.d k : ℕ) < y at hy
      rw [move_kNext] at hy
      rw [hH₃, wr_off _ _ (by omega), hH₂, wr_off _ _ (by omega)]
      exact hgt _ (by omega)
    · intro y
      show write σ x r.t y ∈ syms src
      by_cases hy : y = x
      · rw [hy, wr_at]; exact t_mem_syms hrm
      · rw [wr_off _ _ hy]; exact hsym y
  · exact Relation.TransGen.tail'
      ((((reaches_of_step s1).trans s2).trans (reaches_of_step s3)).trans
        (reaches_of_step s4) |>.trans s5) s6

/-- 元の表が止まるなら、可逆化した表も（対応する配置で）止まる。 -/
theorem sim_halt {src : List Quint} {p : ℕ} {x : ℤ} {σ H : ℤ → ℕ} {d : Dir}
    (hf : find? src p (σ x) = none) :
    qstep (revT src) ⟨sSim p (dnum d), x, cell3 σ H (fun _ => 0)⟩ = none := by
  apply qstep_none
  apply find?_none_of
  intro q hq hp hs
  rcases revT_cases hq with ⟨r, hr, d', h, hh, rfl⟩ | ⟨r, hr, d', b, hb, h, hh, rfl⟩ |
    ⟨r, hr, d', b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, h, hh, rfl⟩ | ⟨r, hr, h, hh, rfl⟩ <;>
  simp [qStart, qOut, qDep, qPlant, qBack, qLand, cell3] at hp hs
  have := (mem_keys.mp hr).2
  rw [hp.1, hs.1, hf] at this
  exact absurd this (by simp)

/-- **模倣**（Mathlib の `StateTransition.Respects`）。 -/
theorem revT_respects (src : List Quint) : Respects (qstep src) (qstep (revT src)) (SRel src) := by
  rintro ⟨p, x, σ⟩ ⟨st', x', τ⟩ ⟨d, k, H, hst, hpos, hτ, hE, hlt, hgt, hsym⟩
  simp only at hst hpos hτ hE hlt hgt hsym
  subst st' x' τ
  cases hf : find? src p (σ x) with
  | none =>
    rw [qstep_none (c := ⟨p, x, σ⟩) hf]
    exact sim_halt hf
  | some r =>
    rw [qstep_some (c := ⟨p, x, σ⟩) hf]
    exact sim_step hE hlt hgt hsym hf

/-! ### 停止と `StateTransition.eval` -/

theorem qrun_reaches (tbl : List Quint) :
    ∀ n (c c' : QConf), qrun tbl n c = some c' → Reaches (qstep tbl) c c'
  | 0, c, c', h => by
    simp only [qrun, Option.some.injEq] at h; subst h; exact Relation.ReflTransGen.refl
  | n + 1, c, c', h => by
    cases hs : qstep tbl c with
    | none => rw [qrun_succ_none tbl n hs] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [qrun_succ_some tbl n hs] at h
      exact Relation.ReflTransGen.head hs (qrun_reaches tbl n c₁ c' h)

theorem reaches_qrun (tbl : List Quint) {c c' : QConf} (h : Reaches (qstep tbl) c c') :
    ∃ n, qrun tbl n c = some c' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [qrun_succ_some tbl n hab]; exact hn⟩

theorem qrun_none_last (tbl : List Quint) :
    ∀ n (c : QConf), qrun tbl n c = none → ∃ m b, qrun tbl m c = some b ∧ qstep tbl b = none
  | 0, c, h => by simp [qrun] at h
  | n + 1, c, h => by
    cases hs : qstep tbl c with
    | none => exact ⟨0, c, rfl, hs⟩
    | some c₁ =>
      rw [qrun_succ_some tbl n hs] at h
      obtain ⟨m, b, h1, h2⟩ := qrun_none_last tbl n c₁ h
      exact ⟨m + 1, b, by rw [qrun_succ_some tbl m hs]; exact h1, h2⟩

theorem qrun_stop (tbl : List Quint) :
    ∀ n (c b : QConf), qrun tbl n c = some b → qstep tbl b = none → qrun tbl (n + 1) c = none
  | 0, c, b, h, hs => by
    simp only [qrun, Option.some.injEq] at h; subst h; exact qrun_succ_none tbl 0 hs
  | n + 1, c, b, h, hs => by
    cases h' : qstep tbl c with
    | none => exact qrun_succ_none tbl _ h'
    | some c₁ =>
      rw [qrun_succ_some tbl n h'] at h
      rw [qrun_succ_some tbl (n + 1) h']
      exact qrun_stop tbl n c₁ b h hs

theorem QHalts_iff_eval (tbl : List Quint) (c : QConf) :
    QHalts tbl c ↔ (eval (qstep tbl) c).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, b, h1, h2⟩ := qrun_none_last tbl n c hn
    exact ⟨b, mem_eval.mpr ⟨qrun_reaches tbl m c b h1, h2⟩⟩
  · rintro ⟨b, hb⟩
    obtain ⟨h1, h2⟩ := mem_eval.mp hb
    obtain ⟨m, hm⟩ := reaches_qrun tbl h1
    exact ⟨m + 1, qrun_stop tbl m c b hm h2⟩

/-! ### 入力の符号化と停止の一致 -/

/-- **入力の符号化**: 状態 p を sim(p, 0 シフト) に、各セル a を ⟨a, 空白, 印なし⟩ にし、
    右の中身の末尾の 1 つ先（ヘッドから |R| + 1）に END を置く。 -/
def encT (z : ZID) : ZID :=
  (sSim z.1 1, z.2.1.map (fun a => cell a 0 0),
    (z.2.2 ++ [0]).map (fun a => cell a 0 0) ++ [cell 0 1 0])

theorem getD_map_cell (L : List ℕ) (n : ℕ) :
    (L.map fun a => cell a 0 0).getD n 0 = cell (L.getD n 0) 0 0 := by
  induction L generalizing n with
  | nil => simp [cell_zero]
  | cons a L ih =>
    cases n with
    | zero => simp
    | succ n => simp only [List.map_cons, List.getD_cons_succ]; exact ih n

theorem getD_encR (R : List ℕ) (n : ℕ) :
    ((R ++ [0]).map (fun a => cell a 0 0) ++ [cell 0 1 0]).getD n 0 =
      cell (R.getD n 0) (if n = R.length + 1 then 1 else 0) 0 := by
  induction R generalizing n with
  | nil => rcases n with _ | _ | n <;> simp [cell_zero]
  | cons a R ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, List.map_cons, List.getD_cons_succ, List.length_cons, ih n]
      by_cases hn : n = R.length + 1 <;> simp [hn]

theorem mem_syms_of {src : List Quint} {a : ℕ} (h : a = 0 ∨ a ∈ symsOf src) : a ∈ syms src := by
  rcases h with rfl | h
  · exact zero_mem_syms
  · exact List.mem_cons_of_mem _ h

theorem getD_mem_syms {src : List Quint} {l : List ℕ} (hl : ∀ a ∈ l, a = 0 ∨ a ∈ symsOf src)
    (n : ℕ) : l.getD n 0 ∈ syms src := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[n]? with
  | none => exact zero_mem_syms
  | some a => exact mem_syms_of (hl a (List.mem_of_getElem? h))

/-- 初期配置の対応（ヘッドは位置 0、END は位置 |R| + 1）。 -/
theorem init_SRel (src : List Quint) (z : ZID)
    (hz : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ symsOf src) :
    SRel src (realize 0 z) (realize 0 (encT z)) := by
  obtain ⟨p, L, R⟩ := z
  refine ⟨.Z, R.length, fun y => if y = (R.length : ℤ) + 1 then 1 else 0, rfl, rfl, ?_, ?_, ?_,
    ?_, ?_⟩
  · funext y
    simp only [realize, encT, tapeOf, cell3]
    by_cases hy : (0 : ℤ) ≤ y
    · rw [if_pos hy, if_pos hy, getD_encR]
      by_cases h1 : y = (R.length : ℤ) + 1
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    · rw [if_neg hy, if_neg hy, getD_map_cell, if_neg (by omega)]
  · show (if (0 : ℤ) + 1 + (R.length : ℕ) = (R.length : ℤ) + 1 then 1 else 0) = 1
    rw [if_pos (by omega)]
  · intro y hy
    show (if y = (R.length : ℤ) + 1 then 1 else 0) ∈ hs src
    rw [if_neg (by change y < 0 + 1 + (R.length : ℤ) at hy; omega)]
    exact zero_mem_hs
  · intro y hy
    show (if y = (R.length : ℤ) + 1 then 1 else 0) = 0
    rw [if_neg (by change 0 + 1 + (R.length : ℤ) < y at hy; omega)]
  · intro y
    simp only [realize, tapeOf]
    split
    · exact getD_mem_syms (fun a ha => hz a (List.mem_append_right _ ha)) _
    · exact getD_mem_syms (fun a ha => hz a (List.mem_append_left _ ha)) _

/-- **停止の一致**: テープの記号が `src` の記号か空白である有限 ID z について、
    可逆化した表が `encT z` から止まる ⟺ 元の表が z から止まる。 -/
theorem revT_halts_iff (src : List Quint) (z : ZID)
    (hz : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ symsOf src) :
    ZHalts (revT src) (encT z) ↔ ZHalts src z := by
  rw [ZHalts_iff, ZHalts_iff, QHalts_iff_eval, QHalts_iff_eval]
  exact tr_eval_dom (revT_respects src) (init_SRel src z hz)

/-- **`encT z` は可逆化した表の ID**（Def. 5.5 の `IDOf`）: z の状態から出る規則があり、
    z のテープの記号が `src` の記号か空白なら。 -/
theorem IDOf_encT (src : List Quint) (z : ZID)
    (hz : ∀ a ∈ z.2.1 ++ z.2.2, a = 0 ∨ a ∈ symsOf src) (hp : ∃ r ∈ src, r.p = z.1) :
    IDOf (revT src) (encT z) := by
  obtain ⟨r₀, hr₀, hp₀⟩ := hp
  obtain ⟨r, hr⟩ := find?_some_of_mem hr₀
  have hk := find_mem_keys hr
  have hrp : r.p = z.1 := by rw [(find?_spec hr).2.1, hp₀]
  have hcell : ∀ b ∈ syms src, cell b 0 0 ∈ symsOf (revT src) := fun b hb =>
    List.mem_flatMap.mpr ⟨qBack b 0, qBack_mem hb zero_mem_hs, by simp [qBack]⟩
  refine ⟨List.mem_flatMap.mpr ⟨qStart r .Z 0, qStart_mem hk .Z zero_mem_hs, ?_⟩, ?_⟩
  · simp [qStart, encT, hrp, dnum]
  · intro a ha
    right
    simp only [encT, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb | rfl, rfl⟩ | rfl
    · exact hcell b (mem_syms_of (hz b (List.mem_append_left _ hb)))
    · exact hcell b (mem_syms_of (hz b (List.mem_append_right _ hb)))
    · exact hcell 0 zero_mem_syms
    · exact List.mem_flatMap.mpr ⟨qPlant 0, qPlant_mem zero_mem_syms, by simp [qPlant]⟩

/-- **入力の符号化は原始再帰的**（表に依らない）。 -/
theorem encT_primrec : Primrec encT := by
  have hg : Primrec₂ fun (_ : ZID) (a : ℕ) => cell a 0 0 :=
    (Primrec₂.natPair.comp Primrec.snd (Primrec.const (Nat.pair 0 0))).to₂
  have h1 : Primrec fun z : ZID => sSim z.1 1 :=
    Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp Primrec.fst (Primrec.const 1))
  have h2 : Primrec fun z : ZID => z.2.1.map (fun a => cell a 0 0) :=
    Primrec.list_map (Primrec.fst.comp Primrec.snd) hg
  have h3 : Primrec fun z : ZID =>
      (z.2.2 ++ [0]).map (fun a => cell a 0 0) ++ [cell 0 1 0] :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [0]))
        hg)
      (Primrec.const _)
  exact (Primrec.pair h1 (Primrec.pair h2 h3)).of_eq fun z => rfl

end URTM.Meta
