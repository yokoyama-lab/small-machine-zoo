/-
  Rogozhin の UTM(2,18) が任意の 2-tag 系を模倣すること（主定理）。

  出典: Yu. Rogozhin, "Small universal Turing machines", TCS 168 (1996) 215–240。
  §3（pp. 219–221、2-tag 系と模倣の一般形）、§10（pp. 236–239、UTM(2,18) の符号化と表）。

  2-tag 系（Definition 5）は `UTM.KR39.Tag` をそのまま使う。原典（Minsky に従う）の前提: 右辺は空でない、
  計算は先頭が停止記号のときにだけ止まる（= 到達する語の長さはつねに 2 以上）。後者は仮定 `hlen` として明示する。
  2-tag 系の万能性（Cocke–Minsky）はこの形式化の外。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import UTM.R218Core
import UTM.KR39

namespace UTM.R218

open URTM URTM.KState URTM.CTSH.Sim
open UTM.Tape (rep_cons rep_add_app)
open Sy St Pa Tk
open UTM.KR39 (Tag)

namespace Tag

open UTM.KR39.Tag

/-! ## 1. 符号化（原典 p. 236） -/

/-- N_1 = 1、N_{k+1} = N_k + m_k + 1（m_k = |α_k|）。 -/
def Nv (T : Tag) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => Nv T (k + 1) + (T.prod (k + 1)).length + 1

theorem Nv_succ (T : Tag) (k : Nat) (hk : 1 ≤ k) : Nv T (k + 1) = Nv T k + (T.prod k).length + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem Nv_pos (T : Tag) : ∀ k, 1 ≤ k → 1 ≤ Nv T k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [Nv]
  | k + 2, _ => by simp only [Nv]; omega

theorem Nv_lt (T : Tag) {a b : Nat} (ha : 1 ≤ a) (hab : a < b) : Nv T a < Nv T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nv_succ T b (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · have := ih h; omega
    · subst h; omega

/-- P_i（原典 p. 236）: b b 1^{N_{i m_i}} 1 b 1^{N_{i m_i − 1}} … 1 b 1^{N_{i2}} 1 b 1^{N_{i1}}。 -/
def Pcode (T : Tag) (i : Nat) : List Sy :=
  [b, b] ++ s1 (Nv T ((T.prod i).getLastD 0)) ++
    (((T.prod i).dropLast.reverse).map (fun x => [Sy.one, b] ++ s1 (Nv T x))).flatten

/-- P_i P_{i−1} … P_1 P_0（P_0 = b b）。 -/
def Pdown (T : Tag) : Nat → List Sy
  | 0 => [b, b]
  | i + 1 => Pcode T (i + 1) ++ Pdown T i

/-- テープの左の符号 P_{n+1} P_n … P_1 P_0（P_{n+1} = ←c₁ ←c₁）。 -/
def encP (T : Tag) : List Sy := [Lc1, Lc1] ++ Pdown T T.n

/-- 語 β = a_r a_s … a_w の符号 S = 1^{N_r} c 1^{N_s} c … 1^{N_w} c（原典 p. 236。末尾にも c）。 -/
def encS (T : Tag) (w : List Nat) : List Sy := w.flatMap (fun x => s1 (Nv T x) ++ [c])

/-- 初期配置（原典 p. 220）: Q_L P_{n+1} P_n … P_1 P_0 S Q_R、ヘッドは P_0 の右端（2 つ目の b）で状態 q1。 -/
def init (T : Tag) (w : List Nat) : Cfg St Empty Sy := K' q1 (encP T) (encS T w)

/-! ### P の領域を塊に分ける -/

/-- 塊 b 1^{g0} 1 · b 1^{g} 1 · … · b 1^{g_last}。 -/
def chP : Nat → List Nat → List Nat
  | g0, [] => [g0]
  | g0, g :: gs => (g0 + 1) :: chP g gs

theorem flat_chP : ∀ (g0 : Nat) (gs : List Nat),
    (flat (chP g0 gs)).map pA = b :: (s1 g0 ++ (gs.map grp).flatten)
  | g0, [] => by simp [chP, flat, chk, pA, List.map_replicate]
  | g0, g :: gs => by
    have := flat_chP g gs
    simp only [chP, flat, List.map_cons, List.flatten_cons, List.map_append] at this ⊢
    rw [this]
    simp [chk, pA, grp, List.map_replicate, List.replicate_succ', rep_cons]

theorem length_chP : ∀ (g0 : Nat) (gs : List Nat), (chP g0 gs).length = gs.length + 1
  | _, [] => rfl
  | _, _ :: gs => by simp [chP, length_chP _ gs]

def midN (T : Tag) (i : Nat) : List Nat := (T.prod i).dropLast.reverse.map (Nv T)

theorem Pcode_eq (T : Tag) (i : Nat) : Pcode T i = Pr (Nv T ((T.prod i).getLastD 0)) (midN T i) := by
  simp [Pcode, Pr, midN, grp, List.map_map, Function.comp_def]

/-- P_i の塊: b · b1^{g0}1 · b1^{g}1 · … · b1^{g_last}。 -/
def chunksP (T : Tag) (i : Nat) : List Nat := 0 :: chP (Nv T ((T.prod i).getLastD 0)) (midN T i)

/-- P_i … P_1 と P_0 の 1 つ目の b の塊（P_0 の 2 つ目の b は除く）。 -/
def cd (T : Tag) : Nat → List Nat
  | 0 => [0]
  | i + 1 => chunksP T (i + 1) ++ cd T i

theorem flat_chunksP (T : Tag) (i : Nat) : (flat (chunksP T i)).map pA = Pcode T i := by
  rw [Pcode_eq, chunksP, show (0 :: chP _ _) = [0] ++ chP _ _ from rfl, flat_append, List.map_append,
    flat_chP]
  simp [flat, chk, pA, Pr]

theorem flat_cd (T : Tag) : ∀ i, (flat (cd T i)).map pA ++ [b] = Pdown T i
  | 0 => by simp [cd, Pdown, flat, chk, pA]
  | i + 1 => by
    simp only [cd, Pdown, flat_append, List.map_append, flat_chunksP, List.append_assoc, flat_cd T i]

theorem length_cd {T : Tag} (hT : T.Valid) : ∀ i, i ≤ T.n → (cd T i).length = Nv T (i + 1)
  | 0, _ => by simp [cd, Nv]
  | i + 1, h => by
    rw [Nv_succ T (i + 1) (by omega), ← length_cd hT i (by omega)]
    have hne := (hT (i + 1) (by omega) h).1
    have : (midN T (i + 1)).length + 1 = (T.prod (i + 1)).length := by
      simp only [midN, List.length_map, List.length_reverse, List.length_dropLast]
      cases hp : T.prod (i + 1) with
      | nil => exact absurd hp hne
      | cons _ _ => simp
    simp [cd, chunksP, length_chP]
    omega

/-- P_n … P_0 は P_n … P_{r+1} · P_r · P_{r−1} … P_0 に分かれる。 -/
theorem Pdown_split (T : Tag) {r : Nat} : ∀ m, r ≤ m → ∃ V, Pdown T m = V ++ Pdown T r
  | m, h => by
    induction m with
    | zero => exact ⟨[], by have : r = 0 := by omega
                            subst this; rfl⟩
    | succ m ih =>
      rcases Nat.lt_or_ge m r with h' | h'
      · have : r = m + 1 := by omega
        subst this; exact ⟨[], rfl⟩
      · obtain ⟨V, hV⟩ := ih h'
        exact ⟨Pcode T (m + 1) ++ V, by simp [Pdown, hV]⟩

/-- サイクルの始め: P_0 の 2 つ目の b に印（←b）、その右に跡 ←1^m、ヘッドは S の左端で q1。 -/
def Cyc (T : Tag) (m : Nat) (w : List Nat) : Cfg St Empty Sy :=
  K q1 ([Lc1, Lc1] ++ (flat (cd T T.n)).map pA ++ [Lb] ++ sL1 m) (encS T w)

theorem encP_eq (T : Tag) : encP T = [Lc1, Lc1] ++ (flat (cd T T.n)).map pA ++ [b] := by
  rw [encP, ← flat_cd]; simp

/-- 初期配置の最初の 1 ステップ: P_0 の 2 つ目の b に印をつける（原典 p. 221 の「余分な印」）。 -/
theorem init_cyc (T : Tag) (w : List Nat) : Reach1 (init T w) (Cyc T 0 w) := by
  have h := sR (p := q1) (q := q1) (x := b) (y := Lb) (by decide)
    ([Lc1, Lc1] ++ (flat (cd T T.n)).map pA) (encS T w)
  rw [init, encP_eq, K'_snoc]
  exact Reach1.of_step h (Reach.of_eq (by simp [Cyc]))

theorem encS_Stok (T : Tag) (w : List Nat) : encS T w = (Stok (w.map (Nv T))).map tA := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [encS, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [ih, Stok_cons, List.map_append, List.map_append]
    simp [tA, List.map_replicate]

/-! ## 2. 1 ステップの模倣 -/

/-- 2-tag 系の 1 ステップ a_r a_s β ⊢ β α_r（1 ≤ r ≤ n）を、UTM(2,18) は 1 サイクル（1 ステップ以上）で
    模倣する。サイクル後、跡は N_r + N_s + 2 個伸びる。 -/
theorem step_sim_cons {T : Tag} (hT : T.Valid) {r s : Nat} (rest : List Nat) (h1 : 1 ≤ r) (h2 : r ≤ T.n)
    (m : Nat) :
    Reach1 (Cyc T m (r :: s :: rest)) (Cyc T (m + Nv T r + 1 + Nv T s + 1) (rest ++ T.prod r)) := by
  obtain ⟨hne, hok⟩ := hT r h1 h2
  obtain ⟨V, hV⟩ := Pdown_split T T.n h2
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  have hlen : (cd T j).reverse.length = Nv T (j + 1) := by
    rw [List.length_reverse, length_cd hT j (by omega)]
  have hmid : ∀ g ∈ midN T (j + 1), 1 ≤ g := by
    intro g hg
    simp only [midN, List.mem_map, List.mem_reverse] at hg
    obtain ⟨x, hx, rfl⟩ := hg
    exact Nv_pos T x (hok x (List.dropLast_subset _ hx)).1
  obtain ⟨j0, hj0⟩ : ∃ j0, Nv T ((T.prod (j + 1)).getLastD 0) = j0 + 1 := by
    have : 1 ≤ Nv T ((T.prod (j + 1)).getLastD 0) := by
      apply Nv_pos
      have hl : (T.prod (j + 1)).getLastD 0 ∈ T.prod (j + 1) := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; exact List.getLast_mem hne
      exact (hok _ hl).1
    exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
  -- P_n … P_0 = V ++ P_r ++ (P_{r−1} … P_0)
  have eP : (flat (cd T T.n)).map pA ++ [b] = V ++ Pr (j0 + 1) (midN T (j + 1)) ++
      (flat (cd T j)).map pA ++ [b] := by
    rw [flat_cd, hV, Pdown, ← flat_cd, Pcode_eq, hj0]; simp
  have e' : (flat (cd T T.n)).map pA = V ++ Pr (j0 + 1) (midN T (j + 1)) ++ (flat (cd T j)).map pA :=
    List.append_cancel_right (by rw [eP])
  have eL : [Lc1, Lc1] ++ (flat (cd T T.n)).map pA = [Lc1, Lc1] ++ V ++ Pr (j0 + 1) (midN T (j + 1)) ++
      (flat (cd T j)).map pA := by
    rw [e']; simp
  have hc := cycle ([Lc1, Lc1] ++ V) (by simp) j0 (midN T (j + 1)) hmid (cd T j).reverse m (Nv T s)
    (rest.map (Nv T))
  rw [List.reverse_reverse, hlen] at hc
  have hb := bnd ([Lc1, Lc1] ++ V ++ Pr (j0 + 1) (midN T (j + 1)) ++ (flat (cd T j)).map pA) (by simp)
    (m + Nv T (j + 1) + 1 + Nv T s) ((Stok (rest.map (Nv T) ++ (midN T (j + 1)).reverse ++ [j0 + 1])).map tA)
  have hα : (T.prod (j + 1)).map (Nv T) = (midN T (j + 1)).reverse ++ [j0 + 1] := by
    rw [← hj0]
    conv => lhs; rw [← List.dropLast_concat_getLast hne]
    simp [midN, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  have eR : encS T (rest ++ T.prod (j + 1)) =
      (Stok (rest.map (Nv T) ++ (midN T (j + 1)).reverse ++ [j0 + 1])).map tA := by
    rw [encS_Stok, List.map_append, hα, List.append_assoc]
  have e1 : Cyc T m ((j + 1) :: s :: rest) = K q1 ([Lc1, Lc1] ++ V ++ Pr (j0 + 1) (midN T (j + 1)) ++
      (flat (cd T j)).map pA ++ [Lb] ++ sL1 m)
      (s1 (Nv T (j + 1)) ++ c :: (Stok (Nv T s :: rest.map (Nv T))).map tA) := by
    rw [Cyc, eL, encS_Stok]
    simp [Stok_cons, tA, List.map_replicate]
  have e2 : Cyc T (m + Nv T (j + 1) + 1 + Nv T s + 1) (rest ++ T.prod (j + 1)) =
      K q1 ([Lc1, Lc1] ++ V ++ Pr (j0 + 1) (midN T (j + 1)) ++ (flat (cd T j)).map pA ++ [Lb] ++
        sL1 (m + Nv T (j + 1) + 1 + Nv T s + 1))
      ((Stok (rest.map (Nv T) ++ (midN T (j + 1)).reverse ++ [j0 + 1])).map tA) := by
    rw [Cyc, eL, eR]
  rw [e1, e2]
  exact Reach1.trans hc hb.reach

theorem step_sim {T : Tag} (hT : T.Valid) {w w' : List Nat} (hs : T.Step w w') (m : Nat) :
    ∃ m', Reach1 (Cyc T m w) (Cyc T m' w') := by
  cases hs with
  | mk r s rest h1 h2 => exact ⟨_, step_sim_cons hT rest h1 h2 m⟩

/-! ## 3. 停止記号のサイクルと読み出し -/

/-- 停止配置のテープ（ヘッドから右）。 -/
def haltTape (T : Tag) (m : Nat) (s : Nat) (rest : List Nat) : List Sy :=
  Lc1 :: c2 :: ((tch ((cd T T.n) ++ [0]) ++ us (m + Nv T (T.n + 1))).map tX ++
    R1 :: (Stok (Nv T s :: rest.map (Nv T))).map tA)

theorem halt_sim {T : Tag} (hT : T.Valid) (s : Nat) (rest : List Nat) (m : Nat) :
    Reach1 (Cyc T m ((T.n + 1) :: s :: rest)) (K q1 [] (haltTape T m s rest)) := by
  have h := haltcyc (cd T T.n).reverse m (Nv T s) (rest.map (Nv T))
  rw [List.reverse_reverse, List.length_reverse, length_cd hT T.n (Nat.le_refl _)] at h
  have e1 : Cyc T m ((T.n + 1) :: s :: rest) = K q1 ([Lc1, Lc1] ++ (flat (cd T T.n)).map pA ++ [Lb] ++ sL1 m)
      (s1 (Nv T (T.n + 1)) ++ c :: (Stok (Nv T s :: rest.map (Nv T))).map tA) := by
    rw [Cyc, encS_Stok]; simp [Stok_cons, tA, List.map_replicate]
  rw [e1]; exact h

/-- 読み出しの補助: 1 の連をその個数に、区切り（1 以外）ごとに数を 1 つ出す。 -/
def rd : List Sy → Nat → List Nat
  | [], _ => []
  | Sy.one :: t, k => rd t (k + 1)
  | _ :: t, k => k :: rd t 0

def decAux (T : Tag) (N : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if Nv T (i + 1) = N then i + 1 else decAux T N i

def dec (T : Tag) (N : Nat) : Nat := decAux T N (T.n + 1)

/-- 停止配置のテープ（ヘッドから右の列 L）から語を読む。テープだけを見る: 最初の 1 より左（→1, →b, c₂,
    ←c₁ だけの領域）を捨て、残りの 1 の連の長さを区切り c ごとに記号に戻し、停止記号 a_{n+1} を前に付ける。 -/
def readout (T : Tag) (L : List Sy) : List Nat :=
  (T.n + 1) :: (rd (L.dropWhile (fun x => x != Sy.one)) 0).map (dec T)

theorem rd_s1 (m : Nat) (X : List Sy) (k : Nat) : rd (List.replicate m Sy.one ++ X) k = rd X (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.cons_append, rd]; rw [ih]; congr 1; omega

theorem rd_Stok : ∀ (ns : List Nat), rd ((Stok ns).map tA) 0 = ns := by
  intro ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [Stok_cons, List.map_append, List.map_append]
    simp only [List.map_replicate, tA]
    rw [List.append_assoc, rd_s1]
    simp [rd, ih, tA]

theorem decAux_Nv (T : Tag) {x : Nat} (hx : 1 ≤ x) : ∀ m, x ≤ m → decAux T (Nv T x) m = x := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [decAux]
    rcases Nat.lt_or_ge x (m + 1) with h | h
    · have hne : Nv T (m + 1) ≠ Nv T x := Nat.ne_of_gt (Nv_lt T hx h)
      rw [if_neg hne]; exact ih (by omega)
    · have : x = m + 1 := by omega
      subst this; simp

theorem dec_Nv (T : Tag) {x : Nat} (hx : T.symOk x) : dec T (Nv T x) = x :=
  decAux_Nv T hx.1 _ hx.2

theorem dropWhile_append_all {p : Sy → Bool} {X : List Sy} (h : ∀ x ∈ X, p x = true) (Y : List Sy) :
    (X ++ Y).dropWhile p = Y.dropWhile p := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [List.cons_append, List.dropWhile_cons, h x (List.mem_cons_self ..), if_true]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem dw_Stok {n : Nat} (hn : 1 ≤ n) (ns : List Nat) :
    ((Stok (n :: ns)).map tA).dropWhile (fun x => x != Sy.one) = (Stok (n :: ns)).map tA := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Stok_cons]
  simp [List.replicate_succ, tA]

theorem readout_halt (T : Tag) {s : Nat} {rest : List Nat} (hw : T.WordOk (s :: rest)) (m : Nat) :
    readout T (haltTape T m s rest) = (T.n + 1) :: s :: rest := by
  have hs := hw s (by simp)
  have hC : ∀ x ∈ Lc1 :: c2 :: ((tch ((cd T T.n) ++ [0]) ++ us (m + Nv T (T.n + 1))).map tX ++ [R1]),
      (fun x => x != Sy.one) x = true := by
    intro x hx
    cases x <;> try rfl
    exfalso
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton,
      reduceCtorEq, false_or, or_false, List.not_mem_nil] at hx
    obtain ⟨a, _, ha⟩ := hx
    cases a <;> cases ha
  have eT : haltTape T m s rest = (Lc1 :: c2 :: ((tch ((cd T T.n) ++ [0]) ++ us (m + Nv T (T.n + 1))).map tX ++
      [R1])) ++ (Stok (Nv T s :: rest.map (Nv T))).map tA := by
    simp [haltTape]
  simp only [readout]
  rw [eT, dropWhile_append_all hC, dw_Stok (Nv_pos T s hs.1), rd_Stok]
  simp only [List.map_cons, List.map_map, dec_Nv T hs, List.cons.injEq, true_and]
  have : ∀ l : List Nat, (∀ x ∈ l, T.symOk x) → l.map (dec T ∘ Nv T) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons y l ih =>
      simp only [List.map_cons, Function.comp_apply, dec_Nv T (hl y (by simp))]
      rw [ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
  exact this rest (fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-! ## 4. 主定理 -/

/-- **主定理**（Rogozhin の UTM(2,18) は任意の 2-tag 系を模倣する）。
    有効な 2-tag 系 T（右辺は空でなく記号は範囲内）と、記号が範囲内の語 w で、到達する語の長さがつねに 2 以上
    （原典 p. 220 の前提: 計算は先頭が停止記号のときにだけ止まる）なら、原典 p. 236 の符号の初期配置
    `init T w`（ヘッドは P_0 の右端で q1）から
    (1) T が m ステップで停止語 wf に達するとき、UTM(2,18) は m ステップ以上で停止し、停止配置のテープから
        `readout` で wf を読み出せる。
    (2) UTM(2,18) が停止するなら、T も停止し、停止配置は (1) のもの。
    (3) T が停止しないことと UTM(2,18) が停止しないことは同値。 -/
theorem r218_universal {T : Tag} (hT : T.Valid) {w : List Nat} (hw : T.WordOk w)
    (hlen : ∀ m w', T.StepN m w w' → 2 ≤ w'.length) :
    (∀ m wf, T.HaltsIn m w wf →
      ∃ N L, m ≤ N ∧ URTM.KState.HaltsIn U N (init T w) (K q1 [] L) ∧ readout T L = wf) ∧
    (∀ N e, URTM.KState.HaltsIn U N (init T w) e →
      ∃ m wf L, T.HaltsIn m w wf ∧ e = K q1 [] L ∧ readout T L = wf) ∧
    ((∀ m wf, ¬ T.HaltsIn m w wf) ↔ (∀ N e, ¬ URTM.KState.HaltsIn U N (init T w) e)) := by
  obtain ⟨n₀, h₀⟩ := init_cyc T w
  refine Tape.simulates_out (S := T.Step) (SN := T.StepN) (H := T.Halt)
    (fun w => T.WordOk w ∧ ∀ m w', T.StepN m w w' → 2 ≤ w'.length)
    (fun w x => ∃ m, Reach x (Cyc T m w)) (K q1 []) (fun L wf => readout T L = wf)
    (fun _ _ => StepN_zero) (fun _ _ _ => StepN_succ) U_det
    (fun _ _ hs hw => ⟨WordOk_step hT hs hw.1, fun m w' h => hw.2 (m + 1) w' (.cons hs h)⟩)
    (fun _ hw hh => progress hw.1 hh) ?_ ?_ ⟨hw, hlen⟩ ⟨0, _, h₀⟩
  · rintro w w' _ _ hs ⟨m, hr⟩
    obtain ⟨m', h⟩ := step_sim hT hs m
    exact ⟨_, rtrans1 hr h, m', Reach.refl _⟩
  · rintro wf _ ⟨hwf, hl⟩ hh ⟨m, hr⟩
    obtain ⟨s, rest, rfl⟩ := halt_cons hh (hl 0 _ (.refl _))
    exact ⟨_, rtrans1 hr (halt_sim hT s rest m), halted_q1 _,
      readout_halt T (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) m⟩

end Tag

end UTM.R218
