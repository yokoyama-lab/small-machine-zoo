/-
  小型 UTM の証明に共通の道具（機械・記号・状態の型に依らない）。

  テープを「ヘッドより左を左から並べたリスト L」「ヘッド位置から右のリスト R」で表す配置
  `K bk q L R`（L より左・R より右は空白 bk）と、その上の 1 ステップ・掃引（書換つき）の補題、
  および模倣の枠組み `simulates`（bi-tag 系・2-tag 系の主定理の共通部分）。
  各機械の `*Core.lean` は、ここの補題を機械と空白記号に特化して使う。

  mathlib 非依存。sorry・新規公理・native_decide を使わない。
-/
import URTM.KState
import URTM.CTSHSim

namespace UTM.Tape

open URTM URTM.KState URTM.CTSH.Sim

section Defs
variable {St Sy : Type} (bk : Sy)

/-- 配置: 状態 q、ヘッドより左（左から並べる）L、ヘッド位置から右 R（R が空ならヘッドは空白）。 -/
def K (q : St) (L R : List Sy) : Cfg St Empty Sy := zr bk (.go q) L.reverse R

/-- ヘッドが L の最後の記号にある配置（左へ動いた直後の形）。L ≠ [] で使う。 -/
def K' (q : St) (L R : List Sy) : Cfg St Empty Sy := K bk q L.dropLast (L.getLastD bk :: R)

end Defs

variable {St Sy : Type} {bk : Sy} {M : Machine St Empty Sy}

theorem K'_snoc (q : St) (L R : List Sy) (z : Sy) : K' bk q (L ++ [z]) R = K bk q L (z :: R) := by
  simp [K']

theorem rtrans1 {a b e : Cfg St Empty Sy} (h₁ : Reach M a b) (h₂ : Reach1 M b e) : Reach1 M a e := by
  obtain ⟨n, h₁⟩ := h₁; obtain ⟨k, h₂⟩ := h₂
  exact ⟨n + k, by have := h₁.trans h₂; rwa [show n + (k + 1) = n + k + 1 by omega] at this⟩

theorem Reach1.trans1 {a b e : Cfg St Empty Sy} (h₁ : Reach1 M a b) (h₂ : Reach1 M b e) :
    Reach1 M a e := h₁.trans h₂.reach

/-- 右へ 1 歩。 -/
theorem sR {p q : St} {x y : Sy} (hr : (⟨p, x, y, .R, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L Rt : List Sy) : Step M (K bk p L (x :: Rt)) (K bk q (L ++ [y]) Rt) := by
  have := stepR' (bk := bk) hr L.reverse Rt
  simpa [K, zr] using this

/-- 右へ 1 歩（ヘッドが右端の先の空白）。 -/
theorem sR0 {p q : St} {y : Sy} (hr : (⟨p, bk, y, .R, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L : List Sy) : Step M (K bk p L []) (K bk q (L ++ [y]) []) := by
  have := stepR' (bk := bk) hr L.reverse []
  simpa [K, zr] using this

/-- 左へ 1 歩。 -/
theorem sL {p q : St} {x y : Sy} (hr : (⟨p, x, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L : List Sy) (z : Sy) (Rt : List Sy) :
    Step M (K bk p (L ++ [z]) (x :: Rt)) (K' bk q (L ++ [z]) (y :: Rt)) := by
  rw [K'_snoc]
  have := stepL (bk := bk) hr z L.reverse Rt
  simpa [K, zr] using this

/-- 左へ 1 歩（ヘッドが右端の先の空白）。 -/
theorem sL0 {p q : St} {y : Sy} (hr : (⟨p, bk, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L : List Sy) (z : Sy) : Step M (K bk p (L ++ [z]) []) (K' bk q (L ++ [z]) [y]) := by
  rw [K'_snoc]
  have := stepL (bk := bk) hr z L.reverse []
  simpa [K, zr, zc_nil] using this

/-- K' 形からの右へ 1 歩。 -/
theorem sR' {p q : St} {x y : Sy} (hr : (⟨p, x, y, .R, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L Rt : List Sy) : Step M (K' bk p (L ++ [x]) Rt) (K bk q (L ++ [y]) Rt) := by
  rw [K'_snoc]; exact sR hr L Rt

/-- K' 形からの左へ 1 歩。 -/
theorem sL' {p q : St} {x y : Sy} (hr : (⟨p, x, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L : List Sy) (z : Sy) (Rt : List Sy) :
    Step M (K' bk p (L ++ [z, x]) Rt) (K' bk q (L ++ [z]) (y :: Rt)) := by
  rw [show L ++ [z, x] = (L ++ [z]) ++ [x] by simp, K'_snoc]; exact sL hr L z Rt

/-- 左へ 1 歩（L は空でない任意のリスト）。 -/
theorem sLn {p q : St} {x y : Sy} (hr : (⟨p, x, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) : Step M (K bk p L (x :: Rt)) (K' bk q L (y :: Rt)) := by
  rcases List.eq_nil_or_concat L with h | ⟨L0, z, rfl⟩
  · exact absurd h hL
  · simpa using sL hr L0 z Rt

/-- 左へ 1 歩（ヘッドが右端の先の空白、L は空でない）。 -/
theorem sL0n {p q : St} {y : Sy} (hr : (⟨p, bk, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    {L : List Sy} (hL : L ≠ []) : Step M (K bk p L []) (K' bk q L [y]) := by
  rcases List.eq_nil_or_concat L with h | ⟨L0, z, rfl⟩
  · exact absurd h hL
  · simpa using sL0 hr L0 z

/-- 抽象的な語の掃引（右）: 各文字 a で φ a ↦ ψ a の右向きの規則があれば（状態は q のまま）。 -/
theorem swRab {α : Type} {q : St} (φ ψ : α → Sy) {W : List α}
    (hW : ∀ a ∈ W, (⟨q, φ a, ψ a, .R, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L Rt : List Sy) : Reach M (K bk q L (W.map φ ++ Rt)) (K bk q (L ++ W.map ψ) Rt) := by
  induction W generalizing L with
  | nil => simpa using Reach.refl _
  | cons a W ih =>
    have h2 := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (L ++ [ψ a])
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at h2 ⊢
    exact (Reach.step (sR (hW a (List.mem_cons_self ..)) L _)).trans h2

/-- 抽象的な語の掃引（左）。ヘッドは L ++ W.map φ の最後から始まり、L の最後で終わる。 -/
theorem swLab {α : Type} {q : St} (φ ψ : α → Sy) {W : List α}
    (hW : ∀ a ∈ W, (⟨q, φ a, ψ a, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach M (K' bk q (L ++ W.map φ) Rt) (K' bk q L (W.map ψ ++ Rt)) := by
  induction W generalizing L Rt with
  | nil => simpa using Reach.refl _
  | cons a W ih =>
    have h1 := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) (L := L ++ [φ a]) (by simp) Rt
    rw [K'_snoc] at h1
    simp only [List.append_assoc, List.map_cons, List.cons_append, List.nil_append] at h1 ⊢
    exact h1.trans (Reach.step (sLn (hW a (List.mem_cons_self ..)) hL _))

/-- 右への掃引（書換 f、状態は q のまま）。 -/
theorem swR {q : St} (f : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, f x, .R, .go q⟩ : Rule St Empty Sy) ∈ M)
    (L Rt : List Sy) : Reach M (K bk q L (X ++ Rt)) (K bk q (L ++ X.map f) Rt) := by
  simpa using swRab (bk := bk) id f hX L Rt

/-- 左への掃引（書換 f）。ヘッドは L ++ X の最後から始まり、L の最後で終わる。 -/
theorem swL {q : St} (f : Sy → Sy) {X : List Sy}
    (hX : ∀ x ∈ X, (⟨q, x, f x, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    {L : List Sy} (hL : L ≠ []) (Rt : List Sy) :
    Reach M (K' bk q (L ++ X) Rt) (K' bk q L (X.map f ++ Rt)) := by
  simpa using swLab (bk := bk) id f hX hL Rt

/-- 右端の空白は省いてよい。 -/
theorem K_trail (q : St) (L R : List Sy) : K bk q L (R ++ [bk]) = K bk q L R := by
  cases R with
  | nil => rfl
  | cons x R => simp only [K, zr, List.cons_append, zc_trail]

theorem K'_trail (q : St) (L R : List Sy) : K' bk q L (R ++ [bk]) = K' bk q L R := by
  simp only [K', ← List.cons_append, K_trail]

/-- K' 形からの左へ 1 歩（左の残りが空でない）。 -/
theorem sL'n {p q : St} {x y : Sy} (hr : (⟨p, x, y, .L, .go q⟩ : Rule St Empty Sy) ∈ M)
    {A : List Sy} (hA : A ≠ []) (Rt : List Sy) :
    Step M (K' bk p (A ++ [x]) Rt) (K' bk q A (y :: Rt)) := by
  rcases List.eq_nil_or_concat A with h | ⟨A0, z, rfl⟩
  · exact absurd h hA
  · simpa using sL' (bk := bk) hr A0 z Rt

/-- 停止: 状態 p で記号 x を読む規則が無ければ、`K p L (x :: R)` は停止配置。 -/
theorem halted_of {p : St} {x : Sy} (hno : ∀ r ∈ M, r.p = p → r.s ≠ x) (L R : List Sy) :
    Halted M (K bk p L (x :: R)) := by
  rintro c' ⟨r, hr, hst, hs, _⟩
  have h1 : r.p = p := by
    simp only [K, zr, zc, Tgt.go.injEq] at hst; exact hst.symm
  have h2 : r.s = x := by
    rw [← hs]; simp only [K, zr]; exact zc_read _ _ _ _
  exact hno r hr h1 h2


/-! ## 反復の小補題 -/

theorem rep_snoc {α : Type} (a : α) (n : Nat) : List.replicate n a ++ [a] = a :: List.replicate n a := by
  rw [← List.replicate_succ', List.replicate_succ]

theorem rep_cons {α : Type} (a : α) (n : Nat) (X : List α) :
    List.replicate n a ++ a :: X = a :: (List.replicate n a ++ X) := by
  rw [← List.singleton_append, ← List.append_assoc, rep_snoc]; rfl

theorem rep_add_app {α : Type} (x : α) (a b' : Nat) (X : List α) :
    List.replicate a x ++ (List.replicate b' x ++ X) = List.replicate (a + b') x ++ X := by
  rw [← List.append_assoc, List.replicate_append_replicate]

/-! ## 模倣の枠組み（機械にも模倣される系にも依らない）

  模倣される系は、語 W の上の 1 ステップ S、n ステップ SN（S の反復と同値であればよい）、
  停止語の述語 H で与える。語 w を表す配置の関係 `Rep w c` が (i) 1 ステップを 1 ステップ以上で
  模倣し、(ii) 停止語から 1 ステップ以上で停止配置に達し（そこで出力の関係 `Out` が成り立つ）、
  機械が決定的なら、停止の順方向・逆方向・非停止の同値の 3 項が成り立つ。 -/

section Frame
variable {W : Type} {S : W → W → Prop} {SN : Nat → W → W → Prop} {H : W → Prop}
  (I : W → Prop) (Rep : W → Cfg St Empty Sy → Prop) (Out : W → Cfg St Empty Sy → Prop)

theorem simulates (hSN0 : ∀ w w', SN 0 w w' ↔ w' = w)
    (hSN : ∀ n w w'', SN (n + 1) w w'' ↔ ∃ w', S w w' ∧ SN n w' w'')
    (hD : Deterministic M) (hI : ∀ w w', S w w' → I w → I w')
    (hprog : ∀ w, I w → ¬ H w → ∃ w', S w w')
    (hstep : ∀ w w' c, I w → S w w' → Rep w c → ∃ c', Reach1 M c c' ∧ Rep w' c')
    (hhalt : ∀ w c, I w → H w → Rep w c → ∃ c', Reach1 M c c' ∧ Halted M c' ∧ Out w c')
    {w : W} {c₀ : Cfg St Empty Sy} (hw : I w) (h0 : Rep w c₀) :
    (∀ n wf, SN n w wf ∧ H wf → ∃ N e, n ≤ N ∧ HaltsIn M N c₀ e ∧ Out wf e) ∧
    (∀ N e, HaltsIn M N c₀ e → ∃ n wf, (SN n w wf ∧ H wf) ∧ Out wf e) ∧
    ((∀ n wf, ¬ (SN n w wf ∧ H wf)) ↔ (∀ N e, ¬ HaltsIn M N c₀ e)) := by
  have sim : ∀ n w w' c, SN n w w' → I w → Rep w c →
      I w' ∧ ∃ c' N, n ≤ N ∧ StepN M N c c' ∧ Rep w' c' := by
    intro n; induction n with
    | zero => intro w w' c h hw hc; rw [(hSN0 w w').1 h]; exact ⟨hw, c, 0, Nat.le_refl _, .refl _, hc⟩
    | succ n ih =>
      intro w w'' c h hw hc
      obtain ⟨w', hs, h⟩ := (hSN n w w'').1 h
      obtain ⟨c₁, ⟨k, hk⟩, hr⟩ := hstep w w' c hw hs hc
      obtain ⟨hI', c', N, hN, hs', hr'⟩ := ih w' w'' c₁ h (hI w w' hs hw) hr
      exact ⟨hI', c', k + 1 + N, by omega, hk.trans hs', hr'⟩
  have run : ∀ n w, I w → (∀ n wf, ¬ (SN n w wf ∧ H wf)) → ∃ wf, SN n w wf := by
    intro n; induction n with
    | zero => intro w _ _; exact ⟨w, (hSN0 w w).2 rfl⟩
    | succ n ih =>
      intro w hw hn
      obtain ⟨w', hs⟩ := hprog w hw (fun h => hn 0 w ⟨(hSN0 w w).2 rfl, h⟩)
      obtain ⟨wf, hf⟩ := ih w' (hI w w' hs hw)
        (fun k f h => hn (k + 1) f ⟨(hSN k w f).2 ⟨w', hs, h.1⟩, h.2⟩)
      exact ⟨wf, (hSN n w wf).2 ⟨w', hs, hf⟩⟩
  have forward : ∀ n wf, SN n w wf ∧ H wf → ∃ N e, n ≤ N ∧ HaltsIn M N c₀ e ∧ Out wf e := by
    rintro n wf ⟨h, hh⟩
    obtain ⟨hIf, c₁, N₁, hN₁, h₁, hr⟩ := sim n w wf c₀ h hw h0
    obtain ⟨e, ⟨k, h₂⟩, hH, ho⟩ := hhalt wf c₁ hIf hh hr
    exact ⟨N₁ + (k + 1), e, by omega, ⟨h₁.trans h₂, hH⟩, ho⟩
  have back : ∀ N e, HaltsIn M N c₀ e → ∃ n wf, (SN n w wf ∧ H wf) ∧ Out wf e := by
    intro N e he
    by_cases hc : ∃ n wf, SN n w wf ∧ H wf
    · obtain ⟨n, wf, hf⟩ := hc
      obtain ⟨N', e', _, hN', ho⟩ := forward n wf hf
      obtain ⟨_, h₂⟩ := stepN_prefix hD he.1 he.2 hN'.1
      exact ⟨n, wf, hf, (stepN_from_halted hN'.2 h₂).2 ▸ ho⟩
    · obtain ⟨wf, hf⟩ := run (N + 1) w hw (fun n wf h => hc ⟨n, wf, h⟩)
      obtain ⟨_, c', N', hN', hs, _⟩ := sim _ w wf c₀ hf hw h0
      have := (stepN_prefix hD he.1 he.2 hs).1
      omega
  refine ⟨forward, back, fun hn N e he => ?_, fun hu n wf hf => ?_⟩
  · obtain ⟨n, wf, hf, _⟩ := back N e he; exact hn n wf hf
  · obtain ⟨N, e, _, hN, _⟩ := forward n wf hf; exact hu N e hN

/-- 出力が「停止配置が `F L` の形で、L について `Q L wf`」の場合（2-tag 系の模倣の主定理の形）。 -/
theorem simulates_out {Λ : Type} (F : Λ → Cfg St Empty Sy) (Q : Λ → W → Prop)
    (hSN0 : ∀ w w', SN 0 w w' ↔ w' = w)
    (hSN : ∀ n w w'', SN (n + 1) w w'' ↔ ∃ w', S w w' ∧ SN n w' w'')
    (hD : Deterministic M) (hI : ∀ w w', S w w' → I w → I w')
    (hprog : ∀ w, I w → ¬ H w → ∃ w', S w w')
    (hstep : ∀ w w' c, I w → S w w' → Rep w c → ∃ c', Reach1 M c c' ∧ Rep w' c')
    (hhalt : ∀ w c, I w → H w → Rep w c → ∃ L, Reach1 M c (F L) ∧ Halted M (F L) ∧ Q L w)
    {w : W} {c₀ : Cfg St Empty Sy} (hw : I w) (h0 : Rep w c₀) :
    (∀ n wf, SN n w wf ∧ H wf → ∃ N L, n ≤ N ∧ HaltsIn M N c₀ (F L) ∧ Q L wf) ∧
    (∀ N e, HaltsIn M N c₀ e → ∃ n wf L, (SN n w wf ∧ H wf) ∧ e = F L ∧ Q L wf) ∧
    ((∀ n wf, ¬ (SN n w wf ∧ H wf)) ↔ (∀ N e, ¬ HaltsIn M N c₀ e)) := by
  obtain ⟨h1, h2, h3⟩ := simulates I Rep (fun wf e => ∃ L, e = F L ∧ Q L wf) hSN0 hSN hD hI hprog
    hstep (fun w c hw hh hc => by
      obtain ⟨L, h, hH, hQ⟩ := hhalt w c hw hh hc; exact ⟨_, h, hH, L, rfl, hQ⟩) hw h0
  refine ⟨fun n wf hf => ?_, fun N e he => ?_, h3⟩
  · obtain ⟨N, _, hN, he, L, rfl, hQ⟩ := h1 n wf hf; exact ⟨N, L, hN, he, hQ⟩
  · obtain ⟨n, wf, hf, L, rfl, hQ⟩ := h2 N e he; exact ⟨n, wf, L, hf, rfl, hQ⟩

end Frame

end UTM.Tape
