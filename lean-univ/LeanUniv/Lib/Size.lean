/-
  **ライブラリ L4: 大きさの尺度と点の比較**（`docs/LIBRARY_ROADMAP.md` の L4）。

  大きさは Morita の数え方の `NStates`（出ていく五つ組のある状態の数）と `NSyms`（空白を含む記号の数）で測る
  （`Strict.lean`）。点 `(m, n)` が**実現できる**（`Realized m n`）とは、決定的かつ可逆で状態数 `m`・記号数 `n` の
  表が `IsUTMStrict` を満たすこと。既存の存在定理 `exists_urtm_m_n` の文はこの形そのものである。

  * `Realized.succ_states`: 新しい状態から出て自分に戻る五つ組を 1 本足す（`addState`）。新しい状態は元の表 `U` に
    現れないので、足した五つ組は `U` の ID に当たらず、元の表の ID の上の実行は変わらない（L3 の保守的な拡張）。
  * `Realized.succ_syms`: 新しい記号を読んで新しい疑似状態へ入る 0 シフトの五つ組を 1 本足す（`addSym`）。
    元の表の ID のテープにその記号は現れないので、実行は変わらない。
  * まとめて `Realized.mono`: 実現できる点の集合は**上に閉じる**。したがって記録は「支配されない点」の列で
    表せる（`Realized.of_dominates`）。対偶の `not_realized_anti`: 実現できない点の集合は**下に閉じる**。
  * ライブラリの中で示せる下界: `IsUTMStrict` を満たす表は空でないので `¬ Realized 0 n`。記号数は空白を
    数えるので `¬ Realized m 0`。より強い下界（状態数 2 以下・記号数 1 以下・(3, 2)）は lean-meta の
    `URTMMeta/LibBounds.lean`（L5）。

  ここでは最小性を主張しない。どの点が実現できないかは、下界の定理（L5）が示した範囲だけである。
-/
import LeanUniv.Lib.Extension

namespace URTM.Lib
open URTM URTM.Spec

/-! ### 新しい番号 -/

/-- 列のどの要素よりも大きい自然数。 -/
def fresh (l : List ℕ) : ℕ := l.foldr max 0 + 1

theorem lt_fresh : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x < fresh l
  | a :: l, x, h => by
    simp only [fresh, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_succ_of_le (le_max_left _ _)
    · have := lt_fresh h
      simp only [fresh] at this
      exact lt_of_lt_of_le this (Nat.succ_le_succ (le_max_right _ _))

theorem fresh_not_mem (l : List ℕ) : fresh l ∉ l := fun h => lt_irrefl _ (lt_fresh h)

/-- 表に現れない状態。 -/
def freshState (U : List Quint) : ℕ := fresh (states U)

/-- 空白でなく、表に現れない記号。 -/
def freshSym (U : List Quint) : ℕ := fresh (0 :: symbols U)

theorem freshState_not_mem (U : List Quint) : freshState U ∉ states U := fresh_not_mem _

theorem freshSym_not_mem (U : List Quint) : freshSym U ∉ 0 :: symbols U := fresh_not_mem _

/-! ### 数え方を有限集合の大きさで書く -/

theorem nStates_eq_card (U : List Quint) : NStates U = (U.map Quint.p).toFinset.card :=
  (List.card_toFinset _).symm

theorem nSyms_eq_card (U : List Quint) : NSyms U = (0 :: symbols U).toFinset.card :=
  (List.card_toFinset _).symm

theorem symbols_append (U V : List Quint) : symbols (U ++ V) = symbols U ++ symbols V :=
  List.flatMap_append

/-! ### 状態を 1 つ足す -/

/-- 新しい状態 `a` から出て、空白を読み空白を書いて右へ動き `a` に戻る五つ組を足す。 -/
def addState (U : List Quint) : List Quint := U ++ [⟨freshState U, 0, 0, .R, freshState U⟩]

theorem addState_det {U : List Quint} (h : Deterministic U) : Deterministic (addState U) := by
  intro r₁ h₁ r₂ h₂ hp hs
  simp only [addState, List.mem_append, List.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
  · exact h r₁ h₁ r₂ h₂ hp hs
  · have h3 := mem_states_p h₁; rw [hp] at h3; exact absurd h3 (freshState_not_mem U)
  · have h3 := mem_states_p h₂; rw [← hp] at h3; exact absurd h3 (freshState_not_mem U)
  · rfl

theorem addState_rev {U : List Quint} (h : Reversible U) : Reversible (addState U) := by
  intro r₁ h₁ r₂ h₂ hne hq
  simp only [addState, List.mem_append, List.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
  · exact h r₁ h₁ r₂ h₂ hne hq
  · have h3 := mem_states_q h₁; rw [hq] at h3; exact absurd h3 (freshState_not_mem U)
  · have h3 := mem_states_q h₂; rw [← hq] at h3; exact absurd h3 (freshState_not_mem U)
  · exact absurd rfl hne

theorem nStates_addState (U : List Quint) : NStates (addState U) = NStates U + 1 := by
  have hnot : freshState U ∉ (U.map Quint.p).toFinset := by
    simp only [List.mem_toFinset, List.mem_map]
    rintro ⟨r, hr, h⟩
    exact freshState_not_mem U (h ▸ mem_states_p hr)
  have hset : ((addState U).map Quint.p).toFinset = insert (freshState U) (U.map Quint.p).toFinset := by
    ext x
    simp [addState]
  rw [nStates_eq_card, nStates_eq_card, hset, Finset.card_insert_of_notMem hnot]

theorem nSyms_addState (U : List Quint) : NSyms (addState U) = NSyms U := by
  have hset : (0 :: symbols (addState U)).toFinset = (0 :: symbols U).toFinset := by
    ext x
    simp only [addState, symbols_append, List.mem_toFinset, List.mem_cons, List.mem_append]
    simp only [symbols, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inl h, Or.inr h, Or.inl h, Or.inl h]
    · rintro (h | h)
      exacts [Or.inl h, Or.inr (Or.inl h)]
  rw [nSyms_eq_card, nSyms_eq_card, hset]

theorem conservativeExt_addState (U : List Quint) : ConservativeExt U (addState U) :=
  conservativeExt_append _ _ fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact dead_of_state (freshState_not_mem U)

/-! ### 記号を 1 つ足す -/

/-- 状態 `p` で新しい記号 `σ` を読み、`σ` を書いて動かずに新しい疑似状態へ入る五つ組を足す。
    `p` が `U` の出発状態なら状態数は変わらない（新しい疑似状態からは五つ組が出ない）。 -/
def addSym (U : List Quint) (p : ℕ) : List Quint :=
  U ++ [⟨p, freshSym U, freshSym U, .Z, freshState U⟩]

theorem addSym_det {U : List Quint} (h : Deterministic U) (p : ℕ) : Deterministic (addSym U p) := by
  intro r₁ h₁ r₂ h₂ hp hs
  simp only [addSym, List.mem_append, List.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
  · exact h r₁ h₁ r₂ h₂ hp hs
  · have h3 := mem_symbols_s h₁; rw [hs] at h3
    exact absurd (List.mem_cons_of_mem 0 h3) (freshSym_not_mem U)
  · have h3 := mem_symbols_s h₂; rw [← hs] at h3
    exact absurd (List.mem_cons_of_mem 0 h3) (freshSym_not_mem U)
  · rfl

theorem addSym_rev {U : List Quint} (h : Reversible U) (p : ℕ) : Reversible (addSym U p) := by
  intro r₁ h₁ r₂ h₂ hne hq
  simp only [addSym, List.mem_append, List.mem_singleton] at h₁ h₂
  rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
  · exact h r₁ h₁ r₂ h₂ hne hq
  · have h3 := mem_states_q h₁; rw [hq] at h3; exact absurd h3 (freshState_not_mem U)
  · have h3 := mem_states_q h₂; rw [← hq] at h3; exact absurd h3 (freshState_not_mem U)
  · exact absurd rfl hne

theorem nStates_addSym {U : List Quint} {p : ℕ} (hp : p ∈ U.map Quint.p) :
    NStates (addSym U p) = NStates U := by
  have hset : ((addSym U p).map Quint.p).toFinset = (U.map Quint.p).toFinset := by
    ext x
    simp only [addSym, List.map_append, List.mem_toFinset, List.mem_append, List.map_cons,
      List.map_nil, List.mem_singleton]
    constructor
    · rintro (h | rfl)
      · exact h
      · exact hp
    · exact Or.inl
  rw [nStates_eq_card, nStates_eq_card, hset]

theorem nSyms_addSym (U : List Quint) (p : ℕ) : NSyms (addSym U p) = NSyms U + 1 := by
  have hset : (0 :: symbols (addSym U p)).toFinset = insert (freshSym U) (0 :: symbols U).toFinset := by
    ext x
    simp only [addSym, symbols_append, List.mem_toFinset, List.mem_cons, List.mem_append,
      Finset.mem_insert]
    simp only [symbols, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h | h)
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h, Or.inl h]
    · rintro (h | h | h)
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h)]
  have hnot : freshSym U ∉ (0 :: symbols U).toFinset := by
    simpa only [List.mem_toFinset] using freshSym_not_mem U
  rw [nSyms_eq_card, nSyms_eq_card, hset, Finset.card_insert_of_notMem hnot]

theorem conservativeExt_addSym (U : List Quint) (p : ℕ) : ConservativeExt U (addSym U p) :=
  conservativeExt_append _ _ fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact dead_of_symbol (freshSym_not_mem U)

/-! ### 実現できる点 -/

/-- **点 `(m, n)` が実現できる**: 決定的かつ可逆で、状態数 `m`・記号数 `n` の URTM（`IsUTMStrict`）がある。
    名前は完全修飾で書く。下界（L5）は別の環境 lean-meta の `URTMMeta/LibBounds.lean` で述べ、そこにこの定義の写しがある
    （`def` から本体の終わりまでが文字どおり一致することを `tests/check.sh` の層 (7) が照合する）。 -/
def Realized (m n : ℕ) : Prop :=
  ∃ U : List URTM.Quint, URTM.Spec.Deterministic U ∧ URTM.Spec.Reversible U ∧ URTM.Spec.NStates U = m ∧
    URTM.Spec.NSyms U = n ∧ URTM.Spec.IsUTMStrict U

theorem Realized.succ_states {m n : ℕ} (h : Realized m n) : Realized (m + 1) n := by
  obtain ⟨U, hd, hr, hm, hn, hu⟩ := h
  exact ⟨addState U, addState_det hd, addState_rev hr, by rw [nStates_addState, hm],
    by rw [nSyms_addState, hn], IsUTMStrict.of_conservativeExt (conservativeExt_addState U) hu⟩

theorem Realized.succ_syms {m n : ℕ} (h : Realized m n) : Realized m (n + 1) := by
  obtain ⟨U, hd, hr, hm, hn, hu⟩ := h
  obtain ⟨r, hrU⟩ := List.exists_mem_of_ne_nil U (IsUTMStrict.ne_nil hu)
  have hp : r.p ∈ U.map Quint.p := List.mem_map_of_mem hrU
  exact ⟨addSym U r.p, addSym_det hd _, addSym_rev hr _, by rw [nStates_addSym hp, hm],
    by rw [nSyms_addSym, hn], IsUTMStrict.of_conservativeExt (conservativeExt_addSym U _) hu⟩

theorem Realized.add_states {m n : ℕ} (h : Realized m n) : ∀ k, Realized (m + k) n
  | 0 => h
  | k + 1 => (h.add_states k).succ_states

theorem Realized.add_syms {m n : ℕ} (h : Realized m n) : ∀ k, Realized m (n + k)
  | 0 => h
  | k + 1 => (h.add_syms k).succ_syms

/-- **実現できる点の集合は上に閉じる**。 -/
theorem Realized.mono {m n m' n' : ℕ} (h : Realized m n) (hm : m ≤ m') (hn : n ≤ n') :
    Realized m' n' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (h.add_states k).add_syms l

/-- **実現できない点の集合は下に閉じる**（`Realized.mono` の対偶）。 -/
theorem not_realized_anti {m n m' n' : ℕ} (h : ¬ Realized m' n') (hm : m ≤ m') (hn : n ≤ n') :
    ¬ Realized m n :=
  fun h' => h (h'.mono hm hn)

/-- 点 `p` が点 `q` を**支配する**: 状態数も記号数も `q` 以下で、`q` と異なる。 -/
def Dominates (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ p ≠ q

/-- 実現できる点が支配する点は実現できる。 -/
theorem Realized.of_dominates {p q : ℕ × ℕ} (hp : Realized p.1 p.2) (h : Dominates p q) :
    Realized q.1 q.2 :=
  hp.mono h.1 h.2.1

/-! ### ライブラリの中で示せる下界 -/

/-- 実現できる点の状態数は 1 以上（URTM の表は空でない）。 -/
theorem Realized.one_le_states {m n : ℕ} (h : Realized m n) : 1 ≤ m := by
  obtain ⟨U, -, -, rfl, -, hu⟩ := h
  obtain ⟨r, hrU⟩ := List.exists_mem_of_ne_nil U (IsUTMStrict.ne_nil hu)
  rw [nStates_eq_card]
  exact Finset.card_pos.2 ⟨r.p, List.mem_toFinset.2 (List.mem_map_of_mem hrU)⟩

/-- 記号数は空白を数えるので 1 以上。 -/
theorem one_le_nSyms (U : List Quint) : 1 ≤ NSyms U := by
  rw [nSyms_eq_card]
  exact Finset.card_pos.2 ⟨0, by simp⟩

theorem not_realized_zero_states (n : ℕ) : ¬ Realized 0 n := fun h => by
  have := h.one_le_states; omega

theorem not_realized_zero_syms (m : ℕ) : ¬ Realized m 0 := by
  rintro ⟨U, -, -, -, hn, -⟩
  have := one_le_nSyms U; omega

/-! ### 具体例 -/

namespace Examples

/-- 状態の追加と記号の追加の数え方の確認（`flip` は 1 状態・2 記号）。 -/
example : NStates flip = 1 ∧ NSyms flip = 2 := by decide
example : NStates (addState flip) = 2 ∧ NSyms (addState flip) = 2 := by decide
example : NStates (addSym flip 0) = 1 ∧ NSyms (addSym flip 0) = 3 := by decide
example : Deterministic (addSym flip 0) ∧ Reversible (addSym flip 0) :=
  ⟨addSym_det flip_det 0, addSym_rev flip_rev 0⟩

/-- 出発状態でない状態から記号を足すと、状態数が増える（`nStates_addSym` の仮定が要る例）。 -/
example : NStates (addSym flip 5) = 2 := by decide

/-- `Dominates` は向きを持つ（`(9,8)` は `(10,8)` を支配し、逆は成り立たない）。 -/
example : Dominates (9, 8) (10, 8) ∧ ¬ Dominates (10, 8) (9, 8) := by unfold Dominates; decide

end Examples

end URTM.Lib
