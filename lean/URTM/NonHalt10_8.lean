/-
  Q08: urtm10-8.txt の「It does not halt.」の試験例を一般定理経由で非停止と証明する。

  記述ファイル urtm10-8.txt のコメントアウトされた試験例
    initial_conf([begin_,10,[b,n,y,n,*,n,n,*,b,$,n,n,y,n,b,b,b,b,b]]).
    %% It does not halt.
  を `tools/gen_ctsh_lean.py` の `decode` と同じ規則で CTSH (C, w) に読み戻すと
    C = [[N,N], [N,Y,N]]、w = [N,N,Y,N]
  になる（`docs/07_ctsh_lean_plan.md` §3.3 の生成物 `lean/URTM/Gen/C10_8.lean` の run9 が
  2000 ステップの有界検査で非停止を確かめているのと同じ例）。この CTSH は

    (w, 0) --N--> (NYN, 1) --N--> (YN, 2) --Y--> (w, 0)

  とちょうど 3 ステップで自分自身に戻る周期を持ち、周期中の 3 状態はどれも停止 ID でない。
  この 3 状態の集合は `step?` で閉じている（`Closed`、`decide` で確かめる）ので、CStep の決定性
  （`cstep_func`）から (w,0) を起点とする任意の n ステップの到達先はこの 3 状態のいずれかで
  （`closed_run`）、`CHaltsIn C n (w,0) f` は任意の n, f で偽になる（`not_halts`）。`urtm10_8_simulates_ctsh` / `urtm4_88_simulates_ctsh` の第 3 項（停止の同値）
  から URTM(10,8) / URTM(4,88) がこの初期配置から停止しないことが従う。
-/
import URTM.CTSH10_8

namespace URTM.CTSH.NonHalt10_8

open URTM URTM.KState URTM.CTSH URTM.CTSH.U10_8 URTM.Gen.K10_8

/-- urtm10-8.txt の「It does not halt.」の例（コメントアウトされた 2 番目の initial_conf、
    pos = 10）を読み戻した CTSH。 -/
def C : CTSH := [[Ch.N, Ch.N], [Ch.N, Ch.Y, Ch.N]]

/-- 同じ例の初期語。 -/
def w : List Ch := [Ch.N, Ch.N, Ch.Y, Ch.N]

/-- 1 ステップ後の ID（先頭の N を消去、相 0 → 1）。 -/
def w1 : List Ch := [Ch.N, Ch.Y, Ch.N]

/-- 2 ステップ後の ID（先頭の N を消去、相 1 → 2）。 -/
def w2 : List Ch := [Ch.Y, Ch.N]

/-- ID の有限集合 L が `step?` で閉じている: どの ID も相が k 未満で後続を持ち、後続も L に入る。 -/
def Closed (C : CTSH) (L : List ID) : Bool :=
  L.all fun s => decide (s.2 < C.k) && match step? C s with
    | some s' => L.contains s'
    | none => false

/-- 閉じた集合 L から出発した計算は L に留まり、停止 ID に達しない（決定性 `cstep_func` による）。 -/
theorem closed_run {C : CTSH} {L : List ID} (hL : Closed C L = true) {n : Nat} {s f : ID}
    (hs : s ∈ L) (h : CStepN C n s f) : f ∈ L ∧ ¬ Halting C f := by
  have key : ∀ s ∈ L, s.2 < C.k ∧ ∃ s', step? C s = some s' ∧ s' ∈ L := by
    intro s hs
    have := List.all_eq_true.mp hL s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    refine ⟨this.1, ?_⟩
    split at this
    · next s' h => exact ⟨s', h, by simpa using this.2⟩
    · exact absurd this.2 (by simp)
  induction h with
  | refl s =>
    obtain ⟨hk, s', hs', -⟩ := key s hs
    exact ⟨hs, fun hh => (halting_iff_noStep C s.1 s.2 hk).mp hh s' (step?_sound hk hs')⟩
  | cons h₁ _ ih =>
    obtain ⟨hk, s'', hs'', hL''⟩ := key _ hs
    exact ih (cstep_func (step?_sound hk hs'') h₁ ▸ hL'')

/-- **CTSH は非停止**: `(w,0)` から出発すると、任意の `n` ステップの計算過程は停止 ID に
    達しない。 -/
theorem not_halts : ∀ n f, ¬ CHaltsIn C n (w, 0) f := fun _ _ ⟨h, hh⟩ =>
  (closed_run (L := [(w, 0), (w1, 1), (w2, 2)]) (by decide) (by simp) h).2 hh

/-- **系（URTM(10,8) の非停止）**: 記述ファイル urtm10-8.txt の「It does not halt.」の
    試験例から U10_8 を動かすと、どのステップ数でも停止しない。 -/
theorem urtm10_8_not_halts : ∀ N e, ¬ HaltsIn T N (encC C w) e :=
  (urtm10_8_simulates_ctsh C w).2.2.mp not_halts

/-- **系（URTM(4,88) の非停止）**: 定理 A の変換 `conv T qs ss` を符号化 `enc T (canonOff T qs)`
    を通して見ても、同じ初期配置から停止しない。 -/
theorem urtm4_88_not_halts :
    ∀ N e, ¬ HaltsIn (conv T qs ss) N ((enc T (canonOff T qs)) (encC C w)) e := by
  obtain ⟨-, -, -, -, -, -, hiff⟩ := urtm4_88_simulates_ctsh C w
  exact hiff.mp not_halts

end URTM.CTSH.NonHalt10_8
