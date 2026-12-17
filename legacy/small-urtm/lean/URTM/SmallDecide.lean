/-
  小さい RTM の停止問題の決定可能性: **段階 1 を m 状態 n 記号へ一般化**。**手書き**。

  (3,2) の `halts_iff_bound3`（`ThreeDecide.lean`）は、状態 0, 1, 2 を `Conf2` の向きの欄に詰めて
  窓の番号づけ `ccode` を使い回していた（状態数 3 に固有）。閉包の検査 `closedR` と
  `right_bound`（`ThreeClosure.lean`）は状態数にも記号数にも依らないので、鳩の巣の段だけを
  「状態 × 窓の番号」の番号づけ `mcode` に替えれば、働く状態が m 未満・記号が n 未満の表へそのまま移る。
  (4,2)・(3,3) の非存在（docs/42）の段階 1 の健全性。
-/
import URTM.ThreeDecide

namespace URTM.Small
open URTM URTM.TwoState URTM.Three

/-- 働く状態は m 未満（どの規則もそこから出る）。 -/
def SrcM (m : Nat) (tbl : List Quint) : Prop := ∀ r ∈ tbl, r.p < m

theorem st_ltM {m : Nat} {tbl : List Quint} {c : QConf} {T : Nat} (hR : QHaltRun tbl c T)
    (hsrc : SrcM m tbl) (t : Nat) (ht : t < T) : (qtr tbl c t).st < m := by
  obtain ⟨r, hr, hf, _⟩ := qstep_some (hR.step t ht)
  obtain ⟨_, hp, _⟩ := find?_spec hf
  rw [← hp]; exact hsrc r hr

/-- 窓の番号づけ用に、向きの欄を固定した `Conf2`。 -/
def toC2L (c : QConf) : Conf2 := ⟨c.tape, c.pos, Dir.L⟩

/-- 状態 × 窓 [lo, lo+W) の配置の番号。 -/
def mcode (n : Nat) (lo : Int) (W : Nat) (c : QConf) : Nat :=
  c.st * csize n W + ccode n lo W (toC2L c)

/-- 止まる実行の歩数の上界（m 状態 n 記号）。 -/
def boundMN (m n MR ML : Nat) (a b : Int) : Nat :=
  m * csize n ((b + MR) - (a - ML) + 1).toNat + 1

theorem mcode_lt {m n : Nat} {lo : Int} {W : Nat} {c : QConf} (hst : c.st < m)
    (h : InWin n lo W (toC2L c)) : mcode n lo W c < m * csize n W := by
  have hk := ccode_lt h
  unfold mcode
  have : (c.st + 1) * csize n W ≤ m * csize n W := Nat.mul_le_mul_right _ hst
  rw [Nat.succ_mul] at this
  omega

theorem mcode_inj {n : Nat} {lo : Int} {W : Nat} {c₁ c₂ : QConf}
    (h₁ : InWin n lo W (toC2L c₁)) (h₂ : InWin n lo W (toC2L c₂))
    (h : mcode n lo W c₁ = mcode n lo W c₂) : c₁ = c₂ := by
  have hk₁ := ccode_lt h₁
  have hk₂ := ccode_lt h₂
  have hS : 0 < csize n W := by omega
  unfold mcode at h
  have hd : ∀ (s k : Nat), k < csize n W → (s * csize n W + k) / csize n W = s := by
    intro s k hk
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hk, Nat.zero_add]
  have hm : ∀ (s k : Nat), k < csize n W → (s * csize n W + k) % csize n W = k := by
    intro s k hk
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have est : c₁.st = c₂.st := by
    rw [← hd c₁.st _ hk₁, ← hd c₂.st _ hk₂, h]
  have ek : ccode n lo W (toC2L c₁) = ccode n lo W (toC2L c₂) := by
    rw [← hm c₁.st _ hk₁, ← hm c₂.st _ hk₂, h]
  have he := ccode_inj h₁ h₂ ek
  unfold toC2L at he
  injection he with htape hpos _
  cases c₁; cases c₂
  simp only at est htape hpos
  rw [est, htape, hpos]

/-- **有界停止（m 状態 n 記号）**: 働く状態が m 未満、記号が n 未満で閉じた表が、両側の閉包の検査に
    通るなら、窓 [a, b] の外が空白の配置から止まる実行は `boundMN` 歩以内に止まる。
    `halts_iff_bound3` の一般化（m = 3, n = 2 で同じ形）。 -/
theorem halts_iff_boundMN {tbl : List Quint} {m n : Nat} (hsrc : SrcM m tbl) (hcl : QClosed tbl n)
    (hdir : DirConsistent tbl)
    {CR CL : List (List Nat)} {MR ML : Nat}
    (hRc : closedR tbl CR MR = true) (hLc : closedR (mirTbl tbl) CL ML = true)
    (c : QConf) (a b : Int) (ha : a ≤ c.pos) (hb : c.pos ≤ b)
    (hz : ∀ x, (x < a ∨ b < x) → c.tape x = 0) (hn : ∀ x, c.tape x < n) :
    QHalts tbl c ↔ qrun tbl (boundMN m n MR ML a b) c = none := by
  constructor
  · intro hH
    obtain ⟨T, hR⟩ := qhalts_haltRun hH
    have hr := right_bound hR hdir hRc b hb (fun x hx => hz x (Or.inr hx))
    have hl := left_bound hR hdir hLc a ha (fun x hx => hz x (Or.inl hx))
    obtain ⟨W, hW⟩ : ∃ W : Nat, W = ((b + MR) - (a - ML) + 1).toNat := ⟨_, rfl⟩
    have hWi : (W : Int) = (b + MR) - (a - ML) + 1 := by rw [hW]; omega
    have hinw : ∀ t, t ≤ T → InWin n (a - ML) W (toC2L (qtr tbl c t)) := by
      intro t ht
      refine ⟨hl t ht, by have := hr t ht; show (qtr tbl c t).pos < a - ML + W; omega, ?_,
        hR.tape_lt hcl hn t ht⟩
      intro x hx
      show (qtr tbl c t).tape x = 0
      have := hR.cell_frozen x 0 t (by omega) (fun u _ h2 he => by
        have h1 := hl u (by omega); have h2' := hr u (by omega)
        unfold QP at he; rw [he] at h1 h2'; omega)
      rw [Nat.zero_add] at this
      rw [this]; exact hz x (by omega)
    obtain ⟨N, hN⟩ : ∃ N : Nat, N = m * csize n W := ⟨_, rfl⟩
    have hTle : T ≤ N := by
      rcases Nat.lt_or_ge N T with hbig | hok
      · obtain ⟨i, j, hij, hjK, hq⟩ := pigeon N
          (fun t => mcode n (a - ML) W (qtr tbl c t))
          (fun t ht => by
            rw [hN]
            exact mcode_lt (st_ltM hR hsrc t (by omega)) (hinw t (by omega)))
        exfalso
        exact hR.no_repeat i j hij (by omega)
          (mcode_inj (hinw i (by omega)) (hinw j (by omega)) hq)
      · exact hok
    have := hR.dead
    exact qrun_none_mono tbl c (T + 1) _ this (by unfold boundMN; rw [← hW, ← hN]; omega)
  · intro h; exact ⟨_, h⟩

end URTM.Small
