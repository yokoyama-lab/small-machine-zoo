/-
  **Morita の未解決問題 B1 の否定**（Morita 2017, p.143）: 与えられた RTM を模倣する 2 状態の RTM を
  作れるか。→ **作れない RTM がある**。

  `UnivTable.lean` の `tblU`（停止が決定不能な五つ組表。可逆ではない）を、`RevHist.lean` の
  履歴トラック方式で可逆化した表 `revU` を作る。`revU` は決定的かつ可逆（Def. 5.3/5.4 の字義）で、
  入力 `encT (zidU x)`（`revU` の ID）から止まる ⟺ ⟦x⟧(0) が定義される。よって `revU` の停止問題は
  ID(`revU`) の上で決定不能で、`not_simulates_of_undecidable` と同じ論法で、どの 2 状態 RTM にも
  （Def. 5.8 の意味で、ID(`revU`) の各 α について）模倣されない。
-/
import URTMMeta.RevHist

namespace URTM.Meta
open URTM URTM.TwoState

/-! ### 可逆性の判定は空虚でない -/

/-- 次状態が同じ 2 規則で、方向が同じ・書く記号が違う: 可逆。 -/
example : reversible [⟨0, 0, 1, .R, 1⟩, ⟨0, 1, 0, .R, 1⟩] = true := by decide

/-- 次状態が同じ 2 規則で、書く記号が同じ: 可逆でない（決定的ではある）。 -/
example : reversible [⟨0, 0, 1, .R, 1⟩, ⟨0, 1, 1, .R, 1⟩] = false ∧
    deterministic [⟨0, 0, 1, .R, 1⟩, ⟨0, 1, 1, .R, 1⟩] = true := by decide

/-- 次状態が同じ 2 規則で、方向が違う: 可逆でない。 -/
example : reversible [⟨0, 0, 1, .R, 1⟩, ⟨0, 1, 0, .L, 1⟩] = false := by decide

/-- `tblU` は可逆でない（だから可逆化が要る）とまでは示さない。可逆化の定理は元の表の可逆性を
    仮定しないので、`tblU` が可逆かどうかに依らない。 -/
theorem revT_any_reversible (src : List Quint) :
    deterministic (revT src) = true ∧ reversible (revT src) = true :=
  ⟨revT_deterministic src, revT_reversible src⟩

/-! ### 停止が決定不能な可逆 TM -/

/-- **停止が決定不能な、決定的かつ可逆な 1 テープ五つ組 TM**。 -/
noncomputable def revU : List Quint := revT tblU

theorem revU_deterministic : deterministic revU = true := revT_deterministic tblU

theorem revU_reversible : reversible revU = true := revT_reversible tblU

theorem zidU_syms (x : ℕ) : ∀ a ∈ (zidU x).2.1 ++ (zidU x).2.2, a = 0 ∨ a ∈ symsOf tblU :=
  (IDOf_tblU_zidU x).2

/-- 入力 x の初期 ID。 -/
noncomputable def zidR (x : ℕ) : ZID := encT (zidU x)

theorem zidR_primrec : Primrec zidR := encT_primrec.comp zidU_primrec

/-- **`zidR x` は `revU` の ID**（`IDOf`）。 -/
theorem IDOf_revU_zidR (x : ℕ) : IDOf revU (zidR x) := by
  obtain ⟨r, hr, hp, -⟩ := mem_tblU_default (default : Γ₁)
  exact IDOf_encT tblU (zidU x) (zidU_syms x) ⟨r, hr, hp⟩

/-- **`revU` の停止 ⟺ `tblU` の停止**。 -/
theorem revU_halts_iff_tblU (x : ℕ) : ZHalts revU (zidR x) ↔ ZHalts tblU (zidU x) :=
  revT_halts_iff tblU (zidU x) (zidU_syms x)

/-- **`revU` の停止 ⟺ 部分再帰関数の停止**。 -/
theorem revU_halts_iff (x : ℕ) :
    ZHalts revU (zidR x) ↔ ((Denumerable.ofNat Nat.Partrec.Code x).eval 0).Dom := by
  rw [revU_halts_iff_tblU, tblU_halts_iff]

/-- **`revU` の停止問題は、`revU` の ID の上で決定不能**。 -/
theorem revU_undecidable :
    ¬ ∃ f : ZID → Bool, Computable f ∧ ∀ α, IDOf revU α → (ZHalts revU α ↔ f α = true) := by
  rintro ⟨f, hf, hfe⟩
  apply tblU_undecidable
  refine ComputablePred.computable_iff.mpr
    ⟨fun x => f (zidR x), hf.comp zidR_primrec.to_comp, ?_⟩
  funext x
  apply propext
  rw [← revU_halts_iff_tblU]
  exact hfe _ (IDOf_revU_zidR x)

theorem exists_RTM_undecidable : ∃ T : List Quint, deterministic T = true ∧ reversible T = true ∧
    ¬ ∃ f : ZID → Bool, Computable f ∧ ∀ α, IDOf T α → (ZHalts T α ↔ f α = true) :=
  ⟨revU, revU_deterministic, revU_reversible, revU_undecidable⟩

/-! ### B1 の否定 -/

/-- `revU` は、どの 2 状態 RTM にも（Def. 5.8 の意味で、ID(`revU`) の各 α について）模倣されない。 -/
theorem no_two_state_simulates_revU (tbl : List Quint) (q₀ q₁ qf : Nat)
    (hT : TwoStateRTM tbl q₀ q₁ qf) : ¬ SimulatesTM tbl revU := by
  rintro ⟨c, d, hc, hd, h⟩
  -- 定数列挙に持ち上げて `enum_halting_computable` を使う
  have hE : SimulatesEnum tbl (fun _ => revU) :=
    ⟨fun p => c p.2, d, hc.comp Computable.snd, hd, fun _ α hα => h α hα⟩
  obtain ⟨f, hf, hfe⟩ := enum_halting_computable hT hE
  exact revU_undecidable ⟨fun α => f (0, α),
    hf.comp (Computable.pair (Computable.const 0) Computable.id), fun α hα => hfe (0, α) hα⟩

/-- **定理（Morita B1 の否定的解決）**: 決定的かつ可逆な 1 テープ五つ組 TM T で、
    どの 2 状態 RTM にも模倣されないものがある。 -/
theorem no_two_state_simulates_some_RTM :
    ∃ T : List Quint, deterministic T = true ∧ reversible T = true ∧
      ∀ tbl q₀ q₁ qf, TwoStateRTM tbl q₀ q₁ qf → ¬ SimulatesTM tbl T :=
  ⟨revU, revU_deterministic, revU_reversible, no_two_state_simulates_revU⟩

/-- 同じことを TM の列挙 `tmOf`（`Morita.lean`）の番号で。 -/
theorem no_two_state_simulates_some_RTM_enum :
    ∃ n : ℕ, deterministic (tmOf n) = true ∧ reversible (tmOf n) = true ∧
      ∀ tbl q₀ q₁ qf, TwoStateRTM tbl q₀ q₁ qf → ¬ SimulatesTM tbl (tmOf n) :=
  ⟨tmIndex revU, by rw [tmOf_index]; exact revU_deterministic,
    by rw [tmOf_index]; exact revU_reversible,
    by rw [tmOf_index]; exact no_two_state_simulates_revU⟩

/-! ### 空虚でないこと（小さな具体例）

`eraser` は 1 と 2 を消しながら右へ進み、空白で止まる表で、**可逆でない**（2 規則が同じ次状態・同じ方向・
同じ書込記号）。可逆化した `revT eraser`（217 規則）は決定的かつ可逆で、入力 [1, 2, 1] の符号化から
34 歩以内に止まる（カーネルの `decide` で計算。ネイティブ評価は使わない）。`revT_halts_iff` で
元の表の停止へ戻せる。 -/

/-- 1 と 2 を消しながら右へ進み、空白で止まる（可逆でない）。 -/
def eraser : List Quint := [⟨0, 1, 0, .R, 0⟩, ⟨0, 2, 0, .R, 0⟩]

example : reversible eraser = false ∧ deterministic eraser = true := by decide

example : reversible (revT eraser) = true ∧ deterministic (revT eraser) = true :=
  ⟨revT_reversible eraser, revT_deterministic eraser⟩

set_option maxRecDepth 100000 in
theorem revT_eraser_halts : zrun (revT eraser) 34 (encT (0, [], [1, 2, 1])) = none := by decide

/-- 可逆化した表の停止から、元の表の停止を得る（停止の一致が実際に使える）。 -/
theorem eraser_halts : ZHalts eraser (0, [], [1, 2, 1]) :=
  (revT_halts_iff eraser (0, [], [1, 2, 1]) (by decide)).mp ⟨34, revT_eraser_halts⟩

end URTM.Meta
