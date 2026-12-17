/-
  URTM(12,21)（ブロック分け × 役割の併合 × ε ∘ URTM(32,3)、docs/22_eps_blocks_2026-09-28.md §3.1（εB））が
  任意の CTSH を模倣すること。

  * 一般定理 `URTM.KStateBlocks.bconv_main`（KStateBlocks.lean）は、T' が決定的であること（具体機械では
    カーネルの `decide`）と、T の実行が疑似状態以外で止まらない（`NoStuck`）ことを仮定に、
    1 ステップ・停止・非停止の対応を与える。
  * (32,3) の CTSH 模倣の主定理 `urtm32_3_simulates_ctsh`（CTSH32_3Main.lean）と、
    「疑似状態以外で止まらない」（`nostuck32`、このファイルで (10,8) の `nostuck10` と同じ手順で示す）を合成する。
  * 具体の T' = `bconv T spB qsB ssB` は生成モジュール `URTM.Gen.KB12_21`（tools/gen_blocks_lean.py）にあり、
    `tools/kstate_blocks.py` の表 `TpyB`（解は results/kstate_blocks/records/urtm12-21.json）と
    規則の並びまで一致し（`decide +kernel`）、ブロック (3,3)、状態は `Fin 12`（どれも現れる）、
    記号の全体 `symB` は 21 要素、規則は 210 本。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSH32_3Main
import URTM.Gen.KB12_21

namespace URTM.CTSH.U12_21

open URTM URTM.KState URTM.KStateSparse URTM.KStateBlocks URTM.CTSH URTM.Gen.K32_3
open URTM.Gen.KB12_21 (spB qsB ssB TpyB symB)

/-- (32,3) の停止配置 `finCfg32` の状態は疑似状態（null か halt）。 -/
theorem finCfg32_pseudo (C : CTSH) (vf : List Ch) (mf : Nat) (rm : List Ch) :
    ∃ h, (U32_3.finCfg32 C vf mf rm).st = .halt h := by
  cases vf with
  | nil => exact ⟨_, rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

/-- (32,3) を Morita の初期配置から動かすと、疑似状態以外では止まらない
    （規則の無い組 (q, s) に出会わない）。 -/
theorem nostuck32 (C : CTSH) (w : List Ch) : NoStuck T (U32_3.encC32 C w) := by
  intro N e he
  obtain ⟨n, vf, mf, rm, _, rfl⟩ := (U32_3.urtm32_3_simulates_ctsh C w).2.1 N e he
  exact finCfg32_pseudo C vf mf rm

/-- **主定理（URTM(12,21) は任意の CTSH を模倣する）**。T' = `bconv T spB qsB ssB`
    （ブロック (3,3)・役割の併合・ε を (32,3) に適用したもの。状態は `Fin 12`・記号は 21 要素の `symB` に入る・
    規則 210 本・決定的可逆、Python の生成表 `TpyB` と一致）を符号化 `E = benc T spB` を通して見ると、
    任意の CTSH C と初期語 w について:

    1. C が (w, 0) から n ステップで停止 ID (vf, mf) に達するなら、T' は E (encC C w) から
       n ステップ以上で停止し、停止配置は E (finCfg C vf mf rm)。
    2. 逆に T' が E (encC C w) から停止するなら、C も (w, 0) から停止し、停止配置は 1 の形。
    3. C が停止しない ⇔ T' が停止しない。 -/
theorem urtm12_21_simulates_ctsh (C : CTSH) (w : List Ch) :
    let T' := bconv T spB qsB ssB
    let E := benc T spB
    Deterministic T' ∧ Reversible T' ∧ (∀ x : Fin 12, ∃ ρ ∈ T', ρ.p = x) ∧
    (∀ ρ ∈ T', ρ.s ∈ symB ∧ ρ.t ∈ symB) ∧ symB.length = 21 ∧ symB.Nodup ∧
    T'.length = 210 ∧ T' = TpyB ∧
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T' N (E (U32_3.encC32 C w)) (E (U32_3.finCfg32 C vf mf rm))) ∧
    (∀ N e, HaltsIn T' N (E (U32_3.encC32 C w)) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = E (U32_3.finCfg32 C vf mf rm)) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T' N (E (U32_3.encC32 C w)) e)) := by
  intro T' E
  obtain ⟨hD', hR', hsym, hsl, hsn, hst, hlen, hT, -, hF, hB, hN⟩ := URTM.Gen.KB12_21.main
  exact ⟨hD', hR', hst, hsym, hsl, hsn, hlen, hT,
    compose_ctsh E (finCfg32_pseudo C) (nostuck32 C w) (U32_3.urtm32_3_simulates_ctsh C w) hF hB hN⟩

end URTM.CTSH.U12_21
