/-
  URTM(6,48)（1 ブロック 3 状態の変換の**密な版** ∘ URTM(10,8)。旧リポ small-urtm-autoresearch の
  docs/08 が 2026-08-22 に得た点）が任意の CTSH を模倣すること。

  * 密な版の一般定理 `URTM.KStatePure.pconv_main`（KStatePureDense.lean）を、(10,8) の Q₊ と Q₋ を
    1 ブロックずつにしたブロック分け `LD` に当てる。状態 6（2 ブロック × 3）、記号 48
    （素の 8 個と計数 [i, s]、i = 0..4）。
  * (10,8) の CTSH 模倣と「疑似状態以外で止まらない」（`U6_45.nostuck10`）を合成する。
  * 旧リポの表とは、疑似状態へ入る規則 A' の扱いだけが違う（旧リポは落として「規則が無いこと」で止めていた。
    ここでは疎版の (6,45) と同じく 1 ステップで疑似状態へ写す）。状態数と記号数は変わらない。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSH6_45Main
import URTM.KStatePureDense

set_option maxRecDepth 100000

namespace URTM.CTSH.U6_48

open URTM URTM.KState URTM.KStateSparse URTM.KStatePure URTM.CTSH URTM.Gen.K10_8

/-- ブロック分け: Q₊（右移動で入る状態）と Q₋ を 1 ブロックずつ。 -/
def blocksD : List (List St) := [qs.filter (fun q => dir T q == .R), qs.filter (fun q => dir T q == .L)]
def LD : Layout St := layoutOf T blocksD

theorem hGL : GoodL T LD qs := by decide +kernel
theorem hG : Good T LD := good_of_L hQ hGL

/-- 記号の全体（素の 8 個と計数 [i, s]、i = 0..4）。 -/
def symD : List (KSym Sy) := ss.map .pl ++ (List.range 5).flatMap (fun i => ss.map (.ctr i))
/-- 状態の全体（2 ブロック × 3）。 -/
def stD : List PSt := [.z .R 0, .z .L 0, .o .R 0, .z .L 1, .z .R 1, .o .L 1]

theorem syms_sts : ∀ ρ ∈ pconv T LD ss, ρ.s ∈ symD ∧ ρ.t ∈ symD ∧ ρ.p ∈ stD ∧ tgtIn stD ρ.q = true := by
  decide +kernel
theorem card : symD.length = 48 ∧ symD.Nodup ∧ stD.length = 6 ∧ stD.Nodup ∧
    (pconv T LD ss).length = 223 := by decide +kernel

/-- **主定理（URTM(6,48) は任意の CTSH を模倣する）**。T' = `pconv T LD ss`（密な版を (10,8) に適用。
    状態は 6 要素の `stD`・記号は 48 要素の `symD` に入る・規則 223 本・決定的可逆）を
    符号化 `E = penc T LD` を通して見ると、任意の CTSH C と初期語 w について停止・停止配置・非停止が対応する。 -/
theorem urtm6_48_simulates_ctsh (C : CTSH) (w : List Ch) :
    let T' := pconv T LD ss
    let E := penc T LD
    Deterministic T' ∧ Reversible T' ∧
    (∀ ρ ∈ T', ρ.p ∈ stD ∧ ∀ x, ρ.q = .go x → x ∈ stD) ∧ stD.length = 6 ∧ stD.Nodup ∧
    (∀ ρ ∈ T', ρ.s ∈ symD ∧ ρ.t ∈ symD) ∧ symD.length = 48 ∧ symD.Nodup ∧ T'.length = 223 ∧
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ N rm, n ≤ N ∧ HaltsIn T' N (E (U10_8.encC C w)) (E (U10_8.finCfg C vf mf rm))) ∧
    (∀ N e, HaltsIn T' N (E (U10_8.encC C w)) e →
      ∃ n vf mf rm, CHaltsIn C n (w, 0) (vf, mf) ∧ e = E (U10_8.finCfg C vf mf rm)) ∧
    ((∀ n f, ¬ CHaltsIn C n (w, 0) f) ↔ (∀ N e, ¬ HaltsIn T' N (E (U10_8.encC C w)) e)) := by
  intro T' E
  obtain ⟨hD', hR', hF, hB, hN⟩ := pconv_main (qs := qs) (ss := ss) hW hD hR hQ hS hG
  obtain ⟨hsl, hsn, hql, hqn, hlen⟩ := card
  have hs := sts_syms_of (M := T') syms_sts
  refine ⟨hD', hR', hs.1, hql, hqn, hs.2, hsl, hsn, hlen,
    compose_ctsh E (U6_45.finCfg10_pseudo C) (U6_45.nostuck10 C w) (U10_8.urtm10_8_simulates_ctsh C w) hF hB hN⟩

end URTM.CTSH.U6_48
