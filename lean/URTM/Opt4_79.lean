/-
  URTM(4,79)（定理 A の疎版 ∘ URTM(13,7)、`URTM.Gen.KS13_7`）の番号付けが**最適**であること。

  疎版の記号数は、素の記号 n と、方向ごとの cost（`SparseOpt.cost`、Σ_{k} u(drop k L)）の和になる
  （この機械では `sparseUniverse` の長さそのものと等しいことを `decide` で確かめる: 79 = 7 + cost₊ + cost₋）。
  `tools/kstate_sparse_k4.py` が部分集合の動的計画法で選んだ並び（`qsS`）の cost₊・cost₋ は、
  Q₊・Q₋ のどの並べ替えの cost 以下でもある（`SparseOpt.cost_ge`。表は Lean の `dpTable` を証明書に使い、
  局所条件 `Loc` をカーネルで検査する）。

  `optimal_all`: 状態のどの並び `qs'` でも |sparseUniverse T qs' ss| ≥ 79（記号数 = |ss| + cost₊ + cost₋ は
  `SparseOpt.sparseUniverse_length` で任意の並びについて一般に示す）。

  主張しないこと: 番号の割当てを「Q₊ に 1..m₊、Q₋ に m₊+1..m」（`canonOff`）の形に限った中での最小である。
  変換そのもの（定理 A）の別の設計や、別の元機械を使った場合の最小は主張しない。

  生成モジュールに依存するので、`tools/gen_all_lean.sh`（CI）が書く `URTM.lean` 経由でビルドされる。
  未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.Gen.KS13_7
import URTM.SparseOpt

set_option maxRecDepth 100000

namespace URTM.Opt4_79

open URTM URTM.KState URTM.KStateSparse URTM.SparseOpt URTM.Gen.K13_7 URTM.Gen.KS13_7

def Lp : List St := plusList T qsS
def Lm : List St := minusList T qsS
def Fp (v : List Bool) : Nat := lookup (dpTable (needB T) ss Lp) v
def Fm (v : List Bool) : Nat := lookup (dpTable (needB T) ss Lm) v

theorem shape : Lp.length = 8 ∧ Lm.length = 5 ∧ Lp.Nodup ∧ Lm.Nodup := by decide +kernel

/-- 記号数の内訳: 79 = 7（素の記号）+ cost₊ + cost₋。 -/
theorem count_eq : (sparseUniverse T qsS ss).length = ss.length + cost (needB T) ss Lp + cost (needB T) ss Lm ∧
    ss.length = 7 ∧ cost (needB T) ss Lp = 40 ∧ cost (needB T) ss Lm = 32 := by decide +kernel

theorem locP : Loc (needB T) ss Lp Fp := by decide +kernel
theorem locM : Loc (needB T) ss Lm Fm := by decide +kernel

theorem topP : Fp (Lp.map (fun _ => true)) = cost (needB T) ss Lp := by decide +kernel
theorem topM : Fm (Lm.map (fun _ => true)) = cost (needB T) ss Lm := by decide +kernel

/-- **最適性**: Q₊ と Q₋ のどの並べ替え（番号付け）でも、cost は選んだ並びの cost 以上。
    したがって、この形の番号付けの中で (13,7) の疎版の記号数は 79 が最小。 -/
theorem optimal (Lp' Lm' : List St) (hp : Lp'.Perm Lp) (hm : Lm'.Perm Lm) :
    (sparseUniverse T qsS ss).length ≤ ss.length + cost (needB T) ss Lp' + cost (needB T) ss Lm' ∧
    (sparseUniverse T qsS ss).length = 79 := by
  have h1 := cost_ge (needB T) ss shape.2.2.1 locP hp
  have h2 := cost_ge (needB T) ss shape.2.2.2 locM hm
  rw [topP] at h1; rw [topM] at h2
  refine ⟨?_, card.2.1⟩
  rw [count_eq.1]; omega

/-- **最適性（すべての番号付け）**: 状態を重複なく並べ尽くす列 `qs'` のどれを選んでも
    （番号 `canonOff T qs'` は Q₊ に 1..m₊、Q₋ に m₊+1..m をその並び順で割り当てる）、
    疎版の記号数 |sparseUniverse T qs' ss| は 79 以上。記号数が |ss| + cost₊ + cost₋ に等しいことは
    任意の並びで成り立つ（`SparseOpt.sparseUniverse_length`）。 -/
theorem optimal_all (qs' : List St) (hn : qs'.Nodup) (hQ : ∀ q, q ∈ qs') :
    79 ≤ (sparseUniverse T qs' ss).length := by
  have hS : qsS.Nodup := by decide
  have hp : qs'.Perm qsS := List.perm_iff_count.2 fun a => by
    have := List.nodup_iff_count.1 hn a; have := List.nodup_iff_count.1 hS a
    have := List.count_pos_iff.2 (hQ a); have := List.count_pos_iff.2 (hQS a); omega
  rw [sparseUniverse_length T hn ss]
  have hP : (plusList T qs').Perm Lp := hp.filter _
  have hM : (minusList T qs').Perm Lm := hp.filter _
  have := optimal _ _ hP hM
  omega

end URTM.Opt4_79
