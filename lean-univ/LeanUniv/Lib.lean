/-
  **小型 URTM のための再利用できるライブラリ**（`docs/LIBRARY_ROADMAP.md`）の集約。

  Spec・Strict と Mathlib の計算可能性の部分だけに依存する軽い層で、記録点の重い証明には依存しない。
  CI の `lean-lib` ジョブ（`.github/workflows/lean-lib.yml`）がこのモジュールを Mathlib のキャッシュから建てる。
-/
import LeanUniv.Lib.Semantics
import LeanUniv.Lib.Simulation
import LeanUniv.Lib.Extension
import LeanUniv.Lib.Size
import LeanUniv.Lib.MathlibTape
