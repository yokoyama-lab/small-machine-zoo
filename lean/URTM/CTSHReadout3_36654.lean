/-
  読み戻し（Q06）: URTM(3,36654)（Lemma 5.10 ∘ Lemma 5.9 ∘ (32,3)）。

  停止配置 `fin3 n0 C vf mf rm N` は U32_3' のステップ数 N に依り、テープの詰め方（組の始まり −N）が
  N ごとにずれる。読み戻し `readOut3` は N も C も rm も受け取らず、**テープからずれを見つける**:
    * テープのうち、ヘッドの組を表す記号 [p, s, t]（`.hp p s t`。Lemma 5.10 の符号化で [·, i↑] に
      包まれていてもよい）はちょうど 1 マスにあり、p は停止規則を適用するはずだった U32_3 の状態
      （begin → null、case_y_2 → halt）。これを古典論理で選ぶ。
    * そのマスを U32_3 のヘッドの位置 0 とみなし、組を 2 マスずつ展開したテープ（`rel3`、`get3` を使う）を
      (32,3) と同じ約束で読む（null なら λ、halt なら 2 つ右から消去済みの列を読み飛ばし、印 b の右を Y v と読む）。
  正しさには、停止配置のヘッドの組・詰め方の窓・窓の外の空白という不変量が要る。これは主定理の
  停止配置の形だけからは出ないので、U32_3' の実行（`Conv59.run_sim` の不変量 `Inv` と最後の 1 ステップ）から示す。

  生成モジュールに依存するので `URTM.lean` 経由でビルドされる。
  mathlib 非依存。未証明の穴・新規公理・native_decide を使わない。
-/
import URTM.CTSHReadoutMain
import URTM.CTSH3_36654Thm

set_option maxRecDepth 100000

namespace URTM.CTSH.Readout

open URTM URTM.KState URTM.CTSH URTM.SimLemmas URTM.Gen.K32_3 URTM.CTSH.U3_36654
open URTM.Conv55 (FSym upd_eq upd_ne)
open URTM.Conv59 (WSt WSym pack mix)
open URTM.Conv510 (TSt)
open URTM.CTSH.U32_3 (encC32 finCfg32 nm32 finList RA lo)

/-! ## 1. 読み戻しの定義 -/

/-- ヘッドの組の記号 [p, s, t] なら p（Lemma 5.10 の [·, i↑] に包まれていてもよい）。 -/
def hpOf : FSym (WSym St Sy) → Option St
  | .pl (.hp p _ _) => some p
  | .up (.hp p _ _) _ => some p
  | _ => none

/-- 停止規則を適用するはずだった U32_3 の状態から疑似状態（begin → null、case_y_2 → halt）。 -/
def psOf32 : St → Option Ps
  | .q0 => some .h0
  | .q2 => some .h1
  | _ => none

/-- セル i をヘッドの組とみなして、U32_3 のテープを（ヘッドの位置を 0 として）展開したもの。 -/
def rel3 (tape : Int → FSym (WSym St Sy)) (i : Int) (j : Int) : Sy := get3 tape (-2 * (i - 1)) j

noncomputable def core3 (p : St) (t : Int → Sy) : Option (List Ch) :=
  match psOf32 p with
  | some h => readCore nm32.null nm32.halt dec32 h 0 t
  | none => none

/-- (3,36654) の読み戻し: ヘッドの組のマスをテープから選び、そこを原点に (32,3) の約束で読む。 -/
noncomputable def readOut3 (e : Cfg TSt Ps (FSym (WSym St Sy))) : Option (List Ch) := by
  classical
  exact if h : ∃ ip : Int × St, hpOf (e.tape ip.1) = some ip.2 then
    core3 h.choose.2 (rel3 e.tape h.choose.1) else none

theorem readOut3_of {e : Cfg TSt Ps (FSym (WSym St Sy))} {i : Int} {p : St}
    (hi : hpOf (e.tape i) = some p) (hu : ∀ i' p', hpOf (e.tape i') = some p' → i' = i) :
    readOut3 e = core3 p (rel3 e.tape i) := by
  unfold readOut3
  rw [dif_pos ⟨(i, p), hi⟩]
  have hs := Exists.choose_spec (⟨(i, p), hi⟩ : ∃ ip : Int × St, hpOf (e.tape ip.1) = some ip.2)
  have h1 := hu _ _ hs
  have h2 : (Exists.choose (⟨(i, p), hi⟩ : ∃ ip : Int × St, hpOf (e.tape ip.1) = some ip.2)).2 = p := by
    rw [h1, hi] at hs; exact (Option.some.inj hs).symm
  rw [h1, h2]

theorem get3_congr (t : Int → FSym (WSym St Sy)) {a a' j j' : Int} (h : j - a = j' - a') :
    get3 t a j = get3 t a' j' := by
  unfold get3; rw [h]

/-! ## 2. ヘッドの組はちょうど 1 マス -/

/-- `haltW` を Lemma 5.10 で符号化したテープ（N ≥ 1 の停止配置）。 -/
theorem hp_halt {a : Int} {n : Nat} {q : St} {x : Int} {g : Int → Sy} {k : Nat}
    (hev : (x - a) % 2 = 0) (hlo : a ≤ x) (hhi : x < a + 2 * n) :
    let tape : Int → FSym (WSym St Sy) :=
      upd (fun i => .pl (pack a n q x g i)) ((n : Int) + 1) (.up (pack a n q x g ((n : Int) + 1)) k)
    hpOf (tape ((x - a) / 2 + 1)) = some q ∧ ∀ i p', hpOf (tape i) = some p' → i = (x - a) / 2 + 1 := by
  intro tape
  refine ⟨?_, fun i p' hi => ?_⟩
  · simp only [tape]
    rw [upd_ne _ _ (by omega)]
    simp only [pack]
    rw [if_pos (by omega), if_pos (by omega)]
    rfl
  · simp only [tape] at hi
    by_cases hin : i = (n : Int) + 1
    · subst hin
      rw [upd_eq] at hi
      simp only [pack] at hi
      rw [if_neg (by omega)] at hi
      cases hi
    · rw [upd_ne _ _ hin] at hi
      simp only [pack] at hi
      split at hi
      · split at hi
        · omega
        · cases hi
      · cases hi

/-- `immW` を Lemma 5.10 で符号化したテープ（N = 0 の停止配置）。 -/
theorem hp_imm {a : Int} {n : Nat} {q : St} {x : Int} {g : Int → Sy} {k : Nat}
    (hev : (x - a) % 2 = 0) (hlo : a ≤ x) (hhi : x < a + 2 * n) :
    let cut := (x - a) / 2 + 1
    let tape : Int → FSym (WSym St Sy) :=
      upd (fun i => .pl (mix cut (pack (a - 1) n q x g) (pack a n q x g) i)) cut
        (.up (mix cut (pack (a - 1) n q x g) (pack a n q x g) cut) k)
    hpOf (tape cut) = some q ∧ ∀ i p', hpOf (tape i) = some p' → i = cut := by
  intro cut tape
  refine ⟨?_, fun i p' hi => ?_⟩
  · simp only [tape, upd_eq, mix, cut]
    rw [if_neg (by omega)]
    simp only [pack]
    rw [if_pos (by omega), if_pos (by omega)]
    rfl
  · simp only [tape] at hi
    by_cases hin : i = cut
    · exact hin
    · rw [upd_ne _ _ hin] at hi
      simp only [mix, cut] at hi
      split at hi
      · simp only [pack] at hi
        split at hi
        · split at hi
          · omega
          · cases hi
        · cases hi
      · simp only [pack] at hi
        split at hi
        · split at hi
          · omega
          · cases hi
        · cases hi

/-! ## 3. 停止配置の不変量（U32_3' の実行から） -/

/-- N + 1 ステップで止まった U32_3' の配置: ヘッドは組の始まり −(N+1) から偶数だけ右、
    組の数 n0 + N の窓の中にあり、窓より右は空白。 -/
theorem inv_end (C : CTSH) (w : List Ch) (n0 : Nat)
    (hn0 : (URTM.CTSH.U32_3.RA nm32 C 0).length + 6 ≤ 2 * n0 ∧
      (URTM.CTSH.U32_3.tapeList nm32 C 0 [] w).length + 1 ≤ 2 * n0)
    {N : Nat} {e : Cfg St Ps Sy} (h : HaltsIn T32' (N + 1) (encC32 C w) e) :
    (e.pos - -((N + 1 : Nat) : Int)) % 2 = 0 ∧ -((N + 1 : Nat) : Int) ≤ e.pos ∧
    e.pos < -((N + 1 : Nat) : Int) + 2 * ((n0 + N : Nat) : Int) ∧
    ∀ j, -((N + 1 : Nat) : Int) + 2 * ((n0 + N : Nat) : Int) ≤ j → e.tape j = .s0 := by
  obtain ⟨c₁, h₁, r, hr, hst, hrs, rfl⟩ := StepN.last h.1
  obtain ⟨⟨p₁, hp₁, hI⟩, -⟩ :=
    Conv59.run_sim hyp59 (c0 := encC32 C w) (p0 := .q0) rfl (inv0 C w n0 hn0) N h₁
  have hd := (hyp59.hG r hr).2
  have hm : mv r.d = 1 ∨ mv r.d = -1 := by
    cases hdr : r.d with
    | L => right; rfl
    | R => left; rfl
    | Z => exact absurd hdr hd
  have hev := hI.even; have hlo := hI.lo; have hhi := hI.hi
  simp only [fire]
  refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
  · push_cast at *; omega
  · push_cast at *; omega
  · push_cast at *; omega
  · rw [upd_ne _ _ (by push_cast at *; omega)]
    by_cases hj' : j = 0 - (N : Int) + 2 * ((n0 + N : Nat) : Int) - 1
    · rw [hj']; exact hI.last
    · exact hI.out j (.inr (by push_cast at *; omega))

/-! ## 4. 読み戻しの正しさ -/

/-- halt の場合の読み取り（(32,3) のテープで）: ヘッドの 2 つ右から先が `finList` どおりなら Y v。 -/
theorem readHalt32 (C : CTSH) (v rm : List Ch) (t : Int → Sy)
    (ht : ∀ k : Nat, t (0 + 2 + k) =
      URTM.CTSH.Sim.tp nm32.b (finList nm32 C (.Y :: v) 0 rm) ((RA nm32 C 0).length + 2 + k)) :
    readHalt dec32 t 0 = some (.Y :: v) := by
  rw [readHalt_shift ht]
  exact readHalt_of_list (bk := nm32.b) (f := lo nm32) (fun _ => rfl) (by intro c; cases c <;> rfl) rfl
    (nm32.b :: RA nm32 C 0 ++ [nm32.b]) rm nm32.b rfl v (by simp [finList]) (by simp; omega)

theorem readOut3_fin3 (C : CTSH) (w : List Ch) (n0 : Nat)
    (hn0 : (URTM.CTSH.U32_3.RA nm32 C 0).length + 6 ≤ 2 * n0 ∧
      (URTM.CTSH.U32_3.tapeList nm32 C 0 [] w).length + 1 ≤ 2 * n0)
    {vf : List Ch} {mf : Nat} {rm : List Ch} {N : Nat} (hc : Halting C (vf, mf))
    (hN : HaltsIn T32' N (encC32 C w) (unhalt f32 (finCfg32 C vf mf rm))) :
    readOut3 (fin3 n0 C vf mf rm N) = some vf := by
  cases N with
  | zero =>
    have hv := N_zero hN
    subst hv
    have he := stepN_zero_eq hN.1
    have hI := inv0 C w n0 hn0
    rw [he] at hI
    have hev := hI.even; have hlo := hI.lo; have hhi := hI.hi
    simp only [unhalt, finCfg32, URTM.CTSH.U32_3.finCfg] at hev hlo hhi
    obtain ⟨h1, hu⟩ := hp_imm (a := 0) (n := n0) (q := .q0) (k := idx3 (.q (URTM.CTSH.Sim.tp .s0
      (finList nm32 C [] mf rm) ((RA nm32 C mf).length + 2 + rm.length - 1))))
      (g := URTM.CTSH.Sim.tp .s0 (finList nm32 C [] mf rm)) hev hlo (by omega)
    rw [readOut3_of h1 hu]
    rfl
  | succ N =>
    have hI := inv_end C w n0 hn0 hN
    obtain ⟨-, ⟨v, rfl, rfl⟩ | rfl⟩ := hc
    · obtain ⟨hev, hlo, hhi, hbl⟩ := hI
      simp only [unhalt, finCfg32, URTM.CTSH.U32_3.finCfg] at hev hlo hhi hbl
      obtain ⟨h1, hu⟩ := hp_halt (q := .q2) (k := idx3 (.h .s0))
        (g := URTM.CTSH.Sim.tp .s0 (finList nm32 C (.Y :: v) 0 rm)) hev hlo hhi
      rw [readOut3_of h1 hu]
      show readCore nm32.null nm32.halt dec32 nm32.halt 0 _ = _
      rw [readCore_halt (by decide)]
      refine readHalt32 C v rm _ (fun k => ?_)
      have hT : (fin3 n0 C (.Y :: v) 0 rm (N + 1)).tape =
          upd (fun i => FSym.pl (pack (-((N + 1 : Nat) : Int)) (n0 + N) .q2 ((RA nm32 C 0).length : Int)
              (URTM.CTSH.Sim.tp .s0 (finList nm32 C (.Y :: v) 0 rm)) i))
            (((n0 + N : Nat) : Int) + 1)
            (.up (pack (-((N + 1 : Nat) : Int)) (n0 + N) .q2 ((RA nm32 C 0).length : Int)
              (URTM.CTSH.Sim.tp .s0 (finList nm32 C (.Y :: v) 0 rm)) (((n0 + N : Nat) : Int) + 1))
              (idx3 (.h .s0))) := rfl
      show get3 _ _ _ = _
      rw [get3_congr _ (a' := -((N + 1 : Nat) : Int)) (j' := ((RA nm32 C 0).length : Int) + 2 + k)
        (by omega)]
      by_cases hw : ((RA nm32 C 0).length : Int) + 2 + k <
          -((N + 1 : Nat) : Int) + 2 * ((n0 + N : Nat) : Int)
      · exact get3_fin3 n0 C (.Y :: v) 0 rm (N := N + 1) (by omega) _ ⟨by omega, by omega⟩
      · rw [hbl _ (by omega), hT]
        unfold get3
        by_cases hc : 1 + (((RA nm32 C 0).length : Int) + 2 + k - -((N + 1 : Nat) : Int)) / 2 =
            ((n0 + N : Nat) : Int) + 1
        · rw [hc, upd_eq]
        · rw [upd_ne _ _ hc]
          simp only [pack]
          rw [if_neg (by omega)]
    · obtain ⟨hev, hlo, hhi, -⟩ := hI
      simp only [unhalt, finCfg32, URTM.CTSH.U32_3.finCfg] at hev hlo hhi
      obtain ⟨h1, hu⟩ := hp_halt (q := .q0) (k := idx3 (.h .s0))
        (g := URTM.CTSH.Sim.tp .s0 (finList nm32 C [] mf rm)) hev hlo hhi
      rw [readOut3_of h1 hu]
      rfl

/-- **読み戻し（URTM(3,36654)）**。任意の CTSH C・初期語 w・十分大きい n0 について、
    C が vf で停止すれば U3_36654 はある配置 e で停止して `readOut3 e = some vf`、
    逆に U3_36654 が e で停止すれば C は `readOut3 e` の文字列で停止する。`readOut3` は N・n0・C・rm を受け取らない。 -/
theorem urtm3_36654_readout (C : CTSH) (w : List Ch) (n0 : Nat)
    (hn0 : (URTM.CTSH.U32_3.RA nm32 C 0).length + 6 ≤ 2 * n0 ∧
      (URTM.CTSH.U32_3.tapeList nm32 C 0 [] w).length + 1 ≤ 2 * n0) :
    (∀ n vf mf, CHaltsIn C n (w, 0) (vf, mf) →
      ∃ M e, HaltsIn URTM.Gen.F3_36654.T3 M (E3 C w n0) e ∧ readOut3 e = some vf) ∧
    (∀ M e, HaltsIn URTM.Gen.F3_36654.T3 M (E3 C w n0) e →
      ∃ n vf mf, CHaltsIn C n (w, 0) (vf, mf) ∧ readOut3 e = some vf) := by
  have h := urtm3_36654_simulates_ctsh C w n0 hn0
  refine ⟨fun n vf mf hc => ?_, fun M e he => ?_⟩
  · obtain ⟨N, M, rm, -, hN, hM⟩ := h.2.1 n vf mf hc
    exact ⟨M, _, hM, readOut3_fin3 C w n0 hn0 hc.2 hN⟩
  · obtain ⟨n, vf, mf, rm, N, hc, rfl⟩ := h.2.2.1 M e he
    obtain ⟨N', M', rm', -, hN', hM'⟩ := h.2.1 n vf mf hc
    refine ⟨n, vf, mf, hc, ?_⟩
    rw [URTM.CTSH.Sim.halts_unique h.1 he hM']
    exact readOut3_fin3 C w n0 hn0 hc.2 hN'

end URTM.CTSH.Readout
