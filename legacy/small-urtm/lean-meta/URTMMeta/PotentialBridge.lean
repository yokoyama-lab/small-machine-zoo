import URTMMeta.Lower42
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.GCongr

/-!
G_pot の独立作業ファイル。
既存ファイルを変更せず QConf の不変量と停止上界を示す。
全 (4,2) 非存在も数え上げの形式証明も主張しない。
-/
namespace URTM.Potential
open URTM URTM.TwoState URTM.Meta URTM.Spec

def HasPotential (tbl : List Quint) (φ : ℕ → ℤ) : Prop :=
  ∀ r ∈ tbl, shift r.d = φ r.q - φ r.p

theorem move_eq_add_shift (d : Dir) (p : ℤ) :
    move d p = p + shift d := by
  cases d <;> simp [move, shift] <;> omega

def sites (φ : ℕ → ℤ) (Qs : Finset ℕ) (c : QConf) : Finset ℤ :=
  Qs.image fun q => c.pos + φ q - φ c.st

theorem run_potential {tbl : List Quint} {c : QConf} {T : ℕ}
    (hR : QHaltRun tbl c T) {φ : ℕ → ℤ} (hφ : HasPotential tbl φ) :
    ∀ t, t ≤ T →
      (qtr tbl c t).pos = c.pos + φ (qtr tbl c t).st - φ c.st := by
  intro t
  induction t with
  | zero =>
      intro _
      change c.pos = c.pos + φ c.st - φ c.st
      omega
  | succ t ih =>
      intro ht
      obtain ⟨r, hr, hp, _, _, _, he⟩ := Pav73.rstep hR t (by omega)
      have hi := ih (show t ≤ T by omega)
      rw [he]
      change move r.d (QP tbl c t) = c.pos + φ r.q - φ c.st
      rw [move_eq_add_shift, hφ r hr, hp]
      change (qtr tbl c t).pos + (φ r.q - φ (qtr tbl c t).st) =
        c.pos + φ r.q - φ c.st
      omega

theorem run_pos_mem {tbl : List Quint} {c : QConf} {T : ℕ}
    (hR : QHaltRun tbl c T) {φ : ℕ → ℤ} (hφ : HasPotential tbl φ)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    (t : ℕ) (ht : t ≤ T) :
    (qtr tbl c t).pos ∈ sites φ Qs c := by
  apply Finset.mem_image.mpr
  exact ⟨(qtr tbl c t).st, Pav73.run_st_mem hR h0 hQ t ht,
    (run_potential hR hφ t ht).symm⟩

theorem run_outside {tbl : List Quint} {c : QConf} {T : ℕ}
    (hR : QHaltRun tbl c T) {φ : ℕ → ℤ} (hφ : HasPotential tbl φ)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs) :
    ∀ t, t ≤ T → ∀ x, x ∉ sites φ Qs c →
      (qtr tbl c t).tape x = c.tape x := by
  intro t
  induction t with
  | zero => intro _ x _; rfl
  | succ t ih =>
      intro ht x hx
      obtain ⟨r, _, _, _, _, _, he⟩ := Pav73.rstep hR t (by omega)
      have hm := run_pos_mem hR hφ h0 hQ t (show t ≤ T by omega)
      have hne : x ≠ (qtr tbl c t).pos := by
        intro heq
        exact hx (heq ▸ hm)
      rw [he]
      change write (qtr tbl c t).tape (QP tbl c t) r.t x = c.tape x
      simp only [write]
      split
      · next heq =>
          exact False.elim (hne heq)
      · exact ih (by omega) x hx

theorem haltRun_bound {tbl : List Quint} {c : QConf} {T : ℕ}
    (hR : QHaltRun tbl c T) {φ : ℕ → ℤ} (hφ : HasPotential tbl φ)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    {K : ℕ} (hK : ∀ r ∈ tbl, r.t < K) (hK0 : ∀ x, c.tape x < K) :
    T + 1 ≤ Qs.card * K ^ Qs.card := by
  classical
  let Q := {q : ℕ // q ∈ Qs}
  let F := Q × (Q → Fin K)
  have hst := Pav73.run_st_mem hR h0 hQ
  have htp := Pav73.run_tape_lt hR hK hK0
  let enc : Fin (T + 1) → F := fun i =>
    (⟨(qtr tbl c i.val).st, hst i.val (by omega)⟩,
      fun q => ⟨(qtr tbl c i.val).tape (c.pos + φ q.val - φ c.st),
        htp i.val (by omega) _⟩)
  have hinj : Function.Injective enc := by
    intro i j he
    have hs : (qtr tbl c i.val).st = (qtr tbl c j.val).st :=
      congrArg (fun b : F => b.1.val) he
    have hpi := run_potential hR hφ i.val (show i.val ≤ T by omega)
    have hpj := run_potential hR hφ j.val (show j.val ≤ T by omega)
    have hp : (qtr tbl c i.val).pos = (qtr tbl c j.val).pos := by
      rw [hpi, hpj, hs]
    have ht : ∀ x, (qtr tbl c i.val).tape x = (qtr tbl c j.val).tape x := by
      intro x
      by_cases hx : x ∈ sites φ Qs c
      · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hx
        have het := congrArg (fun b : F => (b.2 ⟨q, hq⟩).val) he
        change (qtr tbl c i.val).tape (c.pos + φ q - φ c.st) =
          (qtr tbl c j.val).tape (c.pos + φ q - φ c.st) at het
        rw [heq] at het
        exact het
      · rw [run_outside hR hφ h0 hQ i.val (by omega) x hx,
          run_outside hR hφ h0 hQ j.val (by omega) x hx]
    have hc := Pav73.qconf_ext hs hp ht
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hR.no_repeat i.val j.val hlt (by omega) hc
    · exact hR.no_repeat j.val i.val hgt (by omega) hc.symm
  have hcard := Fintype.card_le_of_injective enc hinj
  simpa [F, Q, Fintype.card_prod, Fintype.card_fun] using hcard

#print axioms run_potential
#print axioms run_outside
#print axioms haltRun_bound

theorem haltRun_bound_le {tbl : List Quint} {c : QConf} {T : ℕ}
    (hR : QHaltRun tbl c T) {φ : ℕ → ℤ} (hφ : HasPotential tbl φ)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    {S K : ℕ} (hS : Qs.card ≤ S)
    (hK : ∀ r ∈ tbl, r.t < K) (hK0 : ∀ x, c.tape x < K) :
    T + 1 ≤ S * K ^ S := by
  have hKpos : 1 ≤ K := by have := hK0 c.pos; omega
  calc
    T + 1 ≤ Qs.card * K ^ Qs.card := haltRun_bound hR hφ h0 hQ hK hK0
    _ ≤ S * K ^ S := by gcongr

/-- 二記号かつ四状態以下なら none の検出は 64 呼出しで足りる。 -/
theorem qhalts_iff_64 {tbl : List Quint} {c : QConf}
    {φ : ℕ → ℤ} (hφ : HasPotential tbl φ)
    {Qs : Finset ℕ} (h0 : c.st ∈ Qs) (hQ : ∀ r ∈ tbl, r.q ∈ Qs)
    (hS : Qs.card ≤ 4)
    (hK : ∀ r ∈ tbl, r.t < 2) (hK0 : ∀ x, c.tape x < 2) :
    QHalts tbl c ↔ qrun tbl 64 c = none := by
  constructor
  · intro hH
    obtain ⟨T, hR⟩ := qhalts_haltRun hH
    have hb := haltRun_bound_le hR hφ h0 hQ hS hK hK0
    exact qrun_none_mono tbl c (T + 1) 64 hR.dead (by simpa using hb)
  · intro h; exact ⟨64, h⟩

def potBound (tbl : List Quint) (z : ZID) : ℕ :=
  (tbl.length + 1) * nsymOf tbl z ^ (tbl.length + 1)

def potDecide (tbl : List Quint) (z : ZID) : Bool :=
  (zrun tbl (potBound tbl z) z).isNone

theorem zhalts_iff_potBound {tbl : List Quint}
    {φ : ℕ → ℤ} (hφ : HasPotential tbl φ) (z : ZID) :
    ZHalts tbl z ↔ zrun tbl (potBound tbl z) z = none := by
  obtain ⟨st, L, R⟩ := z
  constructor
  · intro h
    rw [ZHalts_iff] at h
    obtain ⟨T, hR⟩ := qhalts_haltRun h
    have hL := lmax_append_left L R
    have hRm := lmax_append_right L R
    have hT := haltRun_bound_le hR hφ
      (Qs := insert st (tbl.map Quint.q).toFinset)
      (Finset.mem_insert_self _ _)
      (fun r hr => Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)))
      (S := tbl.length + 1) (K := nsymOf tbl (st, L, R))
      (by
        calc
          (insert st (tbl.map Quint.q).toFinset).card
              ≤ (tbl.map Quint.q).toFinset.card + 1 := Finset.card_insert_le _ _
          _ ≤ (tbl.map Quint.q).length + 1 :=
            Nat.add_le_add_right (List.toFinset_card_le _) 1
          _ = tbl.length + 1 := by rw [List.length_map])
      (fun r hr => by have := t_le_tmax hr; unfold nsymOf; omega)
      (fun x => by
        show tapeOf 0 L R x < max (tmax tbl + 1) (lmax (L ++ R) + 1)
        unfold tapeOf
        split
        · have := getD_le_lmax R (x - 0).toNat; omega
        · have := getD_le_lmax L (0 - 1 - x).toNat; omega)
    rw [← qrun_realize tbl _ 0]
    exact qrun_none_mono tbl _ (T + 1) _ hR.dead hT
  · intro h; exact ⟨_, h⟩

theorem potBound_primrec (tbl : List Quint) : Primrec (potBound tbl) := by
  have hK : Primrec (nsymOf tbl) :=
    nsymOf_primrec₂.comp (Primrec.const tbl) Primrec.id
  exact (Primrec.nat_mul.comp (Primrec.const (tbl.length + 1))
    (pow_primrec.comp hK (Primrec.const (tbl.length + 1)))).of_eq fun _ => rfl

theorem potDecide_primrec (tbl : List Quint) : Primrec (potDecide tbl) := by
  have hr : Primrec fun z : ZID => zrun tbl (potBound tbl z) z :=
    zrun_primrec_uniform.comp (Primrec.pair (Primrec.const tbl)
      (Primrec.pair (potBound_primrec tbl) Primrec.id))
  exact (Primrec.not.comp (Primrec.option_isSome.comp hr)).of_eq fun z => by
    unfold potDecide
    cases zrun tbl (potBound tbl z) z <;> rfl

theorem zhalts_computable_potential {tbl : List Quint}
    {φ : ℕ → ℤ} (hφ : HasPotential tbl φ) :
    ComputablePred (ZHalts tbl) := by
  refine ComputablePred.computable_iff.mpr
    ⟨potDecide tbl, (potDecide_primrec tbl).to_comp, ?_⟩
  funext z
  apply propext
  rw [zhalts_iff_potBound hφ z]
  unfold potDecide
  cases zrun tbl (potBound tbl z) z <;> simp

end URTM.Potential

namespace URTM.Spec
open URTM URTM.Meta URTM.Potential

theorem step_potential {tbl : List Quint} {φ : ℕ → ℤ}
    (hφ : HasPotential tbl φ) {c c' : ID} (hs : Step tbl c c') :
    c'.pos - φ c'.st = c.pos - φ c.st := by
  obtain ⟨r, hr, ha, rfl⟩ := hs
  change c.pos + shift r.d - φ r.q = c.pos - φ c.st
  rw [hφ r hr, ha.1]
  omega

theorem reaches_potential {tbl : List Quint} {φ : ℕ → ℤ}
    (hφ : HasPotential tbl φ) {c c' : ID}
    (hr : Relation.ReflTransGen (Step tbl) c c') :
    c'.pos - φ c'.st = c.pos - φ c.st := by
  induction hr with
  | refl => rfl
  | tail _ hs ih => exact (step_potential hφ hs).trans ih

theorem halting_decidable_potential {tbl : List Quint}
    (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (hφ : HasPotential tbl φ) :
    ComputablePred fun x : ℤ × Code => Halts tbl (toID x.1 x.2) :=
  Pav73.dec_of_zhalts hdet (zhalts_computable_potential hφ)

theorem no_UTM_potential {tbl : List Quint}
    (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (hφ : HasPotential tbl φ) : ¬ IsUTM tbl :=
  not_isUTM_of_halting_decidable (halting_decidable_potential hdet hφ)

theorem no_UTMStrict_potential {tbl : List Quint}
    (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (hφ : HasPotential tbl φ) : ¬ IsUTMStrict tbl :=
  fun h => no_UTM_potential hdet hφ h.isUTM

theorem no_UTM_staySrc_potential {tbl : List Quint}
    (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (hφ : HasPotential (staySrc tbl) φ) : ¬ IsUTM tbl :=
  not_isUTM_of_halting_decidable (halting_decidable_of_staySrc hdet
    (halting_decidable_potential (staySrc_det hdet) hφ))

theorem no_UTMStrict_staySrc_potential {tbl : List Quint}
    (hdet : Deterministic tbl) {φ : ℕ → ℤ}
    (hφ : HasPotential (staySrc tbl) φ) : ¬ IsUTMStrict tbl :=
  fun h => no_UTM_staySrc_potential hdet hφ h.isUTM

#print axioms step_potential
#print axioms reaches_potential
#print axioms halting_decidable_potential
#print axioms no_UTMStrict_staySrc_potential
#print axioms URTM.Potential.qhalts_iff_64
#print axioms URTM.Potential.potDecide_primrec
end URTM.Spec

