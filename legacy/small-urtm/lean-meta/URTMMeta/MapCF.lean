/-
  4 状態 2 記号の地図の C と F を、**類ごとの照合なしに**閉じる一般定理。**手書き**。

  これまでは、C の各類で閉じた塊 Q が取れること、F の各類でポテンシャル φ が取れることを
  `tools/lb42/check_cf.py` が全件で確かめていた（計算）。ここでは地図の分類の定義そのものを仮定にする。

  * C: 状態の図が強連結でない（ある出発状態 a から出発状態 b へ行けない）。出発状態は 4 つ以下、記号は 2 つ。
    a から行ける状態の集合を Q に取れば `no_URTMStrict_staySrc_twoBlock` の仮定がそろう。
  * F: 状態の図が強連結で、単純な閉路（出発状態が重ならない閉じた歩道）の変位がすべて 0。
    閉じた歩道は単純な閉路に分けられるので、閉じた歩道の変位もすべて 0 になり、
    根からの歩道の変位でポテンシャル φ が定まる。状態数と記号数の制限は要らない。
-/
import URTMMeta.FourCStrict
import URTMMeta.PotentialBridge

namespace URTM.Meta.MapCF
open URTM URTM.TwoState URTM.Three URTM.Meta URTM.Potential

/-- 規則 r が状態 a から状態 b への辺を与える。 -/
def Edge (T : List Quint) (a b : ℕ) : Prop := ∃ r ∈ T, r.p = a ∧ r.q = b

/-- 規則の列 w が状態 a から状態 b への歩道である。 -/
inductive Chain (T : List Quint) : ℕ → List Quint → ℕ → Prop
  | nil (a : ℕ) : Chain T a [] a
  | cons {r : Quint} {w : List Quint} {b : ℕ} : r ∈ T → Chain T r.q w b → Chain T r.p (r :: w) b

/-- 歩道の変位（ヘッドの移動量の和）。 -/
def disp (w : List Quint) : ℤ := (w.map fun r => Spec.shift r.d).sum

@[simp] theorem disp_nil : disp [] = 0 := rfl

@[simp] theorem disp_cons (r : Quint) (w : List Quint) : disp (r :: w) = Spec.shift r.d + disp w := by
  simp [disp]

@[simp] theorem disp_append (u v : List Quint) : disp (u ++ v) = disp u + disp v := by
  simp [disp]

theorem chain_append {T : List Quint} {a m b : ℕ} {u v : List Quint}
    (hu : Chain T a u m) (hv : Chain T m v b) : Chain T a (u ++ v) b := by
  induction hu with
  | nil => simpa using hv
  | cons hr _ ih => exact Chain.cons hr (ih hv)

theorem chain_split {T : List Quint} : ∀ {u v : List Quint} {a b : ℕ},
    Chain T a (u ++ v) b → ∃ m, Chain T a u m ∧ Chain T m v b
  | [], _, a, _, h => ⟨a, .nil a, h⟩
  | _ :: _, _, _, _, h => by
    simp only [List.cons_append] at h
    cases h with
    | cons hr h' =>
      obtain ⟨m, h1, h2⟩ := chain_split h'
      exact ⟨m, .cons hr h1, h2⟩

theorem chain_head {T : List Quint} {a b : ℕ} {r : Quint} {w : List Quint}
    (h : Chain T a (r :: w) b) : r.p = a := by
  cases h
  rfl

theorem chain_of_reach {T : List Quint} {a b : ℕ}
    (h : Relation.ReflTransGen (Edge T) a b) : ∃ w, Chain T a w b := by
  induction h with
  | refl => exact ⟨[], .nil a⟩
  | tail _ he ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨r, hr, rfl, rfl⟩ := he
    exact ⟨w ++ [r], chain_append hw (.cons hr (.nil _))⟩

theorem not_reach_of_closed {T : List Quint} {Q : List ℕ} {a b : ℕ}
    (hQ : ∀ r ∈ T, r.p ∈ Q → r.q ∈ Q) (ha : a ∈ Q) (hb : b ∉ Q) :
    ¬ Relation.ReflTransGen (Edge T) a b := by
  have key : ∀ c, Relation.ReflTransGen (Edge T) a c → c ∈ Q := fun c h => by
    induction h with
    | refl => exact ha
    | tail _ he ih =>
      obtain ⟨r, hr, rfl, rfl⟩ := he
      exact hQ r hr ih
  exact fun h => hb (key b h)

/-! ### C: 強連結でない表 -/

theorem cover3_aux : ∀ M : List ℕ, M.length ≤ 3 → M.Nodup →
    ∃ p₀ p₁ p₂ : ℕ, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ ∀ y ∈ M, y = p₀ ∨ y = p₁ ∨ y = p₂
  | [], _, _ => ⟨0, 1, 2, by decide, by decide, by decide, by simp⟩
  | [m₀], _, _ => ⟨m₀, m₀ + 1, m₀ + 2, by omega, by omega, by omega, by simp⟩
  | [m₀, m₁], _, hn => by
    simp at hn
    exact ⟨m₀, m₁, m₀ + m₁ + 1, hn, by omega, by omega, by simp⟩
  | [m₀, m₁, m₂], _, hn => by
    simp at hn
    exact ⟨m₀, m₁, m₂, by omega, by omega, by omega, by simp⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp at h

/-- 異なる値が 4 つ以下の列から x を除いた値は、互いに異なる 3 つの数で覆える（足りない分は使われない数で埋める）。 -/
theorem cover3 {L : List ℕ} {x : ℕ} (h4 : L.dedup.length ≤ 4) (hx : x ∈ L) :
    ∃ p₀ p₁ p₂ : ℕ, p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧ ∀ y ∈ L, y ≠ x → y = p₀ ∨ y = p₁ ∨ y = p₂ := by
  have hlen : (L.dedup.erase x).length ≤ 3 := by
    rw [List.length_erase_of_mem (List.mem_dedup.mpr hx)]
    omega
  obtain ⟨p₀, p₁, p₂, h01, h02, h12, hc⟩ :=
    cover3_aux _ hlen ((List.nodup_dedup L).erase x)
  exact ⟨p₀, p₁, p₂, h01, h02, h12, fun y hy hne =>
    hc y ((List.mem_erase_of_ne hne).mpr (List.mem_dedup.mpr hy))⟩

/-- **地図の C**: 仕様の意味で決定的かつ可逆で、`0` と `σ ≠ 0` だけを読み書きし、`staySrc U` の出発状態が 4 つ以下で、
    その状態の図が強連結でない（出発状態 a から出発状態 b へ行けない）表 U は、`IsUTMStrict` の意味で万能でない。 -/
theorem no_URTMStrict_notSC {U : List Quint} {a b σ : ℕ}
    (hdet : Spec.Deterministic U) (hrev : Spec.Reversible U)
    (h4 : Spec.NStates (Spec.staySrc U) ≤ 4)
    (ha : a ∈ (Spec.staySrc U).map Quint.p) (hb : b ∈ (Spec.staySrc U).map Quint.p)
    (hnr : ¬ Relation.ReflTransGen (Edge (Spec.staySrc U)) a b)
    (sig : σ ≠ 0) (sym : ∀ r ∈ U, (r.s = 0 ∨ r.s = σ) ∧ (r.t = 0 ∨ r.t = σ)) :
    ¬ Spec.IsUTMStrict U := by
  classical
  have srcU : ∀ x ∈ (Spec.staySrc U).map Quint.p, x ∈ U.map Quint.p := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (Spec.mem_staySrc.mp hr).1
  let Q : List ℕ :=
    (U.map Quint.p).filter fun x => decide (Relation.ReflTransGen (Edge (Spec.staySrc U)) a x)
  have memQ : ∀ x, x ∈ Q ↔
      x ∈ U.map Quint.p ∧ Relation.ReflTransGen (Edge (Spec.staySrc U)) a x := fun x => by
    simp only [Q, List.mem_filter, decide_eq_true_eq]
  have hQ : ∀ r ∈ Spec.staySrc U, r.p ∈ Q → r.q ∈ Q := fun r hr hp => by
    rw [memQ] at hp ⊢
    exact ⟨(Spec.mem_staySrc.mp hr).2, hp.2.tail ⟨r, hr, rfl, rfl⟩⟩
  obtain ⟨p₀, p₁, p₂, n01, n02, n12, hP⟩ := cover3 h4 ha
  obtain ⟨q₀, q₁, q₂, m01, m02, m12, hQc⟩ := cover3 h4 hb
  refine no_URTMStrict_staySrc_twoBlock (Q := Q) hdet hrev hQ n01 n02 n12 ?_ m01 m02 m12 ?_ sig sym
  · intro r hr hq
    refine hP r.p (List.mem_map_of_mem hr) fun he => hq (hQ r hr ((memQ _).mpr ⟨?_, ?_⟩))
    · rw [he]; exact srcU a ha
    · rw [he]
  · intro r hr hp
    exact hQc r.p (List.mem_map_of_mem hr) fun he => hnr (he ▸ ((memQ _).mp hp).2)

/-! ### F: 単純な閉路の変位がすべて 0 の表 -/

theorem exists_dup {w : List Quint} (h : ¬ (w.map Quint.p).Nodup) :
    ∃ w₁ r w₂ r' w₃, w = w₁ ++ r :: w₂ ++ r' :: w₃ ∧ r.p = r'.p := by
  induction w with
  | nil => simp at h
  | cons r t ih =>
    rw [List.map_cons, List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨r', hr', hp⟩ := List.mem_map.mp h
      obtain ⟨s, v, rfl⟩ := List.append_of_mem hr'
      exact ⟨[], r, s, r', v, by simp, hp.symm⟩
    · obtain ⟨w₁, r₁, w₂, r', w₃, rfl, hp⟩ := ih h
      exact ⟨r :: w₁, r₁, w₂, r', w₃, by simp, hp⟩

/-- 単純な閉路の変位がすべて 0 なら、どの歩道にも同じ端点・同じ変位の単純な歩道がある。 -/
theorem simple_of_chain {T : List Quint}
    (hz : ∀ a w, Chain T a w a → w ≠ [] → (w.map Quint.p).Nodup → disp w = 0) :
    ∀ n (w : List Quint) a b, w.length ≤ n → Chain T a w b →
      ∃ w', Chain T a w' b ∧ (w'.map Quint.p).Nodup ∧ disp w' = disp w := by
  intro n
  induction n with
  | zero =>
    intro w a b hl h
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    exact ⟨[], h, by simp, rfl⟩
  | succ n ih =>
    intro w a b hl h
    by_cases hnd : (w.map Quint.p).Nodup
    · exact ⟨w, h, hnd, rfl⟩
    obtain ⟨w₁, r, w₂, r', w₃, rfl, hp⟩ := exists_dup hnd
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨m, h1, h23⟩ := chain_split (by simpa only [List.append_assoc] using h)
    obtain ⟨m', h2, h3⟩ := chain_split (u := r :: w₂) (v := r' :: w₃) (by simpa using h23)
    have hm : m' = m := by rw [← chain_head h3, ← chain_head h2, hp]
    subst hm
    -- 閉じた部分 r :: w₂ の変位は 0
    have hc : disp (r :: w₂) = 0 := by
      obtain ⟨s, hs, hsn, hsd⟩ := ih (r :: w₂) m' m' (by simp; omega) h2
      rw [← hsd]
      rcases s with _ | ⟨s₀, s'⟩
      · rfl
      · exact hz m' _ hs (by simp) hsn
    obtain ⟨w', hw', hn', hd'⟩ := ih (w₁ ++ r' :: w₃) a b (by simp; omega) (chain_append h1 h3)
    refine ⟨w', hw', hn', ?_⟩
    rw [hd']
    simp only [disp_append, disp_cons] at hc ⊢
    omega

theorem disp_closed {T : List Quint}
    (hz : ∀ a w, Chain T a w a → w ≠ [] → (w.map Quint.p).Nodup → disp w = 0)
    {a : ℕ} {w : List Quint} (h : Chain T a w a) : disp w = 0 := by
  obtain ⟨w', hc, hn, hd⟩ := simple_of_chain hz _ w a a le_rfl h
  rw [← hd]
  rcases w' with _ | ⟨r, t⟩
  · rfl
  · exact hz a _ hc (by simp) hn

/-- 状態の図が強連結で、単純な閉路の変位がすべて 0 なら、ポテンシャル φ がある。 -/
theorem potential_of_zero {T : List Quint}
    (hsc : ∀ a ∈ Spec.states T, ∀ b ∈ Spec.states T, Relation.ReflTransGen (Edge T) a b)
    (hz : ∀ a w, Chain T a w a → w ≠ [] → (w.map Quint.p).Nodup → disp w = 0) :
    ∃ φ, HasPotential T φ := by
  classical
  by_cases hT : T = []
  · subst hT
    exact ⟨fun _ => 0, by simp [HasPotential]⟩
  obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil T hT
  have hst : ∀ r ∈ T, r.p ∈ Spec.states T ∧ r.q ∈ Spec.states T := fun r hr => by
    simp only [Spec.states, List.mem_flatMap]
    exact ⟨⟨r, hr, by simp⟩, ⟨r, hr, by simp⟩⟩
  let path : ℕ → List Quint := fun v => if h : ∃ w, Chain T r₀.p w v then h.choose else []
  refine ⟨fun v => disp (path v), fun r hr => ?_⟩
  have hp : ∃ w, Chain T r₀.p w r.p := chain_of_reach (hsc _ (hst r₀ hr₀).1 _ (hst r hr).1)
  have hq : ∃ w, Chain T r₀.p w r.q := chain_of_reach (hsc _ (hst r₀ hr₀).1 _ (hst r hr).2)
  obtain ⟨u, hu⟩ := chain_of_reach (hsc _ (hst r hr).2 _ (hst r₀ hr₀).1)
  have e1 := disp_closed hz (chain_append (chain_append hp.choose_spec (.cons hr (.nil _))) hu)
  have e2 := disp_closed hz (chain_append hq.choose_spec hu)
  simp only [path, dif_pos hp, dif_pos hq]
  simp only [disp_append, disp_cons, disp_nil] at e1 e2
  omega

/-- **地図の F**: 仕様の意味で決定的で、`staySrc U` の状態の図が強連結で、単純な閉路の変位がすべて 0 の表 U は、
    `IsUTMStrict` の意味で万能でない（状態数・記号数は問わない）。 -/
theorem no_URTMStrict_zeroCycles {U : List Quint} (hdet : Spec.Deterministic U)
    (hsc : ∀ a ∈ Spec.states (Spec.staySrc U), ∀ b ∈ Spec.states (Spec.staySrc U),
      Relation.ReflTransGen (Edge (Spec.staySrc U)) a b)
    (hz : ∀ a w, Chain (Spec.staySrc U) a w a → w ≠ [] → (w.map Quint.p).Nodup → disp w = 0) :
    ¬ Spec.IsUTMStrict U := by
  obtain ⟨φ, hφ⟩ := potential_of_zero hsc hz
  exact Spec.no_UTMStrict_staySrc_potential hdet hφ

/-! ### 仮定が空虚でないこと -/

/-- ポテンシャルがあれば歩道の変位は端点の差。とくに閉じた歩道の変位は 0（F の仮定 hz が満たせることの確認用）。 -/
theorem disp_chain_of_potential {T : List Quint} {φ : ℕ → ℤ} (hφ : HasPotential T φ)
    {a b : ℕ} {w : List Quint} (h : Chain T a w b) : disp w = φ b - φ a := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    rw [disp_cons, ih, hφ _ hr]
    ring

/-- C の例（`FourCStrict` の exC と同じ表）: 状態 3 から状態 0 へ行けない。 -/
private def exC : List Quint :=
  [⟨0, 0, 1, .R, 1⟩, ⟨1, 0, 1, .R, 2⟩, ⟨2, 0, 1, .R, 0⟩, ⟨0, 1, 0, .L, 3⟩, ⟨3, 0, 1, .L, 3⟩]

example : ¬ Spec.IsUTMStrict exC := by
  apply no_URTMStrict_notSC (a := 3) (b := 0) (σ := 1)
  · simp [exC, Spec.Deterministic]
  · simp [exC, Spec.Reversible]
  · decide
  · decide
  · decide
  · apply not_reach_of_closed (Q := [3]) _ (by simp) (by simp)
    decide
  · decide
  · decide

/-- F の例: 0 → 1 で右、1 → 0 で左に動く 2 状態の輪（変位 0）。 -/
private def exF : List Quint := [⟨0, 0, 1, .R, 1⟩, ⟨1, 0, 1, .L, 0⟩]

example : ¬ Spec.IsUTMStrict exF := by
  have hs : Spec.staySrc exF = exF := by decide
  have e01 : Edge exF 0 1 := ⟨⟨0, 0, 1, .R, 1⟩, by simp [exF], rfl, rfl⟩
  have e10 : Edge exF 1 0 := ⟨⟨1, 0, 1, .L, 0⟩, by simp [exF], rfl, rfl⟩
  have hφ : HasPotential exF (fun v => (v : ℤ)) := by
    simp [HasPotential, exF, Spec.shift]
  apply no_URTMStrict_zeroCycles
  · simp [exF, Spec.Deterministic]
  · rw [hs]
    intro a ha b hb
    have h2 : ∀ x ∈ Spec.states exF, x = 0 ∨ x = 1 := by simp [Spec.states, exF]
    rcases h2 a ha with rfl | rfl <;> rcases h2 b hb with rfl | rfl
    · exact .refl
    · exact .single e01
    · exact .single e10
    · exact .refl
  · rw [hs]
    intro a w h _ _
    rw [disp_chain_of_potential hφ h, sub_self]

#print axioms no_URTMStrict_notSC
#print axioms no_URTMStrict_zeroCycles

end URTM.Meta.MapCF
