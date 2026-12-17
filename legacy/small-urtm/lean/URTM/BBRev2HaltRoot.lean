import URTM.BBRev2UpperFocus
import URTM.BBRev2Orbit
import URTM.BBRev2Triangle
import URTM.BBRev2Budgets

namespace URTM.TwoState

/-- Add the exit count of an initial block and that of a suffix starting at its last clock point. -/
theorem oc_add_of_oorb {π : Rule} {q p : Dir × Nat} {k : Nat}
    (h : oorb (clk π) q k = some p) (d : Dir) :
    ∀ n, oc π q d (k + n) = oc π q d k + oc π p d n := by
  intro n
  induction n with
  | zero => simp [oc,cntB]
  | succ n ih =>
    have he := oorb_add (clk π) q k n
    rw [h] at he
    change oorb (clk π) q (k + n) = oorb (clk π) p n at he
    rw [show k + (n + 1) = (k + n) + 1 by omega,oc_succ,ih,he,oc_succ]
    omega

private theorem sumB_head_tail (f : Nat → Nat) :
    ∀ n, sumB f (n + 1) = f 0 + sumB (fun j => f (j + 1)) n := by
  intro n
  induction n with
  | zero => simp [sumB]
  | succ n ih =>
    change sumB f (n+1) + f (n+1) =
      f 0 + (sumB (fun j => f (j + 1)) n + f (n+1))
    rw [ih]
    omega

variable {π : Rule} {C : Conf2} {T : Nat}

/-- Separate the first right boundary from the sum starting at the second. -/
theorem HaltRun.outR_eq_head_tail (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hblank : ∀ x, C.tape x = 0) :
    outR π C T = Ent π C 1 T +
      sumB (fun j => Ent π C (2 + (j : Int)) T) (Ent π C 1 T) := by
  have hdepth := hR.depth_bound hZ 1 (fun x _ => hblank x) (by omega)
  have hsum := outR_eq_sum π C (Ent π C 1 T + 1) T
    (fun s hs => by have := hdepth s (by omega); omega)
  rw [hsum,sumB_head_tail]
  have he : (fun j : Nat => Ent π C (1 + ((j+1 : Nat) : Int)) T) =
      (fun j : Nat => Ent π C (2 + (j : Int)) T) := by
    funext j
    rw [show (1 : Int) + ((j+1 : Nat) : Int) = 2 + (j : Int) by omega]
  rw [he,Int.ofNat_zero,Int.add_zero]

theorem HaltRun.right_tail_step (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hblank : ∀ x, C.tape x = 0) (j : Nat) :
    Ent π C (2 + ((j+1 : Nat) : Int)) T < Ent π C (2 + (j : Int)) T ∨
      Ent π C (2 + ((j+1 : Nat) : Int)) T = 0 := by
  have h := hR.depth_step hZ (2+(j:Int)) (fun x _ => hblank x) (by omega)
  rwa [show (2 : Int) + (j : Int) + 1 = 2 + ((j+1 : Nat) : Int) by omega] at h

theorem HaltRun.outR_le_head_tri_tail (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hblank : ∀ x, C.tape x = 0) :
    outR π C T ≤ Ent π C 1 T + tri (Ent π C 2 T) := by
  rw [hR.outR_eq_head_tail hZ h0 hblank]
  have h := sumB_le_tri (fun j => Ent π C (2 + (j : Int)) T)
    (hR.right_tail_step hZ h0 hblank) (Ent π C 1 T)
  simp only [Int.ofNat_zero, Int.add_zero] at h
  omega

/-- The two root entry bounds, with the saturation statement for the right exits. -/
theorem HaltRun.root_entry_budget (hR : HaltRun π C T) (hZ : NoZ π) {m : Nat}
    (hm : 1 ≤ m) (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hhalt : P π C T = 0) :
    Ent π C 1 T + 1 ≤ m ∧ EntL π C 0 T ≤ Ent π C 1 T ∧
      (Ent π C 1 T + 1 = m → ∀ t, t < m →
        ∃ i, i ≤ Vis π C 0 T ∧ oorb (clk π) (Dir.L,0) i = some (Dir.L,t)) := by
  have hip : ip0 C 0 = (Dir.L,0) := ip0_blank_nonpos C h0 hblank (by omega)
  have hpath := hR.halt_orbit hZ hd
  rw [hhalt,hip] at hpath
  have hvalid : QValid m (flipD Dir.R,0) := by
    exact ⟨by decide, by omega⟩
  have hb := oc_initial_direction_of_path hZ hcl Dir.R hvalid hpath (Vis π C 0 T)
  simp only [flipD] at hb
  have he1 := hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)
  rw [hip,show (0 : Int) + 1 = 1 by decide] at he1
  have hleftinit : ip0 C (-1) = ip0 C (P π C T) := by
    rw [hhalt,hip,ip0_blank_nonpos C h0 hblank (by omega)]
  have hcomp := hR.oc_le_halt_cell hZ hd hleftinit Dir.R
  rw [← hR.Ent_eq_oc hZ hd (-1) T (Nat.le_refl _), hhalt,
      ← hR.Ent_eq_oc hZ hd 0 T (Nat.le_refl _)] at hcomp
  have hbal := hR.balance hZ 0 T (Nat.le_refl _)
  have hstart : P π C 0 = 0 := h0
  rw [hstart,hhalt] at hbal
  simp only [if_pos (Int.le_refl 0)] at hbal
  rw [show (-1 : Int) + 1 = 0 by decide, show (0 : Int) + 1 = 1 by decide] at hcomp
  exact ⟨by omega, by omega, fun h => hb.2 (by change oc π (Dir.L,0) Dir.R (Vis π C 0 T) + 1 = m; omega)⟩

private theorem exitB_other_false {q : Option (Dir × Nat)} {d e : Dir}
    (h : exitB π d q = true) (hne : d ≠ e) : exitB π e q = false := by
  obtain ⟨p,v,hp,hπ,_⟩ := exitB_true h
  rw [hp]
  exact exitB_ne hπ hne

/-- If the first two exits are left, a prefix ending at its second left exit
uses no right exit. -/
theorem oc_right_eq_zero_at_second_left {q : Dir × Nat} {n : Nat}
    (h0 : exitB π Dir.L (oorb (clk π) q 0) = true)
    (h1 : exitB π Dir.L (oorb (clk π) q 1) = true)
    (hn : 0 < n) (hcount : oc π q Dir.L n = 2)
    (hlast : exitB π Dir.L (oorb (clk π) q (n - 1)) = true) :
    oc π q Dir.R n = 0 := by
  have htwo : oc π q Dir.L 2 = 2 := by
    rw [show (2 : Nat) = 1 + 1 by decide,oc_succ,show (1 : Nat) = 0 + 1 by decide,oc_succ,h0,h1]
    rfl
  have hn2 : n ≤ 2 := by
    apply Classical.byContradiction
    intro h
    have hm := oc_mono π q Dir.L (show 2 ≤ n - 1 by omega)
    have hx := oc_succ π q Dir.L (n - 1)
    rw [Nat.sub_add_cancel hn,hlast,if_pos rfl,hcount] at hx
    omega
  have h0r := exitB_other_false h0 (by decide : Dir.L ≠ Dir.R)
  have h1r := exitB_other_false h1 (by decide : Dir.L ≠ Dir.R)
  have hz : oc π q Dir.R 2 = 0 := by
    rw [show (2 : Nat) = 1 + 1 by decide,oc_succ,show (1 : Nat) = 0 + 1 by decide,oc_succ,h0r,h1r]
    rfl
  have h := oc_mono π q Dir.R hn2
  omega

/-- If the right clock begins with two left exits, two entries cannot be followed
by any entry at the next deeper boundary in a root-halting run. -/
theorem HaltRun.root_right_no_two_to_one (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hhalt : P π C T = 0) (k : Int) (hk : 1 ≤ k)
    (hfirst : exitB π Dir.L (oorb (clk π) (Dir.R,0) 0) = true)
    (hsecond : exitB π Dir.L (oorb (clk π) (Dir.R,0) 1) = true)
    (htwo : Ent π C k T = 2) : Ent π C (k+1) T = 0 := by
  have hbal := hR.balance hZ k T (Nat.le_refl _)
  have hstart : P π C 0 = 0 := h0
  rw [hstart,hhalt,if_neg (show ¬ k ≤ (0:Int) by omega)] at hbal
  have heret := hR.EntL_eq_oc hZ hd k T (Nat.le_refl _)
  have heout := hR.Ent_eq_oc hZ hd k T (Nat.le_refl _)
  have hip : ip0 C k = (Dir.R,0) := ip0_blank_pos C h0 hblank (by omega)
  rw [hip] at heret heout
  obtain ⟨s,_,hs,hEnt⟩ := Ent_grow π C k 0 T (Nat.zero_le _)
    (by rw [htwo]; exact Nat.zero_lt_succ 1)
  have hsT : s + 1 < T := by
    apply Classical.byContradiction
    intro hn
    have he : s+1 = T := by omega
    have hh := hEnt.2
    rw [he,hhalt] at hh
    omega
  obtain ⟨hpos,hlast⟩ := hR.last_exit_towards_halt hZ hd (x := k) (by omega)
    ⟨s+1,hsT,hEnt.2⟩
  rw [hip,if_neg (show ¬ k < P π C T by omega)] at hlast
  have hz := oc_right_eq_zero_at_second_left hfirst hsecond hpos (by omega) hlast
  omega

/-- The one-unit saving on the right when the root-halting clock begins with two left exits. -/
theorem HaltRun.root_right_tail_saving (hR : HaltRun π C T) (hZ : NoZ π)
    (h0 : C.pos = 0) (hd : C.dir = Dir.L) (hblank : ∀ x, C.tape x = 0)
    (hhalt : P π C T = 0)
    (hfirst : exitB π Dir.L (oorb (clk π) (Dir.R,0) 0) = true)
    (hsecond : exitB π Dir.L (oorb (clk π) (Dir.R,0) 1) = true)
    (hc : 2 ≤ Ent π C 2 T) :
    outR π C T + 1 ≤ Ent π C 1 T + tri (Ent π C 2 T) := by
  have ht := sumB_add_one_le_tri (fun j => Ent π C (2 + (j : Int)) T) (by simpa using hc)
    (hR.right_tail_step hZ h0 hblank) (fun j hj => by
      have hz := hR.root_right_no_two_to_one hZ h0 hd hblank hhalt (2 + (j : Int))
        (by omega) hfirst hsecond hj
      rwa [show (2 : Int) + ((j+1 : Nat) : Int) = 2 + (j : Int) + 1 by omega])
    (Ent π C 1 T)
  rw [hR.outR_eq_head_tail hZ h0 hblank]
  change _ + 1 ≤ _ + tri (Ent π C 2 T)
  simp only [Int.ofNat_zero, Int.add_zero] at ht
  omega

private theorem oorb_next_of_exit {q : Dir × Nat} {d : Dir} {i : Nat}
    (h : exitB π d (oorb (clk π) q i) = true) :
    oorb (clk π) q (i + 1) = some (flipD d, wsym π (oorb (clk π) q i)) := by
  obtain ⟨p,v,hp,hπ,hw⟩ := exitB_true h
  change (oorb (clk π) q i).bind (clk π) = _
  rw [hw,hp]
  simp [clk,hπ]

private theorem exit_of_oorb_next {q : Dir × Nat} {d : Dir} {v i : Nat}
    (h : oorb (clk π) q (i + 1) = some (d,v)) :
    exitB π (flipD d) (oorb (clk π) q i) = true := by
  change (oorb (clk π) q i).bind (clk π) = some (d,v) at h
  cases hp : oorb (clk π) q i with
  | none => simp [hp] at h
  | some p =>
    rw [hp] at h
    change clk π p = some (d,v) at h
    unfold clk at h
    cases hr : π p.1 p.2 with
    | none => simp [hr] at h
    | some we =>
      obtain ⟨w,e⟩ := we
      rw [hr] at h
      have hp' : (flipD e,w) = (d,v) := Option.some.inj h
      have he : e = flipD d := flipD_inj (by rw [flipD_flipD]; exact congrArg Prod.fst hp')
      rw [he] at hr
      exact exitB_of hr

/-- Clock points before an entrance into the start of a terminating orbit lie outside
that orbit. Otherwise the terminating orbit would repeat its starting point. -/
private theorem prefix_disjoint_of_entry {q r p : Dir × Nat} {K n i j : Nat}
    (hstop : oorb (clk π) q K = none) (hentry : oorb (clk π) r n = some q)
    (hi : i < n) (hr : oorb (clk π) r i = some p) (hq : oorb (clk π) q j = some p) :
    False := by
  have h₁ := oorb_add (clk π) r i (n-i)
  rw [show i+(n-i)=n by omega,hentry,hr] at h₁
  have h₂ := oorb_add (clk π) q j (n-i)
  rw [hq] at h₂
  have eq : oorb (clk π) q (j+(n-i)) = some q := h₂.trans h₁.symm
  exact oorb_ne_of_path _ _ hstop (show 0<j+(n-i) by omega) (by rw [eq]; simp) eq.symm

/-- A clock entered at the root cannot start inside its terminal path when the root
has at least as many right exits as left exits. -/
private theorem root_orbit_excludes_right_start {a b n N N' : Nat}
    (hstop : oorb (clk π) (Dir.L,0) (N+1) = none)
    (hb : oc π (Dir.L,0) Dir.L N = b)
    (ha : oc π (Dir.R,0) Dir.L N' = a) (hba : b ≤ a) :
    oorb (clk π) (Dir.L,0) n ≠ some (Dir.R,0) := by
  intro hn
  cases n with
  | zero => simp [oorb] at hn
  | succ n =>
    have he : exitB π Dir.L (oorb (clk π) (Dir.L,0) n) = true :=
      exit_of_oorb_next hn
    have hprefix := oc_succ π (Dir.L,0) Dir.L n
    rw [he,if_pos rfl] at hprefix
    have hsum := oc_add_of_oorb hn Dir.L N'
    have hcap := oc_le_before_undefined hstop Dir.L (n+1+N')
    omega

private theorem cntB_append (P Q : Nat → Bool) (m : Nat) :
    ∀ n, cntB (fun i => if i < m then P i else Q (i-m)) (m+n) =
      cntB P m + cntB Q n := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.add_zero,cntB]
    apply cntB_congr
    intro i hi
    exact if_pos hi
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega,cntB_succ,ih,cntB_succ]
    rw [if_neg (show ¬ m+n<m by omega),show m+n-m=n by omega]
    omega

private theorem cntB_const_true : ∀ n, cntB (fun _ => true) n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [cntB_succ,if_pos rfl,ih]

/-- Allocate the right-direction coordinates to the disjoint prefix and the root's left exits. -/
private theorem root_prefix_coordinate_budget (hZ : NoZ π) {m N K n : Nat}
    (hm : 1 ≤ m) (hcl : Closed π m) (hstop : oorb (clk π) (Dir.L,0) K = none)
    (hentry : oorb (clk π) (Dir.R,0) n = some (Dir.L,0))
    (hprefix : ∀ i < n, ∃ v, oorb (clk π) (Dir.R,0) i = some (Dir.R,v)) :
    n + oc π (Dir.L,0) Dir.L N ≤ m := by
  let LH := fun i => exitB π Dir.L (oorb (clk π) (Dir.L,0) i)
  let P := fun i => if i < n then true else LH (i-n)
  let g := fun i => if i < n then ((oorb (clk π) (Dir.R,0) i).getD (Dir.R,0)).2
                   else wsym π (oorb (clk π) (Dir.L,0) (i-n))
  have hcount : cntB P (n+N) = n + oc π (Dir.L,0) Dir.L N := by
    rw [show P = (fun i => if i < n then true else LH (i-n)) from rfl,
      cntB_append,cntB_const_true]
    rfl
  have hvL : QValid m (Dir.L,0) := ⟨by decide, by omega⟩
  have hvR : QValid m (Dir.R,0) := ⟨by decide, by omega⟩
  have hstopR : oorb (clk π) (Dir.R,0) (n+K) = none := by
    rw [oorb_add,hentry]
    exact hstop
  have hnext {i : Nat} (hi : P i = true) (hni : ¬ i < n) :
      oorb (clk π) (Dir.L,0) (i-n+1) = some (Dir.R,g i) := by
    have hx : LH (i-n) = true := by simpa [P,hni] using hi
    have hh := oorb_next_of_exit hx
    simpa [g,hni,flipD] using hh
  rw [← hcount]
  apply cntB_le_of_inj (n+N) m P g
  · intro i _ hi
    by_cases hin : i < n
    · obtain ⟨v,hv⟩ := hprefix i hin
      have h := oorb_valid hZ hcl _ hvR i _ hv
      simpa [g,hin,hv] using h.2
    · exact (oorb_valid hZ hcl _ hvL (i-n+1) _ (hnext hi hin)).2
  · intro i j _ _ hi hj hij
    by_cases hin : i < n <;> by_cases hjn : j < n
    · obtain ⟨v,hv⟩ := hprefix i hin
      obtain ⟨w,hw⟩ := hprefix j hjn
      have he : v = w := by simpa [g,hin,hjn,hv,hw] using hij
      have eq : oorb (clk π) (Dir.R,0) i = oorb (clk π) (Dir.R,0) j := by rw [hv,hw,he]
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact (oorb_ne_of_path _ _ hstopR hlt (by rw [hw]; simp) eq).elim
      · rfl
      · exact (oorb_ne_of_path _ _ hstopR hgt (by rw [hv]; simp) eq.symm).elim
    · obtain ⟨v,hv⟩ := hprefix i hin
      have he : v = g j := by simpa [g,hin,hv] using hij
      exact (prefix_disjoint_of_entry hstop hentry hin hv (he.symm ▸ hnext hj hjn)).elim
    · obtain ⟨v,hv⟩ := hprefix j hjn
      have he : g i = v := by simpa [g,hjn,hv] using hij
      exact (prefix_disjoint_of_entry hstop hentry hjn hv (he ▸ hnext hi hin)).elim
    · have hu := hnext hi hin
      have hv := hnext hj hjn
      have eq : oorb (clk π) (Dir.L,0) (i-n+1) = oorb (clk π) (Dir.L,0) (j-n+1) := by
        rw [hu,hv,hij]
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact (oorb_ne_of_path _ _ hstop (by omega) (by rw [hv]; simp) eq).elim
      · rfl
      · exact (oorb_ne_of_path _ _ hstop (by omega) (by rw [hu]; simp) eq.symm).elim

private theorem cntB_const_false : ∀ n, cntB (fun _ => false) n = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [cntB_succ,if_neg (by decide : ¬ false = true),ih]

private theorem root_prefix_exit_counts {n : Nat}
    (hn : 0 < n) (hentry : oorb (clk π) (Dir.R,0) n = some (Dir.L,0))
    (hprefix : ∀ i < n, ∃ v, oorb (clk π) (Dir.R,0) i = some (Dir.R,v)) :
    oc π (Dir.R,0) Dir.L n = n-1 ∧ oc π (Dir.R,0) Dir.R n = 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1, by omega⟩
  have hlast : exitB π Dir.R (oorb (clk π) (Dir.R,0) k) = true := exit_of_oorb_next hentry
  have hall : ∀ i<k, exitB π Dir.L (oorb (clk π) (Dir.R,0) i) = true := by
    intro i hi
    obtain ⟨v,hv⟩ := hprefix (i+1) (by omega)
    exact exit_of_oorb_next hv
  have hL : oc π (Dir.R,0) Dir.L k = k :=
    (cntB_congr k hall).trans (cntB_const_true k)
  have hR : oc π (Dir.R,0) Dir.R k = 0 :=
    (cntB_congr k (fun i hi => exitB_other_false (hall i hi) (by decide))).trans
      (cntB_const_false k)
  constructor
  · rw [oc_succ,hL,exitB_other_false hlast (by decide : Dir.R ≠ Dir.L),
      if_neg (by decide : ¬ false = true)]
    omega
  · rw [oc_succ,hR,hlast]
    rfl

/-- Saturated root stop with a positive right tail. The right clock starts with
two left exits in the exceptional corner of the numerical upper bound. -/
theorem HaltRun.root_merge_constraints (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π)
    {m : Nat} (hm : 1 ≤ m) (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hhalt : P π C T = 0)
    (hsat : Ent π C 1 T + 1 = m) (hbpos : 0 < EntL π C 0 T) (hcpos : 0 < Ent π C 2 T) :
    EntL π C 0 T ≤ m-3 ∧ Ent π C 2 T ≤ m-2 ∧
    (EntL π C 0 T = m-3 →
      exitB π Dir.L (oorb (clk π) (Dir.R,0) 0) = true ∧
      exitB π Dir.L (oorb (clk π) (Dir.R,0) 1) = true) := by
  let a := Ent π C 1 T
  let b := EntL π C 0 T
  let c := Ent π C 2 T
  let N := Vis π C 0 T
  let M := Vis π C 1 T
  change a + 1 = m at hsat
  change 0 < b at hbpos
  change 0 < c at hcpos
  have hiL : ip0 C 0 = (Dir.L,0) := ip0_blank_nonpos C h0 hblank (by omega)
  have hiR : ip0 C 1 = (Dir.R,0) := ip0_blank_pos C h0 hblank (by omega)
  have hstop : oorb (clk π) (Dir.L,0) (N+1) = none := by
    have h := hR.halt_orbit hZ hd
    rwa [hhalt,hiL] at h
  have hLb : oc π (Dir.L,0) Dir.L N = b := by
    have h := hR.EntL_eq_oc hZ hd 0 T (Nat.le_refl _)
    rw [hiL] at h
    exact h.symm
  have huniv := (hR.root_entry_budget hZ hm hcl h0 hd hblank hhalt)
  have hba : b ≤ a := huniv.2.1
  have hcover : ∀ v, v < m → ∃ j, j ≤ N ∧ oorb (clk π) (Dir.L,0) j = some (Dir.L,v) :=
    huniv.2.2 hsat
  have hstart : P π C 0 = 0 := h0
  have hbalR := hR.balance hZ 1 T (Nat.le_refl _)
  rw [hstart,hhalt,if_neg (by decide : ¬ (1:Int) ≤ 0),Nat.add_zero,Nat.add_zero] at hbalR
  have hRa : oc π (Dir.R,0) Dir.L M = a := by
    have h := hR.EntL_eq_oc hZ hd 1 T (Nat.le_refl _)
    rw [hiR] at h
    exact h.symm.trans hbalR.symm
  have hRc : oc π (Dir.R,0) Dir.R M = c := by
    have h := hR.Ent_eq_oc hZ hd 1 T (Nat.le_refl _)
    rw [hiR,show (1:Int)+1=2 by decide] at h
    exact h.symm
  have hvalidR : QValid m (Dir.R,0) := ⟨by decide, by omega⟩
  have hen : ∃ n, oorb (clk π) (Dir.R,0) n = some (Dir.L,0) := by
    obtain ⟨i,_,hi⟩ := cntB_pos (P := fun i => exitB π Dir.R (oorb (clk π) (Dir.R,0) i)) M
      (by change 0 < oc π (Dir.R,0) Dir.R M; rwa [hRc])
    let v := wsym π (oorb (clk π) (Dir.R,0) i)
    have hor : oorb (clk π) (Dir.R,0) (i+1) = some (Dir.L,v) := oorb_next_of_exit hi
    have hv := (oorb_valid hZ hcl _ hvalidR _ _ hor).2
    obtain ⟨j,_,hol⟩ := hcover v hv
    rcases oorb_meet_at_start (fun _ _ _ h₁ h₂ => clk_inj hrev h₁ h₂) hol hor with h | h
    · obtain ⟨n,hn⟩ := h
      exact (root_orbit_excludes_right_start hstop hLb hRa hba hn).elim
    · exact h
  obtain ⟨n,hen⟩ := hen
  have hn : 0 < n := by
    cases n with
    | zero => simp [oorb] at hen
    | succ n => omega
  have hpre : ∀ i < n, ∃ v, oorb (clk π) (Dir.R,0) i = some (Dir.R,v) := by
    intro i hi
    have hne := oorb_ne_none_of_le (clk π) (Dir.R,0) (show i≤n by omega) (by rw [hen]; simp)
    cases h : oorb (clk π) (Dir.R,0) i with
    | none => exact (hne h).elim
    | some p =>
      obtain ⟨d,v⟩ := p
      have hh := oorb_valid hZ hcl _ hvalidR _ _ h
      cases d with
      | Z => exact (hh.1 rfl).elim
      | L =>
        obtain ⟨j,_,hj⟩ := hcover v hh.2
        exact (prefix_disjoint_of_entry hstop hen hi h hj).elim
      | R => exact ⟨v,rfl⟩
  have hbudget := root_prefix_coordinate_budget hZ (N := N) hm hcl hstop hen hpre
  rw [hLb] at hbudget
  obtain ⟨hpreL,hpreR⟩ := root_prefix_exit_counts hn hen hpre
  have haM : a ≤ M := by
    have hh := cntB_le_of_inj M M
      (fun i => exitB π Dir.L (oorb (clk π) (Dir.R,0) i))
      id (fun _ hi _ => hi) (fun _ _ _ _ _ _ h => h)
    change oc π (Dir.R,0) Dir.L M ≤ M at hh
    rwa [hRa] at hh
  have hnM : n ≤ M := by omega
  let j := M-n
  have hL := oc_add_of_oorb hen Dir.L j
  have hH := oc_add_of_oorb hen Dir.R j
  have hnj : n+j=M := by dsimp [j]; omega
  rw [hnj,hRa,hpreL] at hL
  rw [hnj,hRc,hpreR] at hH
  have hcap := oc_le_before_undefined hstop Dir.L j
  rw [hLb] at hcap
  have hLall : oc π (Dir.L,0) Dir.L j = b := by omega
  have hlen : n-1=a-b := by omega
  have hRb : b ≤ oc π (Dir.L,0) Dir.R j := by
    apply Classical.byContradiction
    intro hb
    have him : ip0 C (-1) = (Dir.L,0) := ip0_blank_nonpos C h0 hblank (by omega)
    have hbalL := hR.balance hZ 0 T (Nat.le_refl _)
    rw [hstart,hhalt,if_pos (by decide : (0:Int) ≤ 0)] at hbalL
    have hret := hR.Ent_eq_oc hZ hd (-1) T (Nat.le_refl _)
    rw [him,show (-1:Int)+1=0 by decide] at hret
    have hlong : j ≤ Vis π C (-1) T := by
      by_cases hs : j ≤ Vis π C (-1) T
      · exact hs
      · have hr := oc_mono π (Dir.L,0) Dir.R (show Vis π C (-1) T ≤ j by omega)
        dsimp [b] at hb
        omega
    have hmore := oc_mono π (Dir.L,0) Dir.L hlong
    have hback := hR.EntL_eq_oc hZ hd (-1) T (Nat.le_refl _)
    rw [him] at hback
    rw [←hback,hLall] at hmore
    have hdec := hR.depth_step_left hZ 0 (fun x _ => hblank x) (by omega)
    rw [show (0:Int)-1= -1 by decide] at hdec
    change _ < b ∨ _ = 0 at hdec
    rcases hdec with h | h <;> omega
  have hcdec := hR.depth_step hZ 1 (fun x _ => hblank x) (by omega)
  rw [show (1:Int)+1=2 by decide] at hcdec
  have hca : c < a := by
    change c < a ∨ c = 0 at hcdec
    rcases hcdec with h | h <;> omega
  change b≤m-3 ∧ c≤m-2 ∧ _
  refine ⟨by omega, by omega, fun hb => ?_⟩
  have hn3 : n = 3 := by omega
  obtain ⟨v,hv⟩ := hpre 1 (by omega)
  obtain ⟨w,hw⟩ := hpre 2 (by omega)
  exact ⟨exit_of_oorb_next (i := 0) hv,exit_of_oorb_next (i := 1) hw⟩

/-- The sharp upper bound for the root-halting normalized runs at width at least four. -/
theorem HaltRun.root_sharp_bound (hR : HaltRun π C T) (hZ : NoZ π) (hrev : Rev π)
    {m : Nat} (hm : 4 ≤ m) (hcl : Closed π m) (h0 : C.pos = 0) (hd : C.dir = Dir.L)
    (hblank : ∀ x, C.tape x = 0) (hhalt : P π C T = 0) :
    T+1 ≤ bbrev2SharpBound m := by
  let a := Ent π C 1 T
  let b := EntL π C 0 T
  let c := Ent π C 2 T
  have hcount := hR.ledger hZ h0 T (Nat.le_refl _)
  rw [hhalt] at hcount
  change T + 0 = 2*(outR π C T + outL π C T) at hcount
  have hor := hR.outR_le hZ h0 hblank
  have hol := hR.outL_le hZ h0 hblank
  have htail := hR.outR_le_head_tri_tail hZ h0 hblank
  obtain ⟨ha,hba,_⟩ := hR.root_entry_budget hZ (by omega) hcl h0 hd hblank hhalt
  change a+1≤m at ha
  by_cases hb : b=0
  · change outL π C T ≤ tri b at hol
    rw [hb] at hol
    change outL π C T ≤ 0 at hol
    have hu := root_stop_one_side_budget (m := m) (a := a) (by omega) (by omega) hor
    omega
  · have geometry (h : a=m-1) (hpos : 0<c) :=
      hR.root_merge_constraints hZ hrev (by omega) hcl h0 hd hblank hhalt
        (show a+1=m by omega) (show 0<b by omega) hpos
    have h := root_stop_budget hm (show a≤m-1 by omega) hba hor hol htail
      (fun ha' hc' => ⟨(geometry ha' hc').1,(geometry ha' hc').2.1⟩) (by
        intro ha' hb' hc'
        have hcpos : 0<c := by omega
        obtain ⟨h0',h1'⟩ := (geometry ha' hcpos).2.2 hb'
        exact hR.root_right_tail_saving hZ h0 hd hblank hhalt h0' h1' (show 2≤c by omega))
    omega

#print axioms oc_add_of_oorb
#print axioms HaltRun.outR_le_head_tri_tail
#print axioms HaltRun.root_entry_budget
#print axioms HaltRun.root_right_tail_saving
#print axioms HaltRun.root_merge_constraints
#print axioms HaltRun.root_sharp_bound

end URTM.TwoState
