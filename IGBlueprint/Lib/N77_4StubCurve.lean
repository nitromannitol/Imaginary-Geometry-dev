import IGBlueprint.Lib.N77_4StubLevel
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N77_4Stubs
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.S76LimitData

/-! Node 77.4, first half, clause (a) on curves: a pair which keeps the stubs is the same thing as
an ordered pair of lines with the two stubs, up to the turn count. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open InteractingSLE IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N77_4
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)
open scoped Real

namespace IGBlueprint.Lib.N77_4S

/-! ### The definitions of the statement, with the same bodies -/

def shiftP (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

def lifts (a : Passage) (A : Curve) := a.line ∧ a.packedLine.map expPacked = A

def lower (a b : Passage) :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

def ordered (p q : Passage) (A : Curve × Curve) :=
  lifts p A.1 ∧ lifts q A.2 ∧
    ∀ i : ℤ, let a := shiftP p i
             let b := shiftP q i
             let c := shiftP p (i+1)
             lower a b ∧ lower b c ∧ ¬a.sharedAny b ∧ ¬b.sharedAny c ∧ logPartition a b c

instance : Nonempty Passage := ⟨⟨∅, 0, 0, 0⟩⟩

def held (A : Curve) : Passage :=
  Classical.epsilon fun a : Passage =>
    lifts a A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn

def rel (a : Passage) (B : Curve) : Passage :=
  Classical.epsilon fun b : Passage =>
    lifts b B ∧ ordered a b (a.packedLine.map expPacked, B)

def mturns (A : Curve) (t u : ℝ) : ℤ :=
  let θ := Classical.epsilon A.argLift
  ⌊(θ u-θ t-(value (A.run u)).arg+(value (A.run t)).arg)/fullTurn⌋

def innerF (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerF (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ

def keeps (A D : Curve) (j : ℤ) (x : Curve × Curve) : Prop :=
  A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1 ∧
    A.finish ∉ x.2.trace ∧ D.start ∉ x.2.trace ∧
    mturns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
    ordered (held x.1) (rel (held x.1) x.2) x

/-! ### The curve of a line -/

def cv (u : ℝ → ℂ) : Curve := Curve.ofFun (proj u)

theorem pl (u : ℝ → ℂ) (h : ProperLine u) : (linePass u).packedLine.map expPacked = cv u :=
  map_expPacked (linePass_line h)

theorem lifts_line {u : ℝ → ℂ} (h : ProperLine u) : lifts (linePass u) (cv u) :=
  ⟨linePass_line h, pl u h⟩

theorem of_lifts {a : Passage} {A : Curve} (h : lifts a A) : ProperLine a.pos ∧ A = cv a.pos :=
  ⟨proper_of_line h.1, by rw [← h.2, map_expPacked h.1]; rfl⟩

theorem pos_ut (f : ℝ → ℂ) (i : ℤ) : deck i ∘ f = ut f i := by
  funext t
  exact deck_eq i (f t)

theorem cont_proj {u : ℝ → ℂ} (h : ProperLine u) : ContinuousOn (proj u) (Icc 0 1) :=
  continuousOn_proj (a := linePass u) (linePass_line h)

theorem proj_ut (u : ℝ → ℂ) (k : ℤ) : proj (ut u k) = proj u := by
  funext r
  have z : ∀ f : ℝ → ℂ, ∀ r ≤ (0 : ℝ), proj f r = pt 0 := fun f r hr => by
    rw [proj, packedPath, phi, if_pos hr, expPacked_neg]
  have o : ∀ f : ℝ → ℂ, ∀ r, (1 : ℝ) ≤ r → proj f r = pole := fun f r hr => by
    rw [proj, packedPath, phi, if_neg (not_le.2 (zero_lt_one.trans_le hr)), if_pos hr,
      expPacked_pos]
  rcases le_or_gt r 0 with h | h
  · rw [z _ r h, z _ r h]
  rcases le_or_gt 1 r with h' | h'
  · rw [o _ r h', o _ r h']
  have e : cexp (turn k) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    unfold turn fullTurn
    push_cast
    ring
  rw [proj_mem _ ⟨h, h'⟩, proj_mem _ ⟨h, h'⟩]
  refine congrArg _ ?_
  show cexp (u (logit r) + turn k) = cexp (u (logit r))
  rw [Complex.exp_add, e, mul_one]

theorem cv_ut (u : ℝ → ℂ) (k : ℤ) : cv (ut u k) = cv u := by
  unfold cv
  rw [proj_ut]

/-- The clock of a line in its curve. -/
theorem clock {u : ℝ → ℂ} (h : ProperLine u) :
    ∃ ψ : ℝ → ℝ, Clk ψ ∧ StrictMonoOn ψ (Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      Clocked (proj u) ψ := by
  obtain ⟨ψ, hψ, hi, hr⟩ := run_proj (A := cv u) (linePass_line h) rfl
  have s : StrictMonoOn ψ (Icc 0 1) := fun a ha b hb hab =>
    lt_of_le_of_ne (hψ.mono ha hb hab.le) fun e => hab.ne (hi ha hb e)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : ψ 0 = 0 := by
    obtain ⟨a, ha, e⟩ := hψ.surj m0
    exact le_antisymm ((hψ.mono m0 ha ha.1).trans e.le) (hψ.maps m0).1
  have h1 : ψ 1 = 1 := by
    obtain ⟨a, ha, e⟩ := hψ.surj m1
    exact le_antisymm (hψ.maps m1).2 (e.symm.le.trans (hψ.mono ha m1 ha.2))
  exact ⟨ψ, hψ, s, h0, h1, ⟨hψ, hr⟩⟩

/-- The initial part of the curve of a line. -/
theorem part_init {u : ℝ → ℂ} (h : ProperLine u) {ψ : ℝ → ℝ} (hψ : Clocked (proj u) ψ)
    (hs : StrictMonoOn ψ (Icc 0 1)) (h0 : ψ 0 = 0) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (cv u).part 0 (ψ a) = Curve.ofFun fun r => proj u (a * r) := by
  have am : a ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ha
  have pos : 0 < ψ a := by
    have := hs ⟨le_rfl, zero_le_one⟩ am ha.1
    rwa [h0] at this
  have mem : ∀ r ∈ Icc (0 : ℝ) 1, a * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg am.1 hr.1, mul_le_one₀ am.2 hr.1 hr.2⟩
  have le : ∀ r ∈ Icc (0 : ℝ) 1, a * r ≤ a := fun r hr => by
    nlinarith [hr.2, am.1]
  set σ : ℝ → ℝ := fun r => ψ (a * r) / ψ a with hσ
  have σm : MonotoneOn σ (Icc 0 1) := fun x hx y hy hxy =>
    div_le_div_of_nonneg_right (hψ.mono (mem x hx) (mem y hy)
      (mul_le_mul_of_nonneg_left hxy am.1)) pos.le
  have σc : Clk σ := by
    refine ⟨σm, fun r hr => ⟨div_nonneg (hψ.maps (mem r hr)).1 pos.le,
      (div_le_one pos).2 (hψ.mono (mem r hr) am (le r hr))⟩, fun y hy => ?_⟩
    have ym : ψ a * y ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg pos.le hy.1, mul_le_one₀ (hψ.maps am).2 hy.1 hy.2⟩
    obtain ⟨s, sm, e⟩ := hψ.surj ym
    have sa : s ≤ a := by
      by_contra c
      have := hs am sm (not_le.1 c)
      rw [e] at this
      nlinarith [hy.2]
    refine ⟨s / a, ⟨div_nonneg sm.1 am.1, (div_le_one ha.1).2 sa⟩, ?_⟩
    simp only [hσ]
    rw [mul_div_cancel₀ s ha.1.ne', e, mul_div_cancel_left₀ y pos.ne']
  have cg : ContinuousOn (fun r => (cv u).run (ψ a * r)) (Icc 0 1) :=
    ((N17_2Window.continuous_run (cv u)).comp (by fun_prop)).continuousOn
  have e : (cv u).part 0 (ψ a) = Curve.ofFun fun r => (cv u).run (ψ a * r) := by
    unfold Curve.part
    refine congrArg Curve.ofFun (funext fun r => ?_)
    rw [zero_add, sub_zero]
  rw [e]
  refine (N62_7Fin.ofFun_reparam (g := fun r => (cv u).run (ψ a * r)) cg σc fun r hr => ?_).symm
  have := hψ.run (a * r) (mem r hr)
  show (cv u).run (ψ a * (ψ (a * r) / ψ a)) = proj u (a * r)
  rw [mul_div_cancel₀ _ pos.ne']
  exact this

/-- The final part of the curve of a line. -/
theorem part_fin {u : ℝ → ℂ} {ψ : ℝ → ℝ} (hψ : Clocked (proj u) ψ)
    (hs : StrictMonoOn ψ (Icc 0 1)) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    (cv u).part (ψ b) 1 = Curve.ofFun fun r => proj u (b + (1 - b) * r) :=
  (N62_7Fin.part_ofFun hψ hs ⟨hb.1.le, hb.2⟩).2

theorem cont_init {u : ℝ → ℂ} (h : ProperLine u) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun r => proj u (a * r)) (Icc 0 1) :=
  (cont_proj h).comp (by fun_prop) fun r hr => ⟨mul_nonneg ha.1 hr.1, mul_le_one₀ ha.2 hr.1 hr.2⟩

theorem cont_fin {u : ℝ → ℂ} (h : ProperLine u) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun r => proj u (b + (1 - b) * r)) (Icc 0 1) :=
  (cont_proj h).comp (by fun_prop) fun r hr =>
    ⟨add_nonneg hb.1 (mul_nonneg (by linarith [hb.2]) hr.1), by nlinarith [hr.2, hb.2]⟩

/-! ### The two ends of the stubs -/

/-- The first path `u` has the stubs `A`, `D`, cut at the parameters `p`, `q`. -/
structure Ends (A D : Curve) (u : ℝ → ℂ) (p q : ℝ) : Prop where
  a : A = Curve.ofFun fun r => proj u (logistic p * r)
  d : D = Curve.ofFun fun r => proj u (logistic q + (1 - logistic q) * r)

theorem lg (p : ℝ) : logistic p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (logistic_mem p)

theorem finish_A {A D : Curve} {u : ℝ → ℂ} {p q : ℝ} (hu : ProperLine u) (h : Ends A D u p q) :
    A.finish = pt (cexp (u p)) := by
  rw [h.a]
  unfold Curve.finish
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (cont_init hu (lg p))
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : φ 1 = 1 := by
    obtain ⟨a, ha, e⟩ := hφ.surj m1
    exact le_antisymm (hφ.maps m1).2 (e.symm.le.trans (hφ.mono ha m1 ha.2))
  have := hφ.run 1 m1
  rw [h1] at this
  rw [this, mul_one, proj_mem _ (logistic_mem p), logit_logistic]

theorem start_D {A D : Curve} {u : ℝ → ℂ} {p q : ℝ} (hu : ProperLine u) (h : Ends A D u p q) :
    D.start = pt (cexp (u q)) := by
  rw [h.d]
  unfold Curve.start
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (cont_fin hu (lg q))
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h0 : φ 0 = 0 := by
    obtain ⟨a, ha, e⟩ := hφ.surj m0
    exact le_antisymm ((hφ.mono m0 ha ha.1).trans e.le) (hφ.maps m0).1
  have := hφ.run 0 m0
  rw [h0] at this
  rw [this, mul_zero, add_zero, proj_mem _ (logistic_mem q), logit_logistic]

theorem pt_exp_eq {x y : ℂ} (h : (pt (cexp x) : Sph) = pt (cexp y)) : ∃ j : ℤ, x = y + turn j := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
  refine ⟨j, ?_⟩
  rw [hj]
  unfold turn fullTurn
  push_cast
  ring

theorem pt_exp_turn (x : ℂ) (j : ℤ) : (pt (cexp (x - turn j)) : Sph) = pt (cexp x) := by
  have e : cexp (turn j) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨j, ?_⟩
    unfold turn fullTurn
    push_cast
    ring
  rw [Complex.exp_sub, e, div_one]

/-- A point of the plane away from the origin is on the curve exactly when a translate of each of
its logarithms is on the line. -/
theorem trace_exp {u : ℝ → ℂ} (hu : ProperLine u) (z : ℂ) :
    (pt (cexp z) : Sph) ∈ (cv u).trace ↔ ∃ j : ℤ, z - turn j ∈ range u := by
  obtain ⟨ψ, -, -, -, -, hψ⟩ := clock hu
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨r, hr, rfl⟩ := hψ.surj hs
    rw [show (cv u).run (ψ r) = proj u r from hψ.run r hr] at e
    rcases icc_cases hr with h | h | h
    · rw [h, proj_zero] at e
      exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero z)
    · rw [h, proj_one] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    · rw [proj_mem _ h] at e
      obtain ⟨j, hj⟩ := pt_exp_eq e.symm
      exact ⟨j, logit r, by rw [hj, add_sub_cancel_right]⟩
  · rintro ⟨j, t, e⟩
    refine ⟨ψ (logistic t), hψ.maps (lg t), ?_⟩
    rw [show (cv u).run (ψ (logistic t)) = proj u (logistic t) from hψ.run _ (lg t),
      proj_mem _ (logistic_mem t), logit_logistic, e, pt_exp_turn]

/-- The stubs of the lines from the stubs of the curves. -/
theorem stubs_of {A D : Curve} {u v : ℝ → ℂ} {p q : ℝ} (hu : ProperLine u) (hv : ProperLine v)
    (hpq : p < q) (h : Ends A D u p q) (dis : Disjoint A.trace D.trace)
    (vA : (cv u).visits A.finish = 1) (vD : (cv u).visits D.start = 1)
    (oA : A.finish ∉ (cv v).trace) (oD : D.start ∉ (cv v).trace) : Stubs u v p q := by
  obtain ⟨ψ, -, ψs, -, -, hψ⟩ := clock hu
  have run : ∀ r ∈ Icc (0 : ℝ) 1, (cv u).run (ψ r) = proj u r := hψ.run
  have fA := finish_A hu h
  have fD := start_D hu h
  -- a point which is visited once
  have once : ∀ (x : ℝ), (cv u).visits (pt (cexp (u x))) = 1 →
      ∀ j : ℤ, j ≠ 0 → u x - turn j ∉ range u := by
    intro x h1 j hj ⟨s, e⟩
    obtain ⟨c, hc⟩ := encard_eq_one.1 h1
    have mem : ∀ t : ℝ, (pt (cexp (u t)) : Sph) = pt (cexp (u x)) →
        ψ (logistic t) ∈ (cv u).times (pt (cexp (u x))) := fun t ht =>
      ⟨hψ.maps (lg t), by rw [run _ (lg t), proj_mem _ (logistic_mem t), logit_logistic, ht]⟩
    have m1 := mem x rfl
    have m2 := mem s (by rw [e, pt_exp_turn])
    rw [hc] at m1 m2
    have := ψs.injOn (lg s) (lg x) (m2.trans m1.symm)
    have := strictMono_logistic.injective this
    subst this
    have h3 : turn j = 0 := by linear_combination e
    have h4 := congrArg Complex.im h3
    rw [turn_im, Complex.zero_im] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact fullTurn_pos'.ne' h5
    · exact hj (by exact_mod_cast h5)
  have off : ∀ x : ℝ, (pt (cexp (u x)) : Sph) ∉ (cv v).trace →
      ∀ j : ℤ, u x - turn j ∉ range v := fun x h1 j h2 => h1 ((trace_exp hv _).2 ⟨j, h2⟩)
  rw [fA] at vA oA
  rw [fD] at vD oD
  refine ⟨hpq, fun s hs t ht j e => ?_, once p vA, once q vD, off p oA, off q oD⟩
  have onA : (pt (cexp (u s)) : Sph) ∈ A.trace := by
    rw [h.a]
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (cont_init hu (lg p))
    have m : logistic s / logistic p ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (lg s).1 (lg p).1,
        (div_le_one (logistic_mem p).1).2 (strictMono_logistic.monotone hs)⟩
    refine ⟨φ _, hφ.maps m, ?_⟩
    rw [hφ.run _ m, mul_div_cancel₀ _ (logistic_mem p).1.ne', proj_mem _ (logistic_mem s),
      logit_logistic]
  have onD : (pt (cexp (u s)) : Sph) ∈ D.trace := by
    have ee : (pt (cexp (u s)) : Sph) = pt (cexp (u t)) := by
      have := pt_exp_turn (u s) j
      rw [show u s - turn j = u t by rw [e, add_sub_cancel_right]] at this
      exact this.symm
    rw [ee, h.d]
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (cont_fin hu (lg q))
    have d0 : 0 < 1 - logistic q := by linarith [(logistic_mem q).2]
    have m : (logistic t - logistic q) / (1 - logistic q) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 (strictMono_logistic.monotone ht)) d0.le,
        (div_le_one d0).2 (by linarith [(logistic_mem t).2])⟩
    refine ⟨φ _, hφ.maps m, ?_⟩
    rw [hφ.run _ m, mul_div_cancel₀ _ d0.ne', add_sub_cancel, proj_mem _ (logistic_mem t),
      logit_logistic]
  exact disjoint_left.1 dis onA onD

/-! ### Ordered lines -/

theorem shift_pos (a : Passage) (i : ℤ) : (shiftP a i).pos = ut a.pos i := pos_ut a.pos i

theorem sw_of_ordered {a b : Passage} {x : Curve × Curve} (h : ordered a b x) :
    SW a.pos b.pos ∧ x.1 = cv a.pos ∧ x.2 = cv b.pos := by
  obtain ⟨la, lb, H⟩ := h
  obtain ⟨pa, ea⟩ := of_lifts la
  obtain ⟨pb, eb⟩ := of_lifts lb
  have H0 := H 0
  simp only [zero_add] at H0
  obtain ⟨l1, l2, n1, n2, -⟩ := H0
  have s0 : ∀ c : Passage, (shiftP c 0).pos = c.pos := fun c => by
    rw [shift_pos, ut_zero]
  have a1 : Above a.pos b.pos := by
    have := l1.2.2.2
    have e : (shiftP a 0).above = a.above := by
      unfold Passage.above
      rw [s0]
    rw [e, s0] at this
    exact this
  have a2 : Above b.pos (ut a.pos 1) := by
    have := l2.2.2.2
    have e : (shiftP b 0).above = b.above := by
      unfold Passage.above
      rw [s0]
    rw [e, shift_pos] at this
    exact this
  refine ⟨⟨pa, pb, a1, a2, fun c => n1 ?_, fun c => n2 ?_⟩, ea, eb⟩
  · have pa0 : ProperLine (shiftP a 0).pos := by rw [s0]; exact pa
    have pb0 : ProperLine (shiftP b 0).pos := by rw [s0]; exact pb
    refine sharedAny_of_shares pa0 pb0 la.1.1 lb.1.1 ?_
    rw [s0, s0]; exact c
  · have pb0 : ProperLine (shiftP b 0).pos := by rw [s0]; exact pb
    have pa1 : ProperLine (shiftP a 1).pos := by rw [shift_pos]; exact proper_ut pa 1
    refine sharedAny_of_shares pb0 pa1 lb.1.1 la.1.1 ?_
    rw [s0, shift_pos]
    exact shares_flip (proper_ut pa 1) pb c

theorem noShare_of {f g : ℝ → ℂ} (h : ¬Shares f g) : N29_5Fin.NoShare f g :=
  fun x y x' y' hxy _ e => h ⟨x, y, hxy, e ▸ image_subset_range _ _⟩

theorem ordered_of_sw {u v : ℝ → ℂ} (W : SW u v) :
    ordered (linePass u) (linePass v) (cv u, cv v) := by
  refine ⟨lifts_line W.U, lifts_line W.V, fun i => ?_⟩
  set a := shiftP (linePass u) i with ha
  set b := shiftP (linePass v) i with hb
  set c := shiftP (linePass u) (i + 1) with hc
  have ea : a.pos = ut u i := shift_pos _ _
  have eb : b.pos = ut v i := shift_pos _ _
  have ec : c.pos = ut u (i + 1) := shift_pos _ _
  have pa : ProperLine a.pos := ea ▸ proper_ut W.U i
  have pb : ProperLine b.pos := eb ▸ proper_ut W.V i
  have pc : ProperLine c.pos := ec ▸ proper_ut W.U (i + 1)
  have ab : Above a.pos b.pos := by rw [ea, eb]; exact W.uvj i
  have bc : Above b.pos c.pos := by
    rw [eb, ec]
    have := W.vuj (i + 1)
    rwa [add_sub_cancel_right] at this
  have nab : ¬Shares a.pos b.pos := by
    rw [ea, eb]
    rintro ⟨s, t, hst, h⟩
    refine W.n1 ⟨s, t, hst, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := mem_ut.1 (h ⟨x, hx, rfl⟩)
    simpa only [ut, add_sub_cancel_right] using this
  have ncb : ¬Shares c.pos b.pos := by
    rw [ec, eb]
    rintro ⟨s, t, hst, h⟩
    refine W.n2 ⟨s, t, hst, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := mem_ut.1 (h ⟨x, hx, rfl⟩)
    have e : ut u (i + 1) x - turn i = ut u 1 x := by
      simp only [ut, turn_add]; ring
    rwa [e] at this
  have nbc : ¬Shares b.pos c.pos := fun h => ncb (shares_flip pb pc h)
  refine ⟨plower_of_above pa pb ab, plower_of_above pb pc bc, fun h => nab ?_, fun h => nbc ?_, ?_⟩
  · exact shares_of_sharedAny pa pb h
  · exact shares_of_sharedAny pb pc h
  · have hcu : c.pos = deck 1 ∘ a.pos := by
      rw [ec, pos_ut, ea, ut_ut]
    exact N29_5Fin.logPartition_of pa pb hcu
      (N29_5Fin.below_of_up pa pb ab) (N29_5Fin.below_of_up pb pc bc) (noShare_of nab) (noShare_of ncb)

/-! ### The turn count -/

theorem mturns_eq {A D : Curve} {u v : ℝ → ℂ} {p q : ℝ} (W : SW u v) (S : Stubs u v p q)
    (h : Ends A D u p q) {ψ : ℝ → ℝ} (hψ : Clocked (proj u) ψ) (hs : StrictMonoOn ψ (Icc 0 1))
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) :
    mturns (cv u) (ψ (logistic p)) (ψ (logistic q)) =
      ⌊((u q).im - (u p).im - (value D.start).arg + (value A.finish).arg) / fullTurn⌋ := by
  have run : ∀ r ∈ Icc (0 : ℝ) 1, (cv u).run (ψ r) = proj u r := hψ.run
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the inverse of the clock on the open interval
  set χ : ℝ → ℝ := Function.invFunOn ψ (Icc 0 1) with hχ
  have χm : ∀ t ∈ Icc (0 : ℝ) 1, χ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    Function.invFunOn_mem (hψ.surj ht)
  have χe : ∀ t ∈ Icc (0 : ℝ) 1, ψ (χ t) = t := fun t ht => Function.invFunOn_eq (hψ.surj ht)
  have χψ : ∀ r ∈ Icc (0 : ℝ) 1, χ (ψ r) = r := fun r hr =>
    hs.injOn (χm _ (hψ.maps hr)) hr (χe _ (hψ.maps hr))
  have χi : ∀ t ∈ Ioo (0 : ℝ) 1, χ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have t' := Ioo_subset_Icc_self ht
    rcases icc_cases (χm t t') with c | c | c
    · have := χe t t'
      rw [c, h0] at this
      exact absurd this ht.1.ne
    · have := χe t t'
      rw [c, h1] at this
      exact absurd this ht.2.ne'
    · exact c
  have χc : ContinuousOn χ (Ioo 0 1) := by
    have mono : StrictMonoOn χ (Ioo 0 1) := fun x hx y hy hxy => by
      by_contra c
      have x' := Ioo_subset_Icc_self hx
      have y' := Ioo_subset_Icc_self hy
      have := hψ.mono (χm y y') (χm x x') (not_lt.1 c)
      rw [χe y y', χe x x'] at this
      exact absurd this (not_le.2 hxy)
    have img : χ '' Ioo 0 1 = Ioo 0 1 := by
      refine Subset.antisymm (image_subset_iff.2 χi) fun r hr => ?_
      have r' := Ioo_subset_Icc_self hr
      refine ⟨ψ r, ⟨?_, ?_⟩, χψ r r'⟩
      · have := hs m0 r' hr.1
        rwa [h0] at this
      · have := hs r' m1 hr.2
        rwa [h1] at this
    intro t ht
    refine (mono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds ht.1 ht.2) ?_).continuousWithinAt
    rw [img]
    have := χi t ht
    exact Ioo_mem_nhds this.1 this.2
  set θ0 : ℝ → ℝ := fun t => (u (logit (χ t))).im with hθ0
  have val : ∀ t ∈ Ioo (0 : ℝ) 1, (cv u).run t = pt (cexp (u (logit (χ t)))) := by
    intro t ht
    have t' := Ioo_subset_Icc_self ht
    have := run (χ t) (χm t t')
    rw [χe t t', proj_mem _ (χi t ht)] at this
    exact this
  have good : (cv u).argLift θ0 := by
    refine ⟨?_, fun t ht => ?_⟩
    · refine Complex.continuous_im.comp_continuousOn (W.U.cont.comp_continuousOn ?_)
      exact continuousOn_logit.comp χc χi
    · rw [val t ht]
      refine ⟨OnePoint.coe_ne_infty _, fun c => Complex.exp_ne_zero _ (OnePoint.coe_injective c), ?_⟩
      show cis (θ0 t) = cexp (u (logit (χ t))) / ‖cexp (u (logit (χ t)))‖
      have n : ‖cexp (u (logit (χ t)))‖ = Real.exp (u (logit (χ t))).re := Complex.norm_exp _
      have e : cexp (u (logit (χ t))) =
          (Real.exp (u (logit (χ t))).re : ℂ) * cis (θ0 t) := by
        unfold cis
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        refine congrArg _ ?_
        rw [hθ0]
        exact (Complex.re_add_im _).symm
      rw [n]
      have ne : (Real.exp (u (logit (χ t))).re : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_pos _).ne'
      rw [eq_div_iff ne]
      rw [e, mul_comm]
  have spec : (cv u).argLift (Classical.epsilon (cv u).argLift) :=
    Classical.epsilon_spec ⟨θ0, good⟩
  set θ := Classical.epsilon (cv u).argLift with hθ
  -- two arguments of one path differ by a constant
  have cst : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, θ s - θ0 s = θ t - θ0 t := by
    have int : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ n : ℤ, (θ t - θ0 t) / fullTurn = n := by
      intro t ht
      have a := (spec.2 t ht).2.2
      have b := (good.2 t ht).2.2
      have e : cis (θ t) = cis (θ0 t) := a.trans b.symm
      unfold cis at e
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp at this
      rw [this]
      unfold fullTurn
      field_simp
      ring
    set g : ℝ → ℝ := fun t => (θ t - θ0 t) / fullTurn with hg
    have gc : ContinuousOn g (Ioo 0 1) := (spec.1.sub good.1).div_const _
    have key : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, g s = g t := by
      intro s hs' t ht
      by_contra c
      have P : IsPreconnected (g '' Ioo 0 1) := isPreconnected_Ioo.image _ gc
      have Z : g '' Ioo 0 1 ⊆ range ((↑) : ℤ → ℝ) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, hn⟩ := int x hx
        exact ⟨n, hn.symm⟩
      have sub : (g '' Ioo 0 1).Countable := (countable_range _).mono Z
      have m1' := mem_image_of_mem g hs'
      have m2' := mem_image_of_mem g ht
      rcases lt_or_gt_of_ne c with c' | c'
      · have I := P.Icc_subset m1' m2'
        exact absurd (Cardinal.Real.Icc_countable_iff.1 (sub.mono I)) (not_le.2 c')
      · have I := P.Icc_subset m2' m1'
        exact absurd (Cardinal.Real.Icc_countable_iff.1 (sub.mono I)) (not_le.2 c')
    intro s hs' t ht
    have := key s hs' t ht
    exact (div_left_inj' fullTurn_pos'.ne').1 this
  have tm : ∀ x : ℝ, ψ (logistic x) ∈ Ioo (0 : ℝ) 1 := fun x => by
    have m := logistic_mem x
    refine ⟨?_, ?_⟩
    · have := hs m0 (lg x) m.1
      rwa [h0] at this
    · have := hs (lg x) m1 m.2
      rwa [h1] at this
  have at0 : ∀ x : ℝ, θ0 (ψ (logistic x)) = (u x).im := fun x => by
    rw [hθ0]
    show (u (logit (χ (ψ (logistic x))))).im = (u x).im
    rw [χψ _ (lg x), logit_logistic]
  have vA : (cv u).run (ψ (logistic p)) = A.finish := by
    rw [run _ (lg p), proj_mem _ (logistic_mem p), logit_logistic, finish_A W.U h]
  have vD : (cv u).run (ψ (logistic q)) = D.start := by
    rw [run _ (lg q), proj_mem _ (logistic_mem q), logit_logistic, start_D W.U h]
  unfold mturns
  simp only [← hθ]
  rw [vA, vD]
  have d : θ (ψ (logistic q)) - θ (ψ (logistic p)) = (u q).im - (u p).im := by
    have := cst _ (tm q) _ (tm p)
    rw [at0, at0] at this
    linarith
  rw [d]

/-! ### A pair which keeps the stubs, and its lines -/

structure Real' (A D : Curve) (j : ℤ) (x : Curve × Curve) (u v : ℝ → ℂ) (p q : ℝ) : Prop where
  W : SW u v
  S : Stubs u v p q
  E : Ends A D u p q
  X : x.1 = cv u
  Y : x.2 = cv v
  J : ⌊((u q).im - (u p).im - (value D.start).arg + (value A.finish).arg) / fullTurn⌋ = j

theorem trace_sub_inner (A : Curve) : A.trace ⊆ innerF A := fun _ hz hc =>
  (connectedComponentIn_subset _ _ hc) hz

theorem trace_sub_outer (A : Curve) : A.trace ⊆ outerF A := fun _ hz hc =>
  (connectedComponentIn_subset _ _ hc) hz

theorem stub_disj {A D : Curve} (h : Disjoint (innerF A) (outerF D)) : Disjoint A.trace D.trace :=
  h.mono (trace_sub_inner A) (trace_sub_outer D)

theorem real_of_keeps {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D))
    {x : Curve × Curve} (h : keeps A D j x) :
    D.rev.rev = D ∧ ∃ u v p q, Real' A D j x u v p q := by
  obtain ⟨hA, hD, vA, vD, oA, oD, hj, ho⟩ := h
  obtain ⟨W, eX, eY⟩ := sw_of_ordered ho
  set u := (held x.1).pos with hu
  set v := (rel (held x.1) x.2).pos with hv
  obtain ⟨ψ, hψc, ψs, ψ0, ψ1, hψ⟩ := clock W.U
  have dis := stub_disj hdis
  have rr : D.rev.rev = D := by
    have cD : ContinuousOn D.run (Icc 0 1) := (N17_2Window.continuous_run D).continuousOn
    have e1 : D.rev = Curve.ofFun fun s => D.run (1 - s) := by
      conv_lhs => rw [← N62_7Fin.ofFun_run D]
      exact N77_4Stubs.rev_ofFun cD
    have c2 : ContinuousOn (fun s => D.run (1 - s)) (Icc 0 1) :=
      ((N17_2Window.continuous_run D).comp (by fun_prop)).continuousOn
    rw [e1, N77_4Stubs.rev_ofFun c2]
    conv_rhs => rw [← N62_7Fin.ofFun_run D]
    refine congrArg Curve.ofFun (funext fun s => ?_)
    rw [sub_sub_cancel]
  obtain ⟨t, ht, t', ht', hlt, eA, eD, fA, fD, f1, f2, -, -⟩ :=
    N77_4Stubs.stubs_times hA hD rr vA vD dis
  obtain ⟨a, am, ea⟩ := hψ.surj ht
  obtain ⟨b, bm, eb⟩ := hψ.surj ht'
  -- the ends of the stubs are neither end of the path
  have nz : A.finish ≠ pt 0 := fun c => by
    refine oA ?_
    rw [c, eY]
    obtain ⟨φ, -, -, φ0, -, hφ⟩ := clock W.V
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨φ 0, hφ.maps m0, ?_⟩
    rw [show (cv v).run (φ 0) = proj v 0 from hφ.run 0 m0, proj_zero]
  have np : D.start ≠ pole := fun c => by
    refine oD ?_
    rw [c, eY]
    obtain ⟨φ, -, -, -, φ1, hφ⟩ := clock W.V
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨φ 1, hφ.maps m1, ?_⟩
    rw [show (cv v).run (φ 1) = proj v 1 from hφ.run 1 m1, proj_one]
  have rA : A.finish = proj u a := by
    rw [fA, eX, ← ea]
    exact hψ.run a am
  have rD : D.start = proj u b := by
    rw [fD, eX, ← eb]
    exact hψ.run b bm
  have ab : a < b := by
    by_contra c
    have := hψ.mono bm am (not_lt.1 c)
    rw [ea, eb] at this
    exact absurd hlt (not_lt.2 this)
  have a0 : 0 < a := by
    refine lt_of_le_of_ne am.1 fun c => nz ?_
    rw [rA, ← c, proj_zero]
  have b1 : b < 1 := by
    refine lt_of_le_of_ne bm.2 fun c => np ?_
    rw [rD, c, proj_one]
  have ao : a ∈ Ioo (0 : ℝ) 1 := ⟨a0, ab.trans_le bm.2⟩
  have bo : b ∈ Ioo (0 : ℝ) 1 := ⟨a0.trans ab, b1⟩
  set p := logit a with hp
  set q := logit b with hq
  have la : logistic p = a := logistic_logit ao
  have lb : logistic q = b := logistic_logit bo
  have pq : p < q := strictMono_logistic.lt_iff_lt.1 (by rw [la, lb]; exact ab)
  have E : Ends A D u p q := by
    constructor
    · rw [la, eA, eX, ← ea]
      exact part_init W.U hψ ψs ψ0 ao
    · rw [lb, eD, eX, ← eb]
      exact part_fin hψ ψs bo
  have S : Stubs u v p q :=
    stubs_of W.U W.V pq E dis (eX ▸ vA) (eX ▸ vD) (eY ▸ oA) (eY ▸ oD)
  refine ⟨rr, u, v, p, q, W, S, E, eX, eY, ?_⟩
  rw [← mturns_eq W S E hψ ψs ψ0 ψ1, la, lb, ea, eb, ← eX, ← f1, ← f2]
  exact hj

/-- The lines of a realization give back the whole statement: the held lifts are one translate of
them, up to a change of clock. -/
theorem keeps_of_real {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D))
    (rr : D.rev.rev = D) {x : Curve × Curve} {u v : ℝ → ℂ} {p q : ℝ}
    (R : Real' A D j x u v p q) : keeps A D j x := by
  obtain ⟨W, S, E, eX, eY, J⟩ := R
  obtain ⟨ψ, -, ψs, ψ0, ψ1, hψ⟩ := clock W.U
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pre : A = x.1.part 0 (ψ (logistic p)) := by
    rw [eX, part_init W.U hψ ψs ψ0 (logistic_mem p)]
    exact E.a
  have suf : D = x.1.part (ψ (logistic q)) 1 := by
    rw [eX, part_fin hψ ψs (logistic_mem q)]
    exact E.d
  have hA : A.Prefix x.1 := ⟨ψ (logistic p), hψ.maps (lg p), pre.symm⟩
  have hD : D.rev.Prefix x.1.rev := by
    have d0 : 0 < 1 - logistic q := by linarith [(logistic_mem q).2]
    have so : 1 - logistic q ∈ Ioo (0 : ℝ) 1 := ⟨d0, by linarith [(logistic_mem q).1]⟩
    set F : ℝ → Sph := fun r => proj u (1 - r) with hF
    have cF : ContinuousOn F (Icc 0 1) := (cont_proj W.U).comp (by fun_prop)
      fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have erev : x.1.rev = Curve.ofFun F := by
      rw [eX]
      exact N77_4Stubs.rev_ofFun (cont_proj W.U)
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cF
    have Fn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a := by
      intro a b ha hab hb
      by_contra c
      push Not at c
      -- the clock of the line is injective, so the line pauses nowhere
      have key : ∀ s ∈ Icc (1 - b) (1 - a), proj u s = proj u (1 - a) := fun s hs => by
        have := c (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simpa only [hF, sub_sub_cancel] using this
      have hsub : Ioo (1 - b) (1 - a) ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
        ⟨by linarith [hw.1], by linarith [hw.2]⟩
      set f : ℝ → ℂ := fun w => u (logit w) with hf
      have hinj : InjOn f (Ioo (1 - b) (1 - a)) := fun y hy z hz h => by
        have := W.U.inj h
        rw [← logistic_logit (hsub hy), ← logistic_logit (hsub hz), this]
      have hcount : (f '' Ioo (1 - b) (1 - a)).Countable := by
        obtain ⟨m, hm⟩ := exists_between (show 1 - b < 1 - a by linarith)
        refine (countable_range fun n : ℤ => f m + turn n).mono ?_
        rintro _ ⟨w, hw, rfl⟩
        have h1 : proj u w = proj u m := by
          rw [key w (Ioo_subset_Icc_self hw), key m (Ioo_subset_Icc_self hm)]
        rw [proj_mem _ (hsub hw), proj_mem _ (hsub hm)] at h1
        obtain ⟨n, hn⟩ := pt_exp_eq h1
        exact ⟨n, hn.symm⟩
      have : (Ioo (1 - b) (1 - a)).Countable :=
        (mapsTo_image f _).countable_of_injOn hinj hcount
      exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 (by linarith))
    have φs : StrictMonoOn φ (Icc 0 1) := hφ.strict Fn
    have φ0 : φ 0 = 0 := by
      have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      obtain ⟨a, ha, e⟩ := hφ.surj m0
      exact le_antisymm ((hφ.mono m0 ha ha.1).trans e.le) (hφ.maps m0).1
    have soI := Ioo_subset_Icc_self so
    refine ⟨φ (1 - logistic q), hφ.maps soI, ?_⟩
    have pos : 0 < φ (1 - logistic q) := by
      have := φs ⟨le_rfl, zero_le_one⟩ soI d0
      rwa [φ0] at this
    have mem : ∀ r ∈ Icc (0 : ℝ) 1, (1 - logistic q) * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨mul_nonneg soI.1 hr.1, mul_le_one₀ soI.2 hr.1 hr.2⟩
    have eP : (Curve.ofFun F).part 0 (φ (1 - logistic q)) =
        Curve.ofFun fun r => F ((1 - logistic q) * r) := by
      set a := 1 - logistic q with ha
      set σ : ℝ → ℝ := fun r => φ (a * r) / φ a with hσ
      have le : ∀ r ∈ Icc (0 : ℝ) 1, a * r ≤ a := fun r hr => by nlinarith [hr.2, soI.1]
      have σc : Clk σ := by
        refine ⟨fun y hy z hz hyz => div_le_div_of_nonneg_right (hφ.mono (mem y hy) (mem z hz)
          (mul_le_mul_of_nonneg_left hyz soI.1)) pos.le,
          fun r hr => ⟨div_nonneg (hφ.maps (mem r hr)).1 pos.le,
            (div_le_one pos).2 (hφ.mono (mem r hr) soI (le r hr))⟩, fun y hy => ?_⟩
        have ym : φ a * y ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg pos.le hy.1, mul_le_one₀ (hφ.maps soI).2 hy.1 hy.2⟩
        obtain ⟨s, sm, e⟩ := hφ.surj ym
        have sa : s ≤ a := by
          by_contra c
          have := φs soI sm (not_le.1 c)
          rw [e] at this
          nlinarith [hy.2]
        refine ⟨s / a, ⟨div_nonneg sm.1 soI.1, (div_le_one d0).2 sa⟩, ?_⟩
        simp only [hσ]
        rw [mul_div_cancel₀ s d0.ne', e, mul_div_cancel_left₀ y pos.ne']
      have cg : ContinuousOn (fun r => (Curve.ofFun F).run (φ a * r)) (Icc 0 1) :=
        ((N17_2Window.continuous_run (Curve.ofFun F)).comp (by fun_prop)).continuousOn
      have e : (Curve.ofFun F).part 0 (φ a) = Curve.ofFun fun r => (Curve.ofFun F).run (φ a * r) := by
        unfold Curve.part
        refine congrArg Curve.ofFun (funext fun r => ?_)
        rw [zero_add, sub_zero]
      rw [e]
      refine (N62_7Fin.ofFun_reparam (g := fun r => (Curve.ofFun F).run (φ a * r)) cg σc
        fun r hr => ?_).symm
      show (Curve.ofFun F).run (φ a * (φ (a * r) / φ a)) = F (a * r)
      rw [mul_div_cancel₀ _ pos.ne']
      exact hφ.run _ (mem r hr)
    have eDr : D.rev = Curve.ofFun fun r => F ((1 - logistic q) * r) := by
      rw [E.d, N77_4Stubs.rev_ofFun (cont_fin W.U (lg q))]
      refine congrArg Curve.ofFun (funext fun r => ?_)
      show proj u (logistic q + (1 - logistic q) * (1 - r)) = proj u (1 - (1 - logistic q) * r)
      refine congrArg _ ?_
      ring
    rw [erev, eP, eDr]
  have fA := finish_A W.U E
  have fD := start_D W.U E
  have vis : ∀ (z : ℝ), (∀ j : ℤ, j ≠ 0 → u z - turn j ∉ range u) →
      x.1.visits (pt (cexp (u z))) = 1 := by
    intro z hz
    refine encard_eq_one.2 ⟨ψ (logistic z), Subset.antisymm ?_ ?_⟩
    · rintro s ⟨hs, e⟩
      obtain ⟨r, hr, rfl⟩ := hψ.surj hs
      rw [eX, show (cv u).run (ψ r) = proj u r from hψ.run r hr] at e
      rcases icc_cases hr with h | h | h
      · rw [h, proj_zero] at e
        exact absurd (OnePoint.coe_injective e).symm (Complex.exp_ne_zero _)
      · rw [h, proj_one] at e
        exact absurd e.symm (OnePoint.coe_ne_infty _)
      · rw [proj_mem _ h] at e
        obtain ⟨k, hk⟩ := pt_exp_eq e
        have k0 : k = 0 := by
          by_contra c
          exact hz (-k) (neg_ne_zero.2 c) ⟨logit r, by rw [hk, turn_neg', sub_neg_eq_add]⟩
        rw [k0, turn_zero, add_zero] at hk
        have := W.U.inj hk
        rw [mem_singleton_iff, ← this, logistic_logit h]
    · rintro s rfl
      refine ⟨hψ.maps (lg z), ?_⟩
      rw [eX, show (cv u).run (ψ (logistic z)) = proj u (logistic z) from hψ.run _ (lg z),
        proj_mem _ (logistic_mem z), logit_logistic]
  have vA : x.1.visits A.finish = 1 := by rw [fA]; exact vis p S.vp
  have vD : x.1.visits D.start = 1 := by rw [fD]; exact vis q S.vq
  have out : ∀ z : ℝ, (∀ j : ℤ, u z - turn j ∉ range v) → (pt (cexp (u z)) : Sph) ∉ x.2.trace := by
    intro z hz c
    rw [eY] at c
    obtain ⟨k, hk⟩ := (trace_exp W.V _).1 c
    exact hz k hk
  have oA : A.finish ∉ x.2.trace := by rw [fA]; exact out p S.op
  have oD : D.start ∉ x.2.trace := by rw [fD]; exact out q S.oq
  refine ⟨hA, hD, vA, vD, oA, oD, ?_, ?_⟩
  · have dis := stub_disj hdis
    obtain ⟨t, ht, t', ht', -, -, -, -, -, f1, f2, u1, u2⟩ :=
      N77_4Stubs.stubs_times hA hD rr vA vD dis
    have at1 : x.1.run (ψ (logistic p)) = A.finish := by
      rw [eX, show (cv u).run (ψ (logistic p)) = proj u (logistic p) from hψ.run _ (lg p),
        proj_mem _ (logistic_mem p), logit_logistic, fA]
    have at2 : x.1.run (ψ (logistic q)) = D.start := by
      rw [eX, show (cv u).run (ψ (logistic q)) = proj u (logistic q) from hψ.run _ (lg q),
        proj_mem _ (logistic_mem q), logit_logistic, fD]
    rw [f1, f2, ← u1 _ (hψ.maps (lg p)) at1, ← u2 _ (hψ.maps (lg q)) at2, eX,
      mturns_eq W S E hψ ψs ψ0 ψ1]
    exact J
  -- the lifts chosen by the statement
  have shift_lift : ∀ k : ℤ, lifts (linePass (ut u k)) x.1 := fun k => by
    rw [eX, ← cv_ut u k]
    exact lifts_line (proper_ut W.U k)
  have ex : ∃ a : Passage, lifts a x.1 ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn := by
    set z := u (sInf {s | 0 ≤ (u s).re}) with hz
    set k : ℤ := -⌊z.im / fullTurn⌋ with hk
    refine ⟨linePass (ut u k), shift_lift k, ?_⟩
    have re : {s | 0 ≤ ((linePass (ut u k)).pos s).re} = {s | 0 ≤ (u s).re} := by
      ext s
      show 0 ≤ (u s + turn k).re ↔ 0 ≤ (u s).re
      rw [Complex.add_re, turn_re, add_zero]
    rw [re]
    show (z + turn k).im ∈ Ico 0 fullTurn
    rw [Complex.add_im, turn_im, hk]
    have P := fullTurn_pos'
    have l1 := Int.floor_le (z.im / fullTurn)
    have l2 := Int.lt_floor_add_one (z.im / fullTurn)
    rw [le_div_iff₀ P] at l1
    rw [div_lt_iff₀ P] at l2
    push_cast
    constructor <;> nlinarith
  have H : lifts (held x.1) x.1 ∧ _ := Classical.epsilon_spec ex
  set a0 := held x.1 with ha0
  obtain ⟨k, χ, hχ⟩ := lifts_unique (shift_lift 0) H.1
  have a0e : a0.pos = fun t => ut u k (χ t) := by
    funext t
    rw [hχ t, deck_eq]
    show ut u 0 (χ t) + turn k = u (χ t) + turn k
    rw [ut_zero]
  have pa0 := (of_lifts H.1).1
  set v1 : ℝ → ℂ := fun t => ut v k (χ t) with hv1
  have pv1 : ProperLine v1 := by
    have hk := proper_ut W.V k
    have up : Tendsto χ atTop atTop := χ.tendsto_atTop
    have dn : Tendsto χ atBot atBot := χ.tendsto_atBot
    exact ⟨hk.cont.comp χ.continuous, hk.inj.comp χ.injective, hk.lo.comp dn, hk.hi.comp up⟩
  have r1 : range a0.pos = range (ut u k) := by
    rw [a0e]
    exact χ.surjective.range_comp (ut u k)
  have r2 : range v1 = range (ut v k) := χ.surjective.range_comp (ut v k)
  have rg : ∀ (f g : ℝ → ℂ), range f = range g → ∀ i, range (ut f i) = range (ut g i) := by
    intro f g h i
    ext z
    rw [mem_ut, mem_ut, h]
  have abv : ∀ f f' g g' : ℝ → ℂ, range f = range f' → range g = range g' → Above f' g' →
      Above f g := by
    intro f f' g g' h1 h2 h
    have e : upSet f = upSet f' := by
      unfold upSet
      rw [h1]
    show range g ⊆ closure (upSet f)
    rw [h2, e]
    exact h
  have nsh : ∀ f f' g g' : ℝ → ℂ, ProperLine f → ProperLine f' → range f = range f' →
      range g = range g' → ¬Shares f' g' → ¬Shares f g := by
    rintro f f' g g' pf pf' h1 h2 n ⟨s, t, hst, h⟩
    obtain ⟨c, d, hcd, e⟩ := arc_of_sub pf' pf hst (h1 ▸ image_subset_range _ _)
    exact n ⟨c, d, hcd, by rw [e, ← h2]; exact h⟩
  have W1 : SW a0.pos v1 := by
    have Wk : SW (ut u k) (ut v k) := by
      refine ⟨proper_ut W.U k, proper_ut W.V k, W.uvj k, ?_, ?_, ?_⟩
      · rw [ut_ut]
        have := W.vuj (k + 1)
        rwa [add_sub_cancel_right] at this
      · rintro ⟨s, t, hst, h⟩
        refine W.n1 ⟨s, t, hst, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have := mem_ut.1 (h ⟨y, hy, rfl⟩)
        simpa only [ut, add_sub_cancel_right] using this
      · rintro ⟨s, t, hst, h⟩
        refine W.n2 ⟨s, t, hst, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [ut_ut] at h
        have := mem_ut.1 (h ⟨y, hy, rfl⟩)
        have e : ut u (k + 1) y - turn k = ut u 1 y := by
          simp only [ut, turn_add]; ring
        rwa [e] at this
    refine ⟨pa0, pv1, abv _ _ _ _ r1 r2 Wk.uv, abv _ _ _ _ r2 (rg _ _ r1 1) Wk.vu,
      nsh _ _ _ _ pa0 (proper_ut W.U k) r1 r2 Wk.n1,
      nsh _ _ _ _ (proper_ut pa0 1) (proper_ut (proper_ut W.U k) 1) (rg _ _ r1 1) r2 Wk.n2⟩
  have cv1 : cv v1 = x.2 := by
    rw [eY, ← cv_ut v k]
    unfold cv
    have hk := proper_ut W.V k
    have l1 : (linePass (ut v k)).line := linePass_line hk
    set τ : ℝ → ℝ := fun r => logistic (χ (logit r)) with hτ
    set σ : ℝ → ℝ := fun r => if r ≤ 0 then 0 else if 1 ≤ r then 1 else τ r with hσ
    have inner : ∀ r ∈ Ioo (0 : ℝ) 1, σ r = τ r := fun r hr => by
      simp only [hσ, if_neg (not_le.2 hr.1), if_neg (not_le.2 hr.2)]
    have s0 : σ 0 = 0 := by simp only [hσ, if_pos le_rfl]
    have s1 : σ 1 = 1 := by
      simp only [hσ, if_neg (not_le.2 (zero_lt_one' ℝ)), if_pos le_rfl]
    have σc : Clk σ := by
      have m : MapsTo σ (Icc 0 1) (Icc 0 1) := fun r hr => by
        rcases icc_cases hr with h | h | h
        · rw [h, s0]; exact ⟨le_rfl, zero_le_one⟩
        · rw [h, s1]; exact ⟨zero_le_one, le_rfl⟩
        · rw [inner r h]; exact lg _
      have mono : MonotoneOn σ (Icc 0 1) := by
        intro y hy z hz hyz
        rcases icc_cases hy with h | h | h
        · rw [h, s0]; exact (m hz).1
        · rcases eq_or_lt_of_le hyz with e | e
          · rw [e]
          · exact absurd (h ▸ e) (not_lt.2 hz.2)
        rcases icc_cases hz with h' | h' | h'
        · exact absurd (h' ▸ hyz) (not_le.2 h.1)
        · rw [h', s1]; exact (m hy).2
        rw [inner y h, inner z h']
        refine strictMono_logistic.monotone (χ.monotone ?_)
        rcases eq_or_lt_of_le hyz with e | e
        · rw [e]
        · refine (strictMono_logistic.lt_iff_lt.1 ?_).le
          rw [logistic_logit h, logistic_logit h']
          exact e
      refine ⟨mono, m, fun y hy => ?_⟩
      rcases icc_cases hy with h | h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h ▸ s0⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h ▸ s1⟩
      · set r := logistic (χ.symm (logit y)) with hr
        refine ⟨r, lg _, ?_⟩
        rw [inner r (logistic_mem _)]
        show logistic (χ (logit r)) = y
        rw [hr, logit_logistic, OrderIso.apply_symm_apply, logistic_logit h]
    refine N62_7Fin.ofFun_reparam (cont_proj hk) σc fun r hr => ?_
    rcases icc_cases hr with h | h | h
    · rw [h, s0, proj_zero, proj_zero]
    · rw [h, s1, proj_one, proj_one]
    · rw [inner r h, proj_mem _ (logistic_mem _), logit_logistic, proj_mem _ h]
  have ex2 : ∃ b : Passage, lifts b x.2 ∧ ordered a0 b (a0.packedLine.map expPacked, x.2) := by
    have o := ordered_of_sw W1
    have ea : a0.packedLine.map expPacked = cv a0.pos := by
      rw [map_expPacked H.1.1]; rfl
    refine ⟨linePass v1, ?_, ⟨H.1.1, ea.symm ▸ rfl⟩, ?_, ?_⟩
    · rw [← cv1]; exact lifts_line pv1
    · rw [← cv1]; exact o.2.1
    · have same : ∀ i, logPartition (shiftP a0 i) (shiftP (linePass v1) i) (shiftP a0 (i + 1)) ∧
          lower (shiftP a0 i) (shiftP (linePass v1) i) ∧
          lower (shiftP (linePass v1) i) (shiftP a0 (i + 1)) ∧
          ¬(shiftP a0 i).sharedAny (shiftP (linePass v1) i) ∧
          ¬(shiftP (linePass v1) i).sharedAny (shiftP a0 (i + 1)) := by
        intro i
        have ea' : (shiftP a0 i).pos = ut a0.pos i := shift_pos _ _
        have eb' : (shiftP (linePass v1) i).pos = ut v1 i := shift_pos _ _
        have ec' : (shiftP a0 (i + 1)).pos = ut a0.pos (i + 1) := shift_pos _ _
        have pa : ProperLine (shiftP a0 i).pos := ea' ▸ proper_ut pa0 i
        have pb : ProperLine (shiftP (linePass v1) i).pos := eb' ▸ proper_ut pv1 i
        have pc : ProperLine (shiftP a0 (i + 1)).pos := ec' ▸ proper_ut pa0 (i + 1)
        have ab : Above (shiftP a0 i).pos (shiftP (linePass v1) i).pos := by
          rw [ea', eb']; exact W1.uvj i
        have bc : Above (shiftP (linePass v1) i).pos (shiftP a0 (i + 1)).pos := by
          rw [eb', ec']
          have := W1.vuj (i + 1)
          rwa [add_sub_cancel_right] at this
        have nab : ¬Shares (shiftP a0 i).pos (shiftP (linePass v1) i).pos := by
          rw [ea', eb']
          rintro ⟨s, t, hst, h⟩
          refine W1.n1 ⟨s, t, hst, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have := mem_ut.1 (h ⟨y, hy, rfl⟩)
          simpa only [ut, add_sub_cancel_right] using this
        have ncb : ¬Shares (shiftP a0 (i + 1)).pos (shiftP (linePass v1) i).pos := by
          rw [ec', eb']
          rintro ⟨s, t, hst, h⟩
          refine W1.n2 ⟨s, t, hst, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          have := mem_ut.1 (h ⟨y, hy, rfl⟩)
          have e : ut a0.pos (i + 1) y - turn i = ut a0.pos 1 y := by
            simp only [ut, turn_add]; ring
          rwa [e] at this
        have hcu : (shiftP a0 (i + 1)).pos = deck 1 ∘ (shiftP a0 i).pos := by
          rw [ec', pos_ut, ea', ut_ut]
        refine ⟨N29_5Fin.logPartition_of pa pb hcu (N29_5Fin.below_of_up pa pb ab)
          (N29_5Fin.below_of_up pb pc bc) (noShare_of nab) (noShare_of ncb),
          plower_of_above pa pb ab, plower_of_above pb pc bc,
          fun h => nab (shares_of_sharedAny pa pb h),
          fun h => ncb (shares_flip pb pc (shares_of_sharedAny pb pc h))⟩
      intro i
      obtain ⟨l, m1', m2', n1, n2⟩ := same i
      exact ⟨m1', m2', n1, n2, l⟩
  have H2 : lifts (rel a0 x.2) x.2 ∧ ordered a0 (rel a0 x.2) (a0.packedLine.map expPacked, x.2) :=
    Classical.epsilon_spec ex2
  have o := H2.2
  have ea : a0.packedLine.map expPacked = x.1 := H.1.2
  rw [ea] at o
  exact o

end IGBlueprint.Lib.N77_4S
