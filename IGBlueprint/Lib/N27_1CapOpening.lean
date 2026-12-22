import IGBlueprint.Lib.N27_1RayRead
import IGBlueprint.Lib.N27_1CapHPhi
import IGBlueprint.Lib.N27_1OpeningCongr
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.PlaneAlignment

/-! Node 27.1 (board draft, igc-c2): **cap openings chosen from a countable family of templates
are measurable in the stop data.**

A cap opening at stop data `x = (s, a)` uses the lifted circle word of the stopped ray at `s` and
a template `(z, R, x)` chosen by a measurable index `ι x ∈ ℕ` (`opening`). The ray is read through
Lib's continuous version `N20_0.planeContinuous`, which is the ray itself on continuous rays
(`opening_a`).

* `measurable_w`, `measurable_z`: the tip angle `−U s` and the template point;
* `measurable_f`, `measurable_inv`: the opening map at each point, and its inverse jointly;
* `measurable_windowTerm`: the window term at each point of the closed outer cap, for small
  templates (`0 < R`, `8R < z.im`, outer cap inside `closedBall 0 (3R)`), where it is the explicit
  lift formula `windowTerm_eq`;
* `continuousOn_windowTerm`: for small templates, the window term is continuous on the closed outer
  cap. Together these give the measurability premises of `CapHPhi.hφ_capSeq` and the window-term
  part of `CapHPhi.FieldRule`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapOpening

/-- A cap template: the opening's point, radius and auxiliary coordinate. -/
structure Template where
  z : ℂ
  R : ℝ
  x : ℝ

/-- The cap opening at stop data `x = (s, a)` for a template. -/
def opening (ρ : ℝ) (T : Template) (x : ℝ × PlaneRay) : Opening :=
  ⟨(N20_0.planeContinuous x.2).lifted ρ x.1, T.z, T.R, T.x⟩

theorem opening_a {ρ : ℝ} {T : Template} {x : ℝ × PlaneRay} (hx : x.2 ∈ N20_0.planeCont) :
    (opening ρ T x).a = x.2.lifted ρ x.1 := by
  show (N20_0.planeContinuous x.2).lifted ρ x.1 = x.2.lifted ρ x.1
  rw [show N20_0.planeContinuous x.2 = x.2 from if_pos hx]

/-- A small template for a nest. -/
def Small (N : Nest) (T : Template) : Prop :=
  0 < T.R ∧ 8 * T.R < T.z.im ∧ closure (points N.outer.inside) ⊆ closedBall 0 (3 * T.R)

variable (ρ : ℝ) {ι : ℝ × PlaneRay → ℕ} (T : ℕ → Template)

theorem measurable_w : Measurable fun x => (opening ρ (T (ι x)) x).a.w := by
  show Measurable fun x : ℝ × PlaneRay => -(N20_0.planeContinuous x.2).U x.1
  exact (N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.fun_comp measurable_snd)
    (fun x => N20_0.planeContinuous_cont _) measurable_fst).1.neg

variable {ρ T}

theorem measurable_z (hι : Measurable ι) : Measurable fun x => (opening ρ (T (ι x)) x).z :=
  (measurable_from_nat (f := fun i => (T i).z)).fun_comp hι

theorem measurable_cis_w : Measurable fun x => cis (opening ρ (T (ι x)) x).a.w := by
  have hcis : Continuous cis := by
    show Continuous fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)
    fun_prop
  exact hcis.measurable.fun_comp (measurable_w ρ T)

theorem measurable_f (hι : Measurable ι) (w : ℂ) :
    Measurable fun x => (opening ρ (T (ι x)) x).f w := by
  have hz := measurable_z (ρ := ρ) (T := T) hι
  have hs : Measurable fun x => star (opening ρ (T (ι x)) x).z :=
    continuous_star.measurable.fun_comp hz
  have hc := measurable_cis_w (ρ := ρ) (T := T) (ι := ι)
  unfold Opening.f Opening.poleImage
  exact (((hc.mul hs).div hz).mul (measurable_const.sub hz)).div (measurable_const.sub hs)

theorem measurable_inv (hι : Measurable ι) :
    Measurable fun q : (ℝ × PlaneRay) × ℂ => (opening ρ (T (ι q.1)) q.1).inv q.2 := by
  have hfst : Measurable (Prod.fst : (ℝ × PlaneRay) × ℂ → ℝ × PlaneRay) := measurable_fst
  have hz := (measurable_z (ρ := ρ) (T := T) hι).fun_comp hfst
  have hs : Measurable fun q : (ℝ × PlaneRay) × ℂ => star (opening ρ (T (ι q.1)) q.1).z :=
    continuous_star.measurable.fun_comp hz
  have hc := (measurable_cis_w (ρ := ρ) (T := T) (ι := ι)).fun_comp hfst
  have hP : Measurable fun q : (ℝ × PlaneRay) × ℂ => (opening ρ (T (ι q.1)) q.1).poleImage := by
    unfold Opening.poleImage
    exact (hc.mul hs).div hz
  unfold Opening.inv
  exact ((measurable_snd.mul hs).sub (hP.mul hz)).div (measurable_snd.sub hP)

theorem total_opening (x : ℝ × PlaneRay) : (opening ρ (T (ι x)) x).a.total = ρ := by
  show ((N20_0.planeContinuous x.2).lifted ρ x.1).total = ρ
  unfold PlaneRay.lifted
  rw [PlaneTurn.total_reciprocal]

/-- The strength of a cap opening does not depend on the stop data. -/
theorem measurable_strength (q : ℝ) :
    Measurable fun x => (opening ρ (T (ι x)) x).a.strength q := by
  unfold CircleWord.strength
  simp only [total_opening]
  exact measurable_const

/-- **The window term is measurable** at each point of the closed outer cap, for small
templates. -/
theorem measurable_windowTerm (hι : Measurable ι) {N : Nest} (hN : N.valid)
    (hsmall : ∀ i, Small N (T i)) (q b : ℝ) {w : ℂ} (hw : w ∈ closure (points N.outer.inside)) :
    Measurable fun x => (opening ρ (T (ι x)) x).windowTerm N q b w := by
  rw [funext fun x => windowTerm_eq (opening ρ (T (ι x)) x) N hN (hsmall (ι x)).1
    (hsmall (ι x)).2.1 (hsmall (ι x)).2.2 q b hw]
  have hz := measurable_z (ρ := ρ) (T := T) hι
  have hs : Measurable fun x => star (opening ρ (T (ι x)) x).z :=
    continuous_star.measurable.fun_comp hz
  have hwm := measurable_w ρ T (ι := ι)
  have hF : Measurable fun x => OpeningLift.liftF (opening ρ (T (ι x)) x) w := by
    unfold OpeningLift.liftF
    exact hwm.add (Complex.measurable_arg.fun_comp
      ((measurable_const.sub (measurable_const.div hz)).div
        (measurable_const.sub (measurable_const.div hs))))
  have hDF : Measurable fun x => OpeningLift.liftDF (opening ρ (T (ι x)) x) w := by
    unfold OpeningLift.liftDF
    exact (hwm.add measurable_const).add (Complex.measurable_arg.fun_comp
      (measurable_const.div ((measurable_const.sub (measurable_const.div hs)).pow_const 2)))
  have hlog : Measurable fun x => Real.log ‖(opening ρ (T (ι x)) x).f w‖ :=
    Real.measurable_log.fun_comp (measurable_norm.fun_comp (measurable_f hι w))
  exact (((measurable_strength q).mul hF).add (measurable_const.mul hlog)).sub
    (measurable_const.mul hDF)

/-- The window term is measurable at each point of the middle cap. -/
theorem measurable_windowTerm_middle (hι : Measurable ι) {N : Nest} (hN : N.valid)
    (hsmall : ∀ i, Small N (T i)) (q b : ℝ) :
    ∀ w ∈ points N.middle.inside,
      Measurable fun x => (opening ρ (T (ι x)) x).windowTerm N q b w := fun _ hw =>
  measurable_windowTerm hι hN hsmall q b
    (subset_closure (points_subset_of_within hN.2.2.2.2 hw))

/-- **The window term is continuous** on the closed outer cap, for a small template. -/
theorem continuousOn_windowTerm {N : Nest} (hN : N.valid) {o : Opening} (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (q b : ℝ) : ContinuousOn (o.windowTerm N q b) (closure (points N.outer.inside)) := by
  have hz0 : 0 < o.z.im := by linarith
  have hF := (OpeningLift.exists_lift_f o hR hz hK).1
  have hD := (OpeningLift.exists_lift_df o hR hz hK).1
  have hlog : ContinuousOn (fun w => Real.log ‖o.f w‖) (closure (points N.outer.inside)) := by
    intro w hw
    obtain ⟨ha, hb⟩ := OpeningLift.norm_div_lt o hR hz (by simpa using hK hw)
    have hws := OpeningLift.ne_star_of_small o hz0 hb
    have hne : o.f w ≠ 0 := by
      rw [OpeningLift.f_eq_ratio o hz0 hws]
      refine mul_ne_zero (Complex.exp_ne_zero _) fun h => ?_
      have := re_ratio_pos ha hb
      rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    exact ((OpeningLift.hasDerivAt_f o hws).continuousAt.norm.log
      (norm_ne_zero_iff.2 hne)).continuousWithinAt
  have heq : EqOn (o.windowTerm N q b) _ (closure (points N.outer.inside)) := fun w hw =>
    windowTerm_eq o N hN hR hz hK q b hw
  refine ContinuousOn.congr ?_ heq
  exact ((continuousOn_const.mul hF).add (continuousOn_const.mul hlog)).sub
    (continuousOn_const.mul hD)

/-- The window term of a small template is continuous on the middle cap. -/
theorem continuousOn_windowTerm_middle {N : Nest} (hN : N.valid) {o : Opening} (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (q b : ℝ) : ContinuousOn (o.windowTerm N q b) (points N.middle.inside) :=
  (continuousOn_windowTerm hN hR hz hK q b).mono fun _ hw =>
    subset_closure (points_subset_of_within hN.2.2.2.2 hw)

/-- **The middle cap avoids the opening point** of a small template, and lies in the upper half
plane. -/
theorem away_of_small {N : Nest} (hN : N.valid) {o : Opening} (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ o.z := by
  intro w hw
  refine ⟨im_pos_of_mem hN.2.1 hw, fun h => ?_⟩
  have hw' : w ∈ closedBall (0 : ℂ) (3 * o.R) :=
    hK (subset_closure (points_subset_of_within hN.2.2.2.2 hw))
  rw [mem_closedBall, dist_zero_right, h] at hw'
  have := Complex.abs_im_le_norm o.z
  rw [abs_of_pos (by linarith)] at this
  linarith

/-- The norm of an opening map does not depend on the circle word. -/
theorem norm_f (o : Opening) (w : ℂ) :
    ‖o.f w‖ = ‖star o.z‖ / ‖o.z‖ * ‖w - o.z‖ / ‖w - star o.z‖ := by
  have hc : ‖cis o.a.w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  simp only [Opening.f, Opening.poleImage, norm_div, norm_mul, hc, one_mul]

/-- The opening of a template with the default circle word. -/
def topen (T : Template) : Opening := ⟨default, T.z, T.R, T.x⟩

theorem capNorm_opening (N : Nest) (x : ℝ × PlaneRay) :
    CapBound.capNorm (opening ρ (T (ι x)) x) N = CapBound.capNorm (topen (T (ι x))) N := by
  have h : ∀ w, ‖(opening ρ (T (ι x)) x).f w‖ = ‖(topen (T (ι x))).f w‖ := fun w => by
    rw [norm_f, norm_f]
    rfl
  unfold CapBound.capNorm
  rw [image_image, image_image]
  simp only [h]

/-- **The cap length is measurable**: it depends on the stop data only through the template. -/
theorem measurable_capLen (hι : Measurable ι) (N : Nest) :
    Measurable (RadCap.capLen (fun x => opening ρ (T (ι x)) x) N) := by
  have h : RadCap.capLen (fun x => opening ρ (T (ι x)) x) N =
      fun x => CapBound.capBound (topen (T (ι x))) N := by
    funext x
    unfold RadCap.capLen CapBound.capBound
    rw [capNorm_opening]
  rw [h]
  exact (measurable_from_nat (f := fun i => CapBound.capBound (topen (T i)) N)).fun_comp hι

/-- **The cap rule for small templates**, from the inner-cap mapping condition. -/
theorem capRule_of_small {N : Nest} (hN : N.valid) (hsmall : ∀ i, Small N (T i)) {V : Window}
    {A : Set (ℝ × PlaneRay)} (hAc : ∀ x ∈ A, x.2 ∈ N20_0.planeCont)
    (hmV : ∀ x ∈ A, RadCap.Reg x → MapsTo (localCoord (x.2.inv x.1) ∘ (opening ρ (T (ι x)) x).f)
      (closure (points N.inner.inside)) (points V)) :
    RadCap.CapRule (fun x => opening ρ (T (ι x)) x) N ρ V A := by
  intro x hx hreg
  obtain ⟨hR, hz, hK⟩ := hsmall (ι x)
  have hz0 : 0 < (T (ι x)).z.im := by linarith
  refine ⟨hz0, fun hmem => ?_, opening_a (hAc x hx), hmV x hx hreg⟩
  have hio : points N.inner.inside ⊆ points N.outer.inside := fun _ hw =>
    points_subset_of_within hN.2.2.2.2 (points_subset_of_within hN.2.2.2.1 hw)
  have hw' : (T (ι x)).z ∈ closedBall (0 : ℂ) (3 * (T (ι x)).R) := hK (closure_mono hio hmem)
  rw [mem_closedBall, dist_zero_right] at hw'
  have := Complex.abs_im_le_norm (T (ι x)).z
  rw [abs_of_pos hz0] at this
  linarith

/-- **The field rule for small templates**, from the middle-cap mapping condition. -/
theorem fieldRule_of_small {N : Nest} (hN : N.valid) (hsmall : ∀ i, Small N (T i)) {p : Seed}
    {U : Window} {A : Set (ℝ × PlaneRay)}
    (hmU : ∀ x ∈ A, RadCap.Reg x → MapsTo (localCoord (x.2.inv x.1) ∘ (opening ρ (T (ι x)) x).f)
      (points N.middle.inside) (points U)) :
    CapHPhi.FieldRule (fun x => opening ρ (T (ι x)) x) N p U A := fun x hx hreg =>
  ⟨away_of_small (o := opening ρ (T (ι x)) x) hN (hsmall (ι x)).1 (hsmall (ι x)).2.1
      (hsmall (ι x)).2.2, hmU x hx hreg,
    continuousOn_windowTerm_middle (o := opening ρ (T (ι x)) x) hN (hsmall (ι x)).1
      (hsmall (ι x)).2.1 (hsmall (ι x)).2.2 p.q p.b⟩

/-- **`hφ` at the radial-clock cap stops for openings from countably many small templates.**
The remaining premises are the two mapping conditions on the cap event `A`, the selection's
measurability, and the candidate representation. -/
theorem hφ_templates {p : Seed} {m : ℂ → ℝ} {U V : Window} (hp : p.good)
    (hrep : ExitPassive.CandidateRep p m V U) {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    {T : ℕ → Template} {N : Nest} (hN : N.valid) (hsmall : ∀ i, Small N (T i))
    {A : Set (ℝ × PlaneRay)} (hAm : MeasurableSet A) (hAc : ∀ x ∈ A, x.2 ∈ N20_0.planeCont)
    (hmV : ∀ x ∈ A, RadCap.Reg x → MapsTo (localCoord (x.2.inv x.1) ∘ (opening p.ρ (T (ι x)) x).f)
      (closure (points N.inner.inside)) (points V))
    (hmU : ∀ x ∈ A, RadCap.Reg x → MapsTo (localCoord (x.2.inv x.1) ∘ (opening p.ρ (T (ι x)) x).f)
      (points N.middle.inside) (points U))
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) (n : ℕ)
    (c0 : Curve × Fld N.middle.inside) :
    AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U =>
        readOn A (fun x => opening p.ρ (T (ι x)) x) N p c0 z.1 z.2)
      ((exitJoint p m V U).map fun y =>
        (stopData (RadCap.capSeq σ0 A (fun x => opening p.ρ (T (ι x)) x) N n) y, id y)) :=
  CapHPhi.hφ_capSeq hp hrep (capRule_of_small hN hsmall hAc hmV) (fieldRule_of_small hN hsmall hmU)
    hN.1 hV0 hb hAm (measurable_inv hι) (measurable_capLen hι N) (fun w _ => measurable_f hι w)
    (measurable_windowTerm_middle hι hN hsmall p.q p.b) hσ0 h0 n c0

end CapOpening

end IGBlueprint.Lib.N27_1
