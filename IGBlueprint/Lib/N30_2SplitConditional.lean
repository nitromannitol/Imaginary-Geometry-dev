import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N30_2AmbientCov
import InteractingSLE.Spec.Sec6.Aux27Germ

/-! The actual proper-domain split mean in the frozen statement is the
ordinary distributional conditional expectation. Its integrability
follows from bounded surviving Green covariance on each compact test. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open QuantumZipper LQGMetric

namespace IGBlueprint.Lib.N30_2SplitConditional

open N30_2KnownMean N30_2AmbientCov

/-- A centered residual whose conditional characters are the actual
Green covariance has integrable compact-test pairings and zero ordinary
conditional mean, for arbitrary Greenian domains. -/
theorem residual_condExp_zero {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : ZBAdmissible U) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {A : Ω → Window} (hA : ∀ᵐ ω ∂P, A ω ≤ U) {Y : Ω → Fld U}
    (hc : letI := mΩ; GreenGiven P G Y (fun _ => 0) (points ∘ A)) (φ : Test U) (hYm : AEMeasurable (fun ω => Y ω φ) P) :
    Integrable (fun ω => Y ω φ) P ∧ condExp G P (fun ω => Y ω φ) =ᵐ[P] 0 := by
  letI := mΩ
  let Z (ω : Ω) := Y ω φ
  have hZ : AEMeasurable Z P := hYm
  let Z' := hZ.mk Z
  let V (ω : Ω) := greenCov (points (A ω)) φ φ
  have hV : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ greenCov (points U) φ φ :=
    hA.mono fun ω hω => ambient_cov_bounds hU hω φ
  have hchar (t : ℝ) : condExp G P (fun ω => Complex.exp (Complex.I * ((t*Z ω : ℝ) : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1/2)*(t^2*V ω)) : ℝ) : ℂ) := by
    have he : (fun ω => Complex.exp (Complex.I * ((t*Z ω : ℝ) : ℂ))) = fun ω => cis (Y ω (t • φ)) := by
      funext ω
      rw [map_smul,smul_eq_mul]
      unfold cis Z
      rw [mul_comm]
    rw [he]
    filter_upwards [hc.2.2 (t • φ),hA] with ω hω hAω
    rw [hω]
    change charGaussian 0 (greenCov (points (A ω)) (t • φ) (t • φ)) = _
    have hvsmul : greenCov (points (A ω)) ((t • φ : Test U) : ℂ → ℝ) ((t • φ : Test U) : ℂ → ℝ) =
        t^2 * greenCov (points (A ω)) φ φ := ambient_cov_smul_self hU hAω t φ
    change charGaussian 0 (greenCov (points (A ω)) ((t • φ : Test U) : ℂ → ℝ) ((t • φ : Test U) : ℂ → ℝ)) = _
    rw [hvsmul]
    unfold charGaussian V
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hchar' (t : ℝ) : condExp G P (fun ω => Complex.exp (Complex.I * ((t*Z' ω : ℝ) : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1/2)*(t^2*V ω)) : ℝ) : ℂ) :=
    (condExp_congr_ae (m := G) (hZ.ae_eq_mk.symm.fun_comp (fun x : ℝ => Complex.exp (Complex.I*((t*x : ℝ) : ℂ))))).trans (hchar t)
  obtain ⟨hi,h0⟩ := InteractingSLE.Sec6.condExp_eq_zero_of_condCharFun hG hZ.measurable_mk hV hchar'
  exact ⟨hi.congr hZ.ae_eq_mk.symm,(condExp_congr_ae (m := G) hZ.ae_eq_mk).trans h0⟩

/-- On the absolute gauge, the actual frozen split mean is the
ordinary conditional expectation on every compact test. -/
theorem splitMean_eval_condExp {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.gauge = .absolute) (hU : ZBAdmissible b.U)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {h M : Ω → Fld b.U} {A : Ω → Window}
    (hA : ∀ᵐ ω ∂P, A ω ≤ b.U) (hh : letI := mΩ; GFF P h b.m) (hs : letI := mΩ; SplitMean b P G h A M) (φ : Test b.U) :
    (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ) := by
  letI := mΩ
  have hX0 := (hh.2.2.gaussian.hasGaussianLaw_eval φ).memLp_two.integrable one_le_two
  have hX : Integrable (fun ω => h ω φ) P := by
    have hi := hX0.add (integrable_const (∫ z, b.m z*φ z))
    exact hi.congr (Eventually.of_forall fun ω => by dsimp; ring)
  have hMm := hs.2.1
  have hYm : AEMeasurable (fun ω => (h ω-M ω) φ) P :=
    ((measurable_distOn_apply φ).comp hh.2.1).aemeasurable.sub ((measurable_distOn_apply φ).comp_aemeasurable hMm)
  obtain ⟨hYi,hY0⟩ := residual_condExp_zero hU hG hA hs.2.2.2.2 φ hYm
  have hM_int : Integrable (fun ω => M ω φ) P := (hX.sub hYi).congr (Eventually.of_forall fun ω => by change h ω φ-(h ω φ-M ω φ)=M ω φ; ring)
  have hknown : ∀ q : ℚ, Known P G {ω | M ω φ < (q : ℝ)} := by
    intro q
    have hB : MeasurableSet {T : Fld b.U | T φ < (q : ℝ)} := measurableSet_lt (measurable_distOn_apply φ) measurable_const
    have hK := hs.2.2.1.2 _ hB
    simpa only [hb,Gauge.pin,Function.comp_apply,preimage_setOf_eq] using hK
  obtain ⟨g,hgm,hge⟩ := exists_measurable_of_known_cuts hknown
  have hMs : AEStronglyMeasurable[G] (fun ω => M ω φ) P := hgm.stronglyMeasurable.aestronglyMeasurable.congr hge.symm
  have hcondM := condExp_of_aestronglyMeasurable' hG hMs hM_int
  have hsum : (fun ω => h ω φ) = (fun ω => M ω φ) + (fun ω => (h ω-M ω) φ) := by
    funext ω
    change h ω φ = M ω φ + (h ω φ-M ω φ)
    ring
  rw [hsum]
  filter_upwards [condExp_add hM_int hYi G,hcondM,hY0] with ω h1 h2 h3
  rw [h1,Pi.add_apply,h2,h3,Pi.zero_apply,add_zero]

end IGBlueprint.Lib.N30_2SplitConditional
