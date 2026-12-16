import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.GFF.PushforwardLaw

/-!
# Node 2.2, item 7 (measure part): identifying a field law from rational tests

For a finite measure `μ` and a measurable random field `R`:

* `setIntegral_eq_of_cexp`: if a bounded density `f ≥ 0` satisfies `∫ f e^{iR(φ)} dμ = k ∫ e^{iR(φ)} dμ` at the
  rational combinations `φ` of the generating tests, then `∫_{R ∈ C} f dμ = k μ(R ∈ C)` for every measurable `C`
  (the two laws `(f μ) ∘ R⁻¹` and `(k μ) ∘ R⁻¹` agree: Leo's `ext_of_integral_cexp_rat`);
* `setIntegral_cis_eq`: if `∫ e^{±iθ} e^{iR(φ)} dμ = c ∫ e^{iR(φ)} dμ` at these tests, then
  `∫_{R ∈ C} e^{iθ} dμ = c μ(R ∈ C)` (apply the first item to `1 + cos θ` and `1 + sin θ`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Index of the rational combinations of the generating tests. -/
abbrev RatIdx := Σ s : Finset (ℕ × ℕ), (s → ℚ)

/-- The rational combination of generating tests with index `p`. -/
def ratTest (p : RatIdx) : HTest := ∑ i : p.1, ((p.2 i : ℚ) : ℝ) • distGen hWin i

theorem measurable_cexpI {α : Type*} [MeasurableSpace α] {R : α → HField} (hR : Measurable R)
    (φ : HTest) : Measurable fun ω => cexp (I * (R ω φ : ℂ)) :=
  Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp ((measurable_distOn_apply φ).comp hR)))

theorem integrable_cexp_I {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    Integrable (fun ω => cexp ((g ω : ℂ) * I)) μ :=
  Integrable.of_bound (Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp hg).mul_const I)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I])

theorem setIntegral_eq_of_cexp {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → HField} (hR : Measurable R)
    {f : Ω → ℝ} (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) {K : ℝ} (hfK : ∀ ω, f ω ≤ K) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ p : RatIdx, ∫ ω, (f ω : ℂ) * cexp (I * (R ω (ratTest p) : ℂ)) ∂μ =
      k * ∫ ω, cexp (I * (R ω (ratTest p) : ℂ)) ∂μ)
    {C : Set HField} (hC : MeasurableSet C) :
    ∫ ω in R ⁻¹' C, f ω ∂μ = k * μ.real (R ⁻¹' C) := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable K
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]; exact hfK ω)
  have : IsFiniteMeasure (μ.withDensity fun ω => ENNReal.ofReal (f ω)) :=
    isFiniteMeasure_withDensity_ofReal hfi.2
  have : IsFiniteMeasure (ENNReal.ofReal k • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hdm : Measurable fun ω => ENNReal.ofReal (f ω) := ENNReal.measurable_ofReal.comp hf
  have heq : (μ.withDensity fun ω => ENNReal.ofReal (f ω)).map R = (ENNReal.ofReal k • μ).map R := by
    refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have hg : Measurable fun g : HField => cexp (I * (g (∑ i : s, (q i : ℝ) • distGen hWin i) : ℂ)) :=
      measurable_cexpI measurable_id _
    rw [integral_map hR.aemeasurable hg.aestronglyMeasurable,
      integral_map hR.aemeasurable hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_smul_measure, ENNReal.toReal_ofReal hk]
    have h1 := h ⟨s, q⟩
    simp only [ratTest] at h1
    simp_rw [ENNReal.toReal_ofReal (hf0 _), Complex.real_smul]
    rw [h1]
  have h2 := congrArg (fun ν : Measure HField => (ν C).toReal) heq
  rw [Measure.map_apply hR hC, Measure.map_apply hR hC, withDensity_apply _ (hR hC),
    ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (Eventually.of_forall fun ω => hf0 ω),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hR hC) fun ω _ => hf0 ω), Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at h2
  exact h2

theorem setIntegral_cis_eq {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → HField} (hR : Measurable R)
    {θ : Ω → ℝ} (hθ : Measurable θ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ p : RatIdx, ∫ ω, cexp ((θ ω : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ)) ∂μ =
      c * ∫ ω, cexp (I * (R ω (ratTest p) : ℂ)) ∂μ)
    (hm : ∀ p : RatIdx, ∫ ω, cexp ((-θ ω : ℝ) * I) * cexp (I * (R ω (ratTest p) : ℂ)) ∂μ =
      c * ∫ ω, cexp (I * (R ω (ratTest p) : ℂ)) ∂μ)
    {C : Set HField} (hC : MeasurableSet C) :
    ∫ ω in R ⁻¹' C, cexp ((θ ω : ℂ) * I) ∂μ = c * μ.real (R ⁻¹' C) := by
  have he1 : ∀ t : ℝ, cexp ((t : ℂ) * I) = Real.cos t + Real.sin t * I := fun t => by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have he2 : ∀ t : ℝ, cexp (((-t : ℝ) : ℂ) * I) = Real.cos t - Real.sin t * I := fun t => by
    rw [he1, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hE : ∀ p : RatIdx, Integrable (fun ω => cexp (I * (R ω (ratTest p) : ℂ))) μ := fun p => by
    have := integrable_cexp_I (μ := μ) ((measurable_distOn_apply (ratTest p)).comp hR)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp, mul_comm]
  have hYE : ∀ (g : Ω → ℝ), Measurable g → ∀ p : RatIdx,
      Integrable (fun ω => cexp ((g ω : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ))) μ := fun g hg p => by
    refine (integrable_cexp_I (μ := μ) (hg.add ((measurable_distOn_apply (ratTest p)).comp hR))).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, Function.comp]
    push_cast
    ring
  have hRC : MeasurableSet (R ⁻¹' C) := hR hC
  -- the cosine part
  have hcos := setIntegral_eq_of_cexp (μ := μ) hR (f := fun ω => 1 + Real.cos (θ ω))
    (measurable_const.add (Real.measurable_cos.comp hθ)) (fun ω => by linarith [Real.neg_one_le_cos (θ ω)])
    (K := 2) (fun ω => by linarith [Real.cos_le_one (θ ω)]) (k := 1 + c) (by linarith) (fun p => by
      have e : ∀ ω, (((1 + Real.cos (θ ω) : ℝ)) : ℂ) * cexp (I * (R ω (ratTest p) : ℂ)) =
          cexp (I * (R ω (ratTest p) : ℂ)) +
            (1 / 2 : ℂ) * (cexp ((θ ω : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ))) +
            (1 / 2 : ℂ) * (cexp (((-θ ω : ℝ) : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ))) := fun ω => by
        rw [he1, he2]
        push_cast
        ring
      simp_rw [e]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul, hp, hm p]
      · push_cast
        ring
      all_goals first
        | exact hE p
        | exact (hYE θ hθ p).const_mul _
        | exact (hYE _ hθ.neg p).const_mul _
        | exact (hE p).add ((hYE θ hθ p).const_mul _)) hC
  -- the sine part
  have hsin := setIntegral_eq_of_cexp (μ := μ) hR (f := fun ω => 1 + Real.sin (θ ω))
    (measurable_const.add (Real.measurable_sin.comp hθ)) (fun ω => by linarith [Real.neg_one_le_sin (θ ω)])
    (K := 2) (fun ω => by linarith [Real.sin_le_one (θ ω)]) (k := 1) zero_le_one (fun p => by
      have e : ∀ ω, (((1 + Real.sin (θ ω) : ℝ)) : ℂ) * cexp (I * (R ω (ratTest p) : ℂ)) =
          cexp (I * (R ω (ratTest p) : ℂ)) +
            (-I / 2) * (cexp ((θ ω : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ))) +
            (I / 2) * (cexp (((-θ ω : ℝ) : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ))) := fun ω => by
        rw [he1, he2]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      simp_rw [e]
      rw [integral_add, integral_add, integral_const_mul, integral_const_mul, hp, hm p]
      · push_cast
        ring
      all_goals first
        | exact hE p
        | exact (hYE θ hθ p).const_mul _
        | exact (hYE _ hθ.neg p).const_mul _
        | exact (hE p).add ((hYE θ hθ p).const_mul _)) hC
  have hci : Integrable (fun ω => Real.cos (θ ω)) μ := Integrable.of_bound
    (Real.measurable_cos.comp hθ).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hsi : Integrable (fun ω => Real.sin (θ ω)) μ := Integrable.of_bound
    (Real.measurable_sin.comp hθ).aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  rw [integral_add (integrable_const _) hci.restrict, setIntegral_const, smul_eq_mul, mul_one] at hcos
  rw [integral_add (integrable_const _) hsi.restrict, setIntegral_const, smul_eq_mul, mul_one] at hsin
  have ec : ∫ ω in R ⁻¹' C, Real.cos (θ ω) ∂μ = c * μ.real (R ⁻¹' C) := by linarith
  have es : ∫ ω in R ⁻¹' C, Real.sin (θ ω) ∂μ = 0 := by linarith
  simp_rw [he1]
  rw [integral_add hci.ofReal.restrict (hsi.ofReal.restrict.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, ec, es]
  push_cast
  ring

end IGBlueprint.Lib.N2_2Integrand
