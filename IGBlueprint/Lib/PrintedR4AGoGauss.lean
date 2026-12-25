import IGBlueprint.Lib.PrintedR4AGoField
import IGBlueprint.Lib.PrintedR4ASing

/-!
# The limit of the field on the test function of `K` is Gaussian

Its law, the normalised exponential tilt it defines, and the limit of the pairings with a fixed
function.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped NNReal ENNReal ContDiff
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- An almost everywhere limit of centred Gaussian variables whose variances converge. -/
theorem map_eq_gaussianReal_of_ae_tendsto [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) {v : ℕ → ℝ≥0} {w : ℝ≥0}
    (hlaw : ∀ n, P.map (X n) = gaussianReal 0 (v n)) (hv : Tendsto v atTop (𝓝 w))
    (hae : ∀ᵐ o ∂P, Tendsto (fun n => X n o) atTop (𝓝 (Y o))) :
    P.map Y = gaussianReal 0 w := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hm : ∀ Z : Ω → ℝ, Measurable Z →
      charFun (P.map Z) t = ∫ o, cexp ((t : ℂ) * (Z o : ℂ) * I) ∂P := fun Z hZ => by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
  have h1 : Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (charFun (P.map Y) t)) := by
    simp_rw [fun n => hm (X n) (hX n), hm Y hY]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun o => ?_) ?_
    · have := hX n
      exact (by fun_prop : Measurable fun o => cexp ((t : ℂ) * (X n o : ℂ) * I)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hae] with o ho
      exact ((((Complex.continuous_ofReal.tendsto _).comp ho).const_mul _).mul_const _).cexp
  have h2 : Tendsto (fun n => charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w) t)) := by
    simp_rw [hlaw, charFun_gaussianReal]
    have hv' : Tendsto (fun n => ((v n : ℝ) : ℂ)) atTop (𝓝 ((w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (NNReal.tendsto_coe.2 hv)
    exact (((hv'.mul_const _).div_const _).const_sub _).cexp
  exact tendsto_nhds_unique h1 h2

/-- The normalised exponential of a centred Gaussian variable defines a probability measure. -/
theorem tilt_of_gaussian [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {w : ℝ≥0}
    (h : P.map Y = gaussianReal 0 w) :
    Integrable (fun o => Real.exp (Y o)) P ∧
      IsProbabilityMeasure
        (P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w / 2))) := by
  have hi : Integrable (fun o => Real.exp (Y o)) P := by
    have h1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (P.map Y) := by
      rw [h]; exact integrable_exp_mul_gaussianReal 1
    simpa [Function.comp_def] using (integrable_map_measure h1.aestronglyMeasurable hY.aemeasurable).1 h1
  have hval : ∫ o, Real.exp (Y o) ∂P = Real.exp (w / 2) := by
    have h1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := w)) 1
    rw [← h, mgf_map (by fun_prop) (by fun_prop)] at h1
    simpa [mgf] using h1
  refine ⟨hi, ⟨?_⟩⟩
  have hi' : Integrable (fun o => Real.exp (Y o - w / 2)) P := by
    simp_rw [Real.exp_sub]
    exact hi.div_const _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  simp_rw [Real.exp_sub]
  rw [integral_div, hval, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]

/-- The pairing of a fixed function with the potentials of the cut-offs. -/
theorem tendsto_flowPair_cutUp_right {v : ℝ → ℝ} {t M R : ℝ} {M' R' : ℝ} {a ψ : ℂ → ℝ}
    (ha : FlowTest v t a M' R') (hψ : ContDiff ℝ ∞ ψ) (h : FlowTest v t ψ M R)
    (hac : HasCompactSupport a) (hv : Continuous v) (ht : 0 ≤ t) :
    Tendsto (fun n => flowPair v t a (cutUp n ψ)) atTop (𝓝 (flowPair v t a ψ)) := by
  have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hai : IntegrableOn (fun y => |a y|) H :=
    (ha.cont.integrable_of_hasCompactSupport hac).abs.integrableOn
  simp only [flowPair]
  refine tendsto_integral_of_dominated_convergence (fun y => |a y| * (M * potSize (max R R')))
    (fun n => (integrableOn_pair (ha.mono_radius (le_max_right R R'))
      ((h.cutUp n hψ).mono_radius (le_max_left R R')) hv ht).aestronglyMeasurable)
    (hai.mul_const _) (fun n => Eventually.of_forall fun y => ?_) ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases eq_or_ne (a y) 0 with h0 | h0
    · simp [h0]
    exact mul_le_mul_of_nonneg_left
      (abs_flowPot_le ((h.cutUp n hψ).mono_radius (le_max_left _ _)) hv ht
        fun _ => (ha.supp y h0).trans (le_max_right _ _)) (abs_nonneg _)
  · exact Eventually.of_forall fun y => (tendsto_flowPot_cutUp hψ h hv ht y).const_mul _

end IGBlueprint.PrintedIV.R4A
