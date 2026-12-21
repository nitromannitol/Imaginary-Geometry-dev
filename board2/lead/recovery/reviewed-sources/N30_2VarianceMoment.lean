import IGBlueprint.Lib.N30_2SplitConditional
import InteractingSLE.Spec.Sec6.Prop65Gauss

/-! The actual conditional Gaussian residual has its scalar square
integrable with expectation bounded by the surviving Green variance.
The variance need only have a bounded almost-sure version, recovered
from the genuine conditional characteristic function. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint QuantumZipper LQGMetric

namespace IGBlueprint.Lib.N30_2VarianceMoment

/-- An almost-sure bound on conditional centered variance gives the
same unconditional second-moment bound. -/
theorem sqMoment_le_of_condChar {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {Y V : Ω → ℝ} (hYm : AEMeasurable Y P) {C : ℝ}
    (hV : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ C)
    (hc : ∀ t : ℝ, condExp G P (fun ω => Complex.exp (Complex.I * ((t*Y ω : ℝ) : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1/2)*(t^2*V ω)) : ℝ) : ℂ)) :
    Integrable (fun ω => Y ω^2) P ∧ (∫ ω, Y ω^2 ∂P) ≤ C := by
  letI := mΩ
  let Z := hYm.mk Y
  have hZm : Measurable Z := hYm.measurable_mk
  have hcZ (t : ℝ) : condExp G P (fun ω => Complex.exp (Complex.I * ((t*Z ω : ℝ) : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1/2)*(t^2*V ω)) : ℝ) : ℂ) :=
    (condExp_congr_ae (m := G) (hYm.ae_eq_mk.symm.fun_comp (fun y : ℝ => Complex.exp (Complex.I*((t*y : ℝ) : ℂ))))).trans (hc t)
  have hC : 0 ≤ C := by obtain ⟨ω,hω⟩ := hV.exists; exact hω.1.trans hω.2
  let W (ω : Ω) := max 0 (min C (-2 * Real.log ‖condExp G P (fun ω => Complex.exp (Complex.I * ((1*Z ω : ℝ) : ℂ))) ω‖))
  have hWm : Measurable[G] W := by
    have h : Measurable[G] (condExp G P (fun ω => Complex.exp (Complex.I * ((1*Z ω : ℝ) : ℂ)))) := stronglyMeasurable_condExp.measurable
    exact (by fun_prop : Measurable fun y : ℂ => max 0 (min C (-2*Real.log ‖y‖))).comp h
  have hWV : W =ᵐ[P] V := by
    filter_upwards [hcZ 1,hV] with ω hcω hv
    dsimp only [W]
    rw [hcω,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
    rw [show -2 * (-(1/2)*((1:ℝ)^2*V ω)) = V ω by ring,min_eq_right hv.2,max_eq_right hv.1]
  have hW0 (ω : Ω) : 0 ≤ W ω := le_max_left _ _
  have hWC (ω : Ω) : W ω ≤ C := max_le hC (min_le_left _ _)
  have hcW (t : ℝ) : condExp G P (fun ω => Complex.exp (Complex.I * ((t*Z ω : ℝ) : ℂ))) =ᵐ[P]
      fun ω => ((Real.exp (-(1/2)*(t^2*W ω)) : ℝ) : ℂ) := by
    filter_upwards [hcZ t,hWV] with ω hθ hVω
    rw [hθ,hVω]
  have hZi := InteractingSLE.Sec6.Prop65.integrable_pow_of_condCharFun hG hZm (hWm.mono hG le_rfl) hW0 hWC hcW 2
  have hEq := InteractingSLE.Sec6.Prop65.setIntegral_pow_eq_of_condCharFun hG hZm (hWm.mono hG le_rfl) hW0 hWC hcW
    (@MeasurableSet.univ Ω G) 2
  simp only [Measure.restrict_univ,InteractingSLE.Sec6.Prop65.gmom_two,mul_one] at hEq
  have he : (fun ω => Real.sqrt (W ω)^2) = W := funext fun ω => Real.sq_sqrt (hW0 ω)
  rw [he] at hEq
  have hWi : Integrable W P := (integrable_const C).mono' (hWm.mono hG le_rfl).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (hW0 ω)]; exact hWC ω)
  have hZeq : (fun ω => Y ω^2) =ᵐ[P] fun ω => Z ω^2 := hYm.ae_eq_mk.fun_comp (·^2)
  refine ⟨hZi.congr hZeq.symm,?_⟩
  rw [integral_congr_ae hZeq,hEq]
  exact (integral_mono hWi (integrable_const C) hWC).trans_eq (by simp)

/-- The residual of the actual Green conditional kernel, tested by
an ambient compact smooth function, has variance no greater than any
almost-sure bound for the surviving covariance. -/
theorem residual_sqMoment_le {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : ZBAdmissible U) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {A : Ω → Window} (hA : ∀ᵐ ω ∂P, A ω ≤ U) {Y : Ω → Fld U}
    (hc : letI := mΩ; GreenGiven P G Y (fun _ => 0) (points ∘ A)) (φ : Test U)
    (hYm : AEMeasurable (fun ω => Y ω φ) P) {C : ℝ}
    (hV : ∀ᵐ ω ∂P, greenCov (points (A ω)) φ φ ≤ C) :
    Integrable (fun ω => (Y ω φ)^2) P ∧ (∫ ω, (Y ω φ)^2 ∂P) ≤ C := by
  letI := mΩ
  let V (ω : Ω) := greenCov (points (A ω)) φ φ
  have hV' : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ V ω ≤ C := by
    filter_upwards [hA,hV] with ω hω hv
    exact ⟨(N30_2AmbientCov.ambient_cov_bounds hU hω φ).1,hv⟩
  apply sqMoment_le_of_condChar hG hYm hV'
  intro t
  have he : (fun ω => Complex.exp (Complex.I * ((t*Y ω φ : ℝ) : ℂ))) = fun ω => cis (Y ω (t • φ)) := by
    funext ω
    rw [map_smul,smul_eq_mul]
    unfold cis
    rw [mul_comm]
  rw [he]
  filter_upwards [hc.2.2 (t • φ),hA] with ω hω hAω
  rw [hω]
  change charGaussian 0 (greenCov (points (A ω)) (t • φ) (t • φ)) = _
  have hv : greenCov (points (A ω)) ((t • φ : Test U) : ℂ → ℝ) ((t • φ : Test U) : ℂ → ℝ) =
      t^2*greenCov (points (A ω)) φ φ := N30_2AmbientCov.ambient_cov_smul_self hU hAω t φ
  change charGaussian 0 (greenCov (points (A ω)) ((t • φ : Test U) : ℂ → ℝ) ((t • φ : Test U) : ℂ → ℝ)) = _
  rw [hv]
  unfold charGaussian V
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N30_2VarianceMoment
