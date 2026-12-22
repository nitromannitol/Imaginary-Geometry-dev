import IGBlueprint.Lib.ExtMillerWuGr
import IGBlueprint.Lib.N27_1FinTail

/-!
# Miller–Wu, intersection dimension: a zero-one law for shift-invariant events
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE LQGMetric LQGMetric.MarkovZB
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N22_1Fin
open InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM InteractingSLE.Restart.FlowStopIdentCMI
open SupercriticalConformalCovariance.GM24 (smoothDist)

section
variable {U : Window} {m : ℂ → ℝ} {μ : Measure (Fld U)}

/-- Independence of the readings of the Laplacians gives triviality. -/
theorem zero_one_of_lap (hU : ZBAdmissible U) (hUne : (points U).Nonempty) (hm : LocallyIntegrableOn m (points U))
    (hμ : GFF μ id m) {S : Set (Fld U)} (hSm : MeasurableSet S)
    (hS : ∀ θ : zsSub (U : Set ℂ), ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ =
      (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) * ∫ h, cis (ctr m (lapU θ) h) ∂μ) : μ S = 0 ∨ μ S = 1 := by
  have := hμ.1
  have hcm : ∀ ψ : Test U, Measurable fun h : Fld U => cis (ctr m ψ h) := fun ψ =>
    N22_1Fin.continuous_cis.measurable.comp (aem_ctr hμ ψ)
  have hci : ∀ ψ : Test U, Integrable (fun h : Fld U => cis (ctr m ψ h)) μ := fun ψ =>
    Integrable.of_bound (hcm ψ).aestronglyMeasurable 1 (Eventually.of_forall fun h => (N22_1Fin.norm_cis _).le)
  have hSb : ∀ h, ‖S.indicator (fun _ => (1 : ℂ)) h‖ ≤ 1 := fun h => by
    by_cases hh : h ∈ S
    · rw [indicator_of_mem hh, norm_one]
    · rw [indicator_of_notMem hh, norm_zero]; exact zero_le_one
  have hSs : Measurable (S.indicator fun _ : Fld U => (1 : ℂ)) := measurable_const.indicator hSm
  have hsi : ∀ ψ : Test U, Integrable (fun h => S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m ψ h)) μ := fun ψ =>
    (hci ψ).bdd_mul hSs.aestronglyMeasurable (Eventually.of_forall hSb)
  have tail : ∀ φ : Test U, ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ =
      (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) * ∫ h, cis (ctr m φ h) ∂μ := fun φ => by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨θ, hθ⟩ := mean_close hU hUne hm hμ φ (half_pos hε)
    have hDi : Integrable (fun h => ‖cis (ctr m φ h) - cis (ctr m (lapU θ) h)‖) μ := ((hci φ).sub (hci _)).norm
    have h1 : ‖∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ -
        ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ‖ ≤ ε / 2 := by
      rw [← integral_sub (hsi _) (hsi _)]
      refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall fun h => ?_)).trans hθ
      rw [← mul_sub, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hSb h)
    have h2 : ‖∫ h, cis (ctr m (lapU θ) h) ∂μ - ∫ h, cis (ctr m φ h) ∂μ‖ ≤ ε / 2 := by
      rw [← integral_sub (hci _) (hci _)]
      refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall fun h => ?_)).trans hθ
      rw [norm_sub_rev]
    have h3 : ‖∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hSb)).trans ?_
      simp
    rw [dist_eq_norm]
    calc _ = ‖(∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ -
          ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m (lapU θ) h) ∂μ) +
          (∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ) *
            (∫ h, cis (ctr m (lapU θ) h) ∂μ - ∫ h, cis (ctr m φ h) ∂μ)‖ := by
          rw [hS θ]; congr 1; ring
      _ ≤ ε / 2 + 1 * (ε / 2) := by
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_mul]
          exact mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
      _ = ε := by ring
  have hne : μ S ≠ ⊤ := measure_ne_top _ _
  have : IsFiniteMeasure (μ S • μ) := ⟨by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact measure_lt_top _ _⟩
  have he : μ.restrict S = μ S • μ := by
    refine N21_2Fin.finite_law_fld fun φ => ?_
    have h1 : ∀ h : Fld U, cis (h φ) = cis (∫ z, m z * φ z) * cis (ctr m φ h) := fun h => by
      simp only [N26_1Fin.cis_eq_exp, ctr]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : ∫ h, S.indicator (fun _ => (1 : ℂ)) h ∂μ = ((μ S).toReal : ℂ) := by
      rw [integral_indicator hSm, integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]; rfl
    have h4 : ∫ h in S, cis (ctr m φ h) ∂μ = ∫ h, S.indicator (fun _ => (1 : ℂ)) h * cis (ctr m φ h) ∂μ := by
      rw [← integral_indicator hSm]
      refine integral_congr_ae (Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ S <;> simp [indicator, hh]
    rw [integral_smul_measure]
    simp only [h1]
    rw [integral_const_mul, integral_const_mul, h4, tail φ, h3, Complex.real_smul]
    ring
  have h5 := congrArg (fun ν : Measure (Fld U) => ν S) he
  simp only [Measure.restrict_apply hSm, inter_self, Measure.smul_apply, smul_eq_mul] at h5
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · exact Or.inl h0
  · right
    have h6 : μ S * μ S = μ S * 1 := by rw [mul_one]; exact h5.symm
    exact (ENNReal.mul_right_inj h0 hne).1 h6
end

/-- Equal exponential moments on an event give independence of its characters. -/
theorem char_of_exp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X}
    {Λ : X → ℝ} (hΛ : Measurable Λ) (hint : ∀ t : ℝ, Integrable (fun x => Real.exp (t * Λ x)) μ)
    (h : ∀ t : ℝ, ∫ x in S, Real.exp (t * Λ x) ∂μ = (μ S).toReal * ∫ x, Real.exp (t * Λ x) ∂μ) :
    ∫ x in S, cis (Λ x) ∂μ = ((μ S).toReal : ℂ) * ∫ x, cis (Λ x) ∂μ := by
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, h0]; simp
  have hp : IsProbabilityMeasure (μ[|S]) := cond_isProbabilityMeasure h0
  have hr : 0 < (μ S).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have h1 : mgf Λ (μ[|S]) = mgf Λ μ := funext fun t => by
    show ∫ x, Real.exp (t * Λ x) ∂((μ S)⁻¹ • μ.restrict S) = ∫ x, Real.exp (t * Λ x) ∂μ
    rw [integral_smul_measure, h t, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hi : integrableExpSet Λ (μ[|S]) = univ := eq_univ_of_forall fun t => by
    show Integrable (fun x => Real.exp (t * Λ x)) ((μ S)⁻¹ • μ.restrict S)
    exact (hint t).restrict.smul_measure (ENNReal.inv_ne_top.2 h0)
  have h2 : complexMGF Λ (μ[|S]) = complexMGF Λ μ := funext fun z =>
    eqOn_complexMGF_of_mgf h1 (show z.re ∈ interior _ by rw [hi, interior_univ]; trivial)
  have h3 := Measure.ext_of_complexMGF_eq hΛ.aemeasurable hΛ.aemeasurable h2
  have hc : ∀ ν : Measure X, ∫ x, cis (Λ x) ∂ν = ∫ y, cis y ∂ν.map Λ := fun ν =>
    (integral_map hΛ.aemeasurable N22_1Fin.continuous_cis.aestronglyMeasurable).symm
  have h4 : ∫ x, cis (Λ x) ∂(μ[|S]) = ∫ x, cis (Λ x) ∂μ := by rw [hc, hc, h3]
  rw [← h4]
  show _ = _ * ∫ x, cis (Λ x) ∂((μ S)⁻¹ • μ.restrict S)
  rw [integral_smul_measure, Complex.real_smul, ENNReal.toReal_inv, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

end IGBlueprint.Lib.ExtMillerWu
