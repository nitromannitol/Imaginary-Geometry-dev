import IGBlueprint.Lib.N26_3_RadialCost
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N30_2AnnulusPairing
import IGBlueprint.Lib.N22_1SeamCutoffs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! 26.3: a ring crossed by the set and by the complement of the domain costs its logarithm. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem ring_capacity {U : Window} {K : Set ℂ} (hK : IsCompact K) (hu : K ⊆ points U)
    {z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h0 : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, w ∉ points U)
    (h1 : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, w ∈ K) :
    Real.log (b/a) / (2 * Real.pi)^2 ≤ capacity U K := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open U.isOpen hu
  obtain ⟨ψ, hψ, _, _⟩ := N22_1.exists_supported_seam_plateau hK subset_rfl (half_pos hρ)
    (by linarith : ρ / 2 < ρ) hρU
  refine le_csInf ⟨_, ψ, hψ, rfl⟩ ?_
  rintro c ⟨g, ⟨hsm, hcs, hsub, V, _, hKV, heq⟩, rfl⟩
  have hf : ContDiff ℝ 1 g := ContDiff.of_le hsm (by exact_mod_cast le_top)
  have hEc : Continuous (fun w => ‖fderiv ℝ g w‖^2) :=
    (hf.continuous_fderiv one_ne_zero).norm.pow 2
  have hEi : Integrable (fun w => ‖fderiv ℝ g w‖^2) :=
    N30_2AnnulusPairing.integrable_deriv_sq hf hcs
  have hF : Measurable (fun w => ENNReal.ofReal (‖fderiv ℝ g w‖^2)) :=
    ENNReal.measurable_ofReal.comp hEc.measurable
  have hzero : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, g w = 0 := fun r hr => by
    obtain ⟨w, hw, hwU⟩ := h0 r hr
    exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun h => hwU (hsub h)⟩
  have hone : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, g w = 1 := fun r hr => by
    obtain ⟨w, hw, hwK⟩ := h1 r hr
    exact ⟨w, hw, heq (hKV hwK)⟩
  have hmid : ∫⁻ r in Ioo a b, ENNReal.ofReal (r⁻¹ / (2 * Real.pi)) =
      ENNReal.ofReal (Real.log (b/a) / (2 * Real.pi)) := by
    have hi : IntegrableOn (fun r : ℝ => r⁻¹ / (2 * Real.pi)) (Icc a b) :=
      (ContinuousOn.div_const (continuousOn_inv₀.mono fun r (hr : r ∈ Icc a b) =>
        (ha.trans_le hr.1).ne') _).integrableOn_Icc
    have hnn : ∀ᵐ r ∂volume.restrict (Ioo a b), 0 ≤ r⁻¹ / (2 * Real.pi) := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => ?_)
      have : 0 < r := ha.trans hr.1
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioo a b))
      (hi.mono_set Ioo_subset_Icc_self) hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_div,
      integral_inv_of_pos ha (ha.trans hab)]
  have hlow : ENNReal.ofReal (Real.log (b/a) / (2 * Real.pi)) ≤
      ENNReal.ofReal (∫ w, ‖fderiv ℝ g w‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ fun w => sq_nonneg _),
      N30_2AnnulusEnergy.lintegral_polar_radius z hF, ← hmid]
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_).trans
      (lintegral_mono_set fun r (hr : r ∈ Ioo a b) => ha.trans hr.1)
    exact radial_cost hf (ha.trans hr.1) (hzero r hr) (hone r hr)
  have h3 : Real.log (b/a) / (2 * Real.pi) ≤ ∫ w, ‖fderiv ℝ g w‖^2 :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w => sq_nonneg _)).1 hlow
  rw [N26_1.energy_eq_of_tsupport_subset hsub]
  have e : Real.log (b/a) / (2 * Real.pi)^2 =
      (2 * Real.pi)⁻¹ * (Real.log (b/a) / (2 * Real.pi)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

end IGBlueprint.Lib.N26_3
