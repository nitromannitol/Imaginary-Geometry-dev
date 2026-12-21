import IGBlueprint.Lib.N76_1LogDistance
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The difference of the two logarithmic self-energies and crossed
energies is bounded using the original coupling. This formulation
requires only AE nonvanishing distances and integrability, and hence
also covers intersecting image curves without a pointwise cross bound. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N76_1LogEnergy

open N76_1LogDistance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integral_log_ratio_le {x y z : Ω → ℂ} {D : ℝ} (hD : 0≤D)
    (hnear : ∀ᵐ ω∂P,‖y ω-z ω‖≤D)
    (hn : ∀ᵐ ω∂P,x ω≠y ω ∧ x ω≠z ω)
    (hy : Integrable (fun ω=>Real.log ‖x ω-y ω‖) P)
    (hz : Integrable (fun ω=>Real.log ‖x ω-z ω‖) P)
    (hi : Integrable (fun ω=>(Real.sqrt ‖x ω-y ω‖)⁻¹) P) :
    (∫ ω,Real.log ‖x ω-z ω‖∂P)-(∫ ω,Real.log ‖x ω-y ω‖∂P)≤
      (2*Real.sqrt D)*(∫ ω,(Real.sqrt ‖x ω-y ω‖)⁻¹∂P) := by
  rw [←integral_sub hz hy,←integral_const_mul]
  apply integral_mono_ae (hz.sub hy) (hi.const_mul _)
  filter_upwards [hnear,hn] with ω hω hne
  have h1 : ‖x ω-y ω‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.1)
  have h2 : ‖x ω-z ω‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne.2)
  have h := log_ratio_le hD hω hne.1 hne.2
  rw [Real.log_div h2 h1,div_eq_mul_inv,←mul_assoc] at h
  exact h

/-- In the coupled log-energy comparison the first-coordinate measure
is unchanged across each self/cross pair. Two self singularities are
therefore enough to bound the entire energy of the signed difference. -/
theorem paired_energy_bound {x₁ x₂ y₁ y₂ : Ω → ℂ} {D A : ℝ} (hD : 0≤D)
    (hnear : ∀ᵐ ω∂P,‖y₁ ω-y₂ ω‖≤D)
    (hn : ∀ᵐ ω∂P,(x₁ ω≠y₁ ω ∧ x₁ ω≠y₂ ω) ∧ (x₂ ω≠y₂ ω ∧ x₂ ω≠y₁ ω))
    (h11 : Integrable (fun ω=>Real.log ‖x₁ ω-y₁ ω‖) P)
    (h12 : Integrable (fun ω=>Real.log ‖x₁ ω-y₂ ω‖) P)
    (h22 : Integrable (fun ω=>Real.log ‖x₂ ω-y₂ ω‖) P)
    (h21 : Integrable (fun ω=>Real.log ‖x₂ ω-y₁ ω‖) P)
    (hi1 : Integrable (fun ω=>(Real.sqrt ‖x₁ ω-y₁ ω‖)⁻¹) P)
    (hi2 : Integrable (fun ω=>(Real.sqrt ‖x₂ ω-y₂ ω‖)⁻¹) P)
    (hA1 : (∫ ω,(Real.sqrt ‖x₁ ω-y₁ ω‖)⁻¹∂P)≤A)
    (hA2 : (∫ ω,(Real.sqrt ‖x₂ ω-y₂ ω‖)⁻¹∂P)≤A) :
    ((∫ ω,Real.log ‖x₁ ω-y₂ ω‖∂P)-(∫ ω,Real.log ‖x₁ ω-y₁ ω‖∂P))+
      ((∫ ω,Real.log ‖x₂ ω-y₁ ω‖∂P)-(∫ ω,Real.log ‖x₂ ω-y₂ ω‖∂P))≤4*Real.sqrt D*A := by
  have h1 := integral_log_ratio_le hD hnear (hn.mono fun _ h=>h.1) h11 h12 hi1
  have h2 := integral_log_ratio_le hD (hnear.mono fun _ h=>by rwa [norm_sub_rev])
    (hn.mono fun _ h=>h.2) h22 h21 hi2
  have hC : 0≤2*Real.sqrt D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hA1 hC,mul_le_mul_of_nonneg_left hA2 hC]

end IGBlueprint.Lib.N76_1LogEnergy

#print axioms IGBlueprint.Lib.N76_1LogEnergy.integral_log_ratio_le
#print axioms IGBlueprint.Lib.N76_1LogEnergy.paired_energy_bound
