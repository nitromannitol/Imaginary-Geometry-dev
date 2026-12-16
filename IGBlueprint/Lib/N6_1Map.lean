import IGBlueprint.Laws
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Node 6.1: the density of an image law

If `Q = Z · P` with `Z ≥ 0`, `∫ Z = 1`, `Z > 0` a.s. and `Z ∈ L²`, then for every measurable `f`
the image `Q ∘ f⁻¹` has a density `ρ` with respect to `P ∘ f⁻¹`, positive a.e., and
`∫ ρ² ≤ ∫ Z²` (`ρ ∘ f` is the conditional expectation of `Z` given `f`; Jensen in `L²`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]

theorem sq_integral_le_of_lpNorm {P : Measure Ω} {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) (h : lpNorm f 2 P ≤ lpNorm g 2 P) :
    ∫ x, f x ^ 2 ∂P ≤ ∫ x, g x ^ 2 ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg] at h
  have e : ∀ u : Ω → ℝ, (fun x => ‖u x‖ ^ (2 : ℝ≥0∞).toReal) = fun x => u x ^ 2 := by
    intro u; funext x
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      sq_abs]
  rw [e f, e g] at h
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have h0' : 0 ≤ ∫ x, g x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have := Real.rpow_le_rpow (by positivity) h (show (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal by norm_num)
  rwa [← Real.rpow_mul h0, ← Real.rpow_mul h0', inv_mul_cancel₀ (by norm_num), Real.rpow_one,
    Real.rpow_one] at this

/-- **The density of an image law** with its second moment. -/
theorem map_density (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZ0 : ∀ ω, 0 ≤ Z ω) (hZ1 : ∫ ω, Z ω ∂P = 1) (hZ2 : Integrable (fun ω => Z ω ^ 2) P)
    (hZpos : ∀ᵐ ω ∂P, 0 < Z ω) {f : Ω → X} (hf : Measurable f) :
    ∃ ρ : X → ℝ, Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ (P.map f) ∧
      Integrable (fun x => ρ x ^ 2) (P.map f) ∧ ∫ x, ρ x ∂(P.map f) = 1 ∧
      (∀ᵐ x ∂(P.map f), 0 < ρ x) ∧ (weight P Z).map f = weight (P.map f) ρ ∧
      ∫ x, ρ x ^ 2 ∂(P.map f) ≤ ∫ ω, Z ω ^ 2 ∂P := by
  set μ := P.map f with hμ
  set ν := (weight P Z).map f with hν
  have hZi : Integrable Z P := by
    by_contra h; rw [integral_undef h] at hZ1; exact zero_ne_one hZ1
  have hQ1 : weight P Z univ = 1 := by
    rw [weight, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ hZ0), hZ1, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure (weight P Z) := ⟨hQ1⟩
  have hQP : weight P Z ≪ P := withDensity_absolutelyContinuous _ _
  have hPQ : P ≪ weight P Z := by
    refine withDensity_absolutelyContinuous' hZm.ennreal_ofReal.aemeasurable ?_
    filter_upwards [hZpos] with ω h; exact (ENNReal.ofReal_pos.2 h).ne'
  have hνμ : ν ≪ μ := hQP.map hf
  have hμν : μ ≪ ν := hPQ.map hf
  set ρ : X → ℝ := fun x => (ν.rnDeriv μ x).toReal with hρ
  have hρm : Measurable ρ := (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => ENNReal.toReal_nonneg
  have hρi : Integrable ρ μ := Measure.integrable_toReal_rnDeriv
  have hofReal : (fun x => ENNReal.ofReal (ρ x)) =ᵐ[μ] ν.rnDeriv μ := by
    filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hνeq : ν = weight μ ρ := by
    rw [weight, withDensity_congr_ae hofReal, Measure.withDensity_rnDeriv_eq _ _ hνμ]
  have hρ1 : ∫ x, ρ x ∂μ = 1 := by
    rw [integral_toReal (Measure.measurable_rnDeriv ν μ).aemeasurable (Measure.rnDeriv_lt_top ν μ),
      Measure.lintegral_rnDeriv hνμ, measure_univ, ENNReal.toReal_one]
  have hρpos : ∀ᵐ x ∂μ, 0 < ρ x := by
    have h1 : ∀ᵐ x ∂ν, 0 < ν.rnDeriv μ x := Measure.rnDeriv_pos hνμ
    filter_upwards [hμν.ae_le h1, Measure.rnDeriv_lt_top ν μ] with x hx hx'
    exact ENNReal.toReal_pos hx.ne' hx'.ne
  -- `ρ ∘ f` is the conditional expectation of `Z` given `f`
  have hmle : MeasurableSpace.comap f ‹MeasurableSpace X› ≤ mΩ := hf.comap_le
  have hρfi : Integrable (ρ ∘ f) P := (integrable_map_measure hρm.aestronglyMeasurable
    hf.aemeasurable).1 hρi
  have hce : ρ ∘ f =ᵐ[P] P[Z | MeasurableSpace.comap f ‹MeasurableSpace X›] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmle hZi (fun s _ _ => hρfi.integrableOn)
      (fun s hs _ => ?_) ?_
    · obtain ⟨A, hA, rfl⟩ := hs
      have e1 : ∫ x in f ⁻¹' A, (ρ ∘ f) x ∂P = ∫ x in A, ρ x ∂μ := by
        rw [setIntegral_map hA hρm.aestronglyMeasurable hf.aemeasurable]; rfl
      have e2 : ∫ x in A, ρ x ∂μ = (ν A).toReal := by
        rw [hνeq, weight, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal
          hρi.integrableOn (ae_of_all _ fun x => hρ0 x), ENNReal.toReal_ofReal
          (setIntegral_nonneg hA fun x _ => hρ0 x)]
      have e3 : (ν A).toReal = ∫ x in f ⁻¹' A, Z x ∂P := by
        rw [hν, Measure.map_apply hf hA, weight, withDensity_apply _ (hf hA),
          ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn (ae_of_all _ fun x => hZ0 x),
          ENNReal.toReal_ofReal (setIntegral_nonneg (hf hA) fun x _ => hZ0 x)]
      rw [e1, e2, e3]
    · exact (hρm.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  have hZL : MemLp Z 2 P := (memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).2 hZ2
  have hlp := hZL.lpNorm_condExp_le_lpNorm (m := MeasurableSpace.comap f ‹MeasurableSpace X›)
    (by norm_num)
  have hsq : ∫ ω, (ρ ∘ f) ω ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P := by
    have e : (fun ω => (ρ ∘ f) ω ^ 2) =ᵐ[P]
        fun ω => (P[Z | MeasurableSpace.comap f ‹MeasurableSpace X›]) ω ^ 2 := by
      filter_upwards [hce] with ω h; rw [h]
    rw [integral_congr_ae e]
    exact sq_integral_le_of_lpNorm integrable_condExp.aestronglyMeasurable
      hZm.aestronglyMeasurable hlp
  have hmemc : MemLp (ρ ∘ f) 2 P := by
    have := hZL.condExp (m := MeasurableSpace.comap f ‹MeasurableSpace X›)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact this.ae_eq hce.symm
  have hρ2f : Integrable (fun ω => (ρ ∘ f) ω ^ 2) P := hmemc.integrable_sq
  have hρ2 : Integrable (fun x => ρ x ^ 2) μ :=
    (integrable_map_measure (hρm.pow_const 2).aestronglyMeasurable hf.aemeasurable).2 hρ2f
  refine ⟨ρ, hρm, hρ0, hρi, hρ2, hρ1, hρpos, hνeq, ?_⟩
  rw [hμ, integral_map hf.aemeasurable (hρm.pow_const 2).aestronglyMeasurable]
  exact hsq

end IGBlueprint.Lib.N6_1
