import IGBlueprint.Lib.N24_4PhaseDensity

/-! Transfer angular correlations from the finite span to arbitrary
integrable phase tests by the common marginal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real ENNReal
namespace IGBlueprint.Lib.N24_4

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure X}
  {g : Ω → X} (hg : MeasurePreserving g P ν) (A : Set Ω) (hA : MeasurableSet A)
include hg hA

theorem integral_error {f b : X → ℂ} (hf : Integrable f ν) (hb : Integrable b ν) :
    dist (∫ p in A, f (g p) ∂P) (∫ p in A, b (g p) ∂P) ≤
      ∫ x, ‖f x - b x‖ ∂ν := by
  have hfi := hg.integrable_comp_of_integrable hf
  have hbi := hg.integrable_comp_of_integrable hb
  rw [dist_eq_norm,← integral_sub (show IntegrableOn (fun x => f (g x)) A P from hfi.integrableOn) (show IntegrableOn (fun x => b (g x)) A P from hbi.integrableOn)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := (hf.sub hb).norm
  have iden : (∫ x, ‖f x - b x‖ ∂ν) = ∫ x, ‖f (g x) - b (g x)‖ ∂P := by
    rw [← hg.map_eq] at h ⊢
    exact integral_map hg.measurable.aemeasurable h.aestronglyMeasurable
  rw [iden]
  exact setIntegral_le_integral ((hfi.sub hbi).norm) (.of_forall fun _ => norm_nonneg _)

omit hg in
theorem extend_mix_test {ι : Type} {l : Filter ι} {G : ι → Ω → X}
    (hG : ∀ i, MeasurePreserving (G i) P ν) {f : X → ℂ} (hf : Integrable f ν)
    (hap : ∀ ε > (0 : ℝ), ∃ b : X → ℂ, Integrable b ν ∧
      (∫ x, ‖f x - b x‖ ∂ν) ≤ ε ∧ Tendsto (fun i => ∫ p in A, b (G i p) ∂P) l
        (𝓝 ((P.real A : ℂ) * ∫ x, b x ∂ν))) :
    Tendsto (fun i => ∫ p in A, f (G i p) ∂P) l (𝓝 ((P.real A : ℂ) * ∫ x, f x ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b,hb,hbε,ht⟩ := hap (ε/4) (by positivity)
  have he : dist ((P.real A : ℂ) * ∫ x, b x ∂ν) ((P.real A : ℂ) * ∫ x, f x ∂ν) ≤ ε/4 := by
    rw [dist_comm,dist_eq_norm,← mul_sub,norm_mul,← integral_sub hf hb]
    have hc : ‖(P.real A : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      ((norm_integral_le_integral_norm _).trans hbε)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi
  exact (dist_triangle4 _ _ _ _).trans_lt (show
    dist (∫ p in A, f (G i p) ∂P) (∫ p in A, b (G i p) ∂P) +
    dist (∫ p in A, b (G i p) ∂P) ((P.real A : ℂ) * ∫ x, b x ∂ν) +
    dist ((P.real A : ℂ) * ∫ x, b x ∂ν) ((P.real A : ℂ) * ∫ x, f x ∂ν) < ε from by
      have h₁ := (integral_error (hG i) A hA hf hb).trans hbε
      linarith)

end IGBlueprint.Lib.N24_4
