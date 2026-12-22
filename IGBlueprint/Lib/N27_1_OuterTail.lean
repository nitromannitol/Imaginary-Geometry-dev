import IGBlueprint.Lib.N27_1Pieces2
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1
namespace Items

variable {s : ℝ} {b : PlaneRay}

/-- IG 27.1 piece 2.04: the exterior logarithm is eventually increasing. -/
theorem outerTail {ψ : ℂ → ℂ} (h : OuterLog b s ψ) :
    (∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re) ∧
    ∃ a : ℝ, 0 < a ∧ StrictMonoOn (fun r : ℝ => (ψ r).re) (Ici a) := by
  obtain ⟨hl, -, -, -, -, -, hder, -⟩ := h
  have hd := hl.1
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have hdpos : ∀ᶠ r : ℝ in atTop, 0 < (deriv ψ r).re := by
    have h1 := (Complex.continuous_re.tendsto 1).comp hder
    exact h1.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
  refine ⟨hdpos, ?_⟩
  have hrp : ∀ r : ℝ, 0 < r → (r:ℂ) ∈ rightHP := fun r hr => by
    show (0:ℝ) < (r:ℂ).re
    simpa using hr
  have hreD : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => (ψ r).re) (deriv ψ r).re r := by
    intro r hr
    exact ((hd _ (hrp r hr)).differentiableAt
      (hopen.mem_nhds (hrp r hr))).hasDerivAt.real_of_complex
  obtain ⟨a, ha⟩ := eventually_atTop.1 hdpos
  refine ⟨max a 1, lt_max_of_lt_right one_pos, ?_⟩
  have h1 : ∀ r ∈ Ici (max a 1), 0 < r := fun r hr =>
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun r hr => (hreD r (h1 r hr)).continuousAt.continuousWithinAt) fun r hr => ?_
  have hr' : r ∈ Ici (max a 1) := interior_subset hr
  rw [(hreD r (h1 r hr')).deriv]
  exact ha r ((le_max_left _ _).trans hr')

end Items
end IGBlueprint.Lib.N27_1.Q025
