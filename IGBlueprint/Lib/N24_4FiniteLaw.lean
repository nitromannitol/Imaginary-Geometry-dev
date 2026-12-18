import IGBlueprint.Lib.N21_2Unique

/-! Arbitrary finite laws on the field quotient are determined by
their integrals against resonant characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
namespace IGBlueprint.Lib.N24_4
open N21_2

theorem finite_law {r : ℝ} (hr : 0 < r) {μ ν : Measure (WPField r)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ φ : PlaneTest, resonant r φ →
      (∫ x, x.character φ ∂μ) = ∫ x, x.character φ ∂ν) : μ = ν := by
  haveI : Fact (0 < r) := ⟨hr⟩
  rw [← map_rep_map_reduce hr μ, ← map_rep_map_reduce hr ν]
  refine congrArg (fun M => Measure.map _ M) (map_rep_eq_of_coords hr ?_)
  refine ext_of_restrict fun J => ?_
  apply ext_of_chi
  intro u n
  have hc : Measurable fun x : WPField r => coords r x.rep :=
    (measurable_coords r).comp (measurable_rep hr)
  have hj := measurable_proj (T := r) J
  rw [Measure.map_map hj hc,Measure.map_map hj hc,
    integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable,
    integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable]
  simp only [Function.comp_apply,chiFun_coords hr]
  exact h _ (resonant_chiTest hr J u n)

end IGBlueprint.Lib.N24_4
