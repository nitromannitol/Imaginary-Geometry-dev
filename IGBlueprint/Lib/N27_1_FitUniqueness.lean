import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: two densities with the same integrals on the events of a set agree on it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem FitUniqueness {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Z} (hx : AEMeasurable X P)
    {D : Set Z} (hd : MeasurableSet D)
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (ht : ∀ B, MeasurableSet B → B ⊆ D →
      ∫⁻ ω in X ⁻¹' B, f (X ω) ∂P = ∫⁻ ω in X ⁻¹' B, g (X ω) ∂P) :
    ∀ᵐ ω ∂P, X ω ∈ D → f (X ω) = g (X ω) := by

  have h : f =ᵐ[(P.map X).restrict D] g := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg (fun B hB _ => ?_)
    rw [Measure.restrict_restrict hB, Measure.restrict_map_of_aemeasurable hx (hB.inter hd),
      lintegral_map' hf.aemeasurable hx.restrict, lintegral_map' hg.aemeasurable hx.restrict]
    exact ht (B ∩ D) (hB.inter hd) inter_subset_right
  exact ae_of_ae_map hx ((ae_restrict_iff' hd).1 h)

end IGBlueprint.Lib.N27_1
