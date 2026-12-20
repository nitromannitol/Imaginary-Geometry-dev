import IGBlueprint.Lib.N23_1StationaryLawLift
import IGBlueprint.Lib.N23_1InvisibleRay
import IGBlueprint.Lib.N23_1Approximation
import IGBlueprint.Lib.N23_1Polarity
import IGBlueprint.Lib.N23_1RadialPolarity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint

/-- Every prefix of the actual whole-plane law has all three ordinary
geometric properties, including in the boundary-colliding regime. -/
theorem ae_ordinary_prefix_geometry {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ T : ℝ,
      (∀ s t, s < t → t ≤ T →
        ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
        ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s) ∧
      (∃ l : ℝ → ℂ, ContinuousOn l (Iic T) ∧ InjOn l (Iic T) ∧
        ∀ t ≤ T, Complex.exp (l t) = e.η t) ∧
      ∀ t ≤ T, e.η t ≠ 0 ∧ ∀ V, IsComp (e.prefixTo t).traceᶜ V →
        (∃ f, Extended f disc V) ∧ ∀ f, Extended f disc V →
          volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo t).visits (f (cpt θ))} = 0 := by
  filter_upwards [(IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp).2.1,ae_simple_logLift_rayLaw hp hq,
    ae_nonzero_rayLaw hp,ae_invisible_rayLaw hp hq] with e hg hl hn hi
  obtain ⟨l,hl,hl',he⟩ := hl
  intro T
  exact ⟨noCross_of_generated hg.1 T,⟨l,hl.continuousOn,hl'.injOn,fun t _ => he t⟩,fun t _ => ⟨hn t,hi t⟩⟩

end IGBlueprint.Lib.N23_1
