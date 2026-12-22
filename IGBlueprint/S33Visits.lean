import IGBlueprint.S22
import IGBlueprint.S24Data
import IGBlueprint.Gauges
import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N33_2

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

/-- 33.2. The stopped sigma field, including all initial information,
marks the hull. The local decomposition is on the ambient field, conditional on
the stopped past and the residual mean. The survivor is known from the past alone. -/
theorem n33_2 (U : Window) (m : ℂ → ℝ) (hu : scDomain U) (hm : Harmonic (points U) m)
    (P : Measure Ω) (h : Ω → Fld U) (hh : GFF P h m)
    (e : Visits Ω Y) (he : e.valid U P) (ht : e.tested P h m)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F)
    (S : Ω → ℝ≥0∞) (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) ∧
    Recorded P hs.measurableSpace (e.atTime S) ∧
    ∃ M : Ω → Fld U,
      SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M := by
  exact Lib.N33_2.n33_2 U m hu hm P h hh e he ht F hf S hs hl

end IGBlueprint
