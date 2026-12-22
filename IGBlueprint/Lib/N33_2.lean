import IGBlueprint.Lib.N33_2_Survivor
import IGBlueprint.Lib.N33_2_Projection
import IGBlueprint.Lib.N33_2_GreenChart
import IGBlueprint.Lib.N33_2_MarkedSplit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2: the assembly. The statement is that of `IGBlueprint.n33_2`. -/

namespace IGBlueprint.Lib.N33_2

variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]

theorem n33_2 (U : Window) (m : ℂ → ℝ) (hu : scDomain U) (hm : Harmonic (points U) m)
    (P : Measure Ω) (h : Ω → Fld U) (hh : GFF P h m)
    (e : Visits Ω Y) (he : e.valid U P) (ht : e.tested P h m)
    (F : Filtration ℝ≥0 mΩ) (hf : e.usual P F)
    (S : Ω → ℝ≥0∞) (hs : IsStoppingTime F S) (hl : ∀ᵐ x ∂P, S x < e.T x) :
    ProjectionTest P hs.measurableSpace h m (points ∘ e.atTime S) ∧
    Recorded P hs.measurableSpace (e.atTime S) ∧
    ∃ M : Ω → Fld U,
      SplitMean (.proper U m) P (hs.measurableSpace ⊔ readSigma P M) h (e.atTime S) M := by
  letI : IsProbabilityMeasure P := hh.1
  have hr := Survivor U P e he F hf S hs hl
  have ht' := Projection U P e he F hf S hs hl m h hh ht hr
  have hw : ∀ᵐ x ∂P, e.atTime S x ≤ U := by
    filter_upwards [he.2, hl] with x hx hlt
    have heq := ENNReal.coe_toNNReal (ne_of_lt (lt_of_lt_of_le hlt le_top))
    exact (hx.2 (S x).toNNReal (by rwa [heq])).1
  exact ⟨ht', hr, MarkedSplit P U m h hs.measurableSpace (e.atTime S)
    hs.measurableSpace_le hw hr (GreenChart U hu) hm hh ht'⟩

end IGBlueprint.Lib.N33_2
