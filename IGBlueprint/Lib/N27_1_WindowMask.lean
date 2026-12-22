import IGBlueprint.Lib.N27_1_HitOpen
import IGBlueprint.Lib.N27_1_WindowCodeInj
import IGBlueprint.Lib.N27_1Decoder
import IGBlueprint.Lib.N3_2ChartGraph

/-! 27.1: the codes whose route window contains a given window form a Borel set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem WindowMask (V : Window) :
    MeasurableSet {p : HitCode | V ≤ hitObs p} := by
  have e : {p : HitCode | V ≤ hitObs p} = {p | ∀ z : points V, (z : ℂ) ∈ points (hitObs p)} := by
    ext p
    exact ⟨fun h z => h z.2, fun h z hz => h ⟨z, hz⟩⟩
  rw [e]
  have : LocallyCompactSpace (points V) := V.isOpen.locallyCompactSpace
  refine N3_2.all_open (p := fun (p : HitCode) (z : points V) => (z : ℂ) ∈ points (hitObs p)) ?_
  exact HitOpen.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end IGBlueprint.Lib.N27_1
