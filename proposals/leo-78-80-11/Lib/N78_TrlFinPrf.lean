import IGBlueprint.Lib.N78_TrlFinObs
import IGBlueprint.Lib.N77_5RayMeas

/-! Node 78.1. Taken over from `proposals/open-pieces/78.1/TrialProofs.lean.txt` of the other group, l. 6034 to 6075, with text and names unchanged,
over the common words `N78_1FinWrd`. The capacity prefix is measurable. -/

section
/-! `PrefixMeas` of the root of `trial_measurable` (node 78.1). The two files beside this one are the modules
`Lib/N77_5RayCode` and `Lib/N77_5RayMeas` with the import of the data module changed to that of the words. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode IGBlueprint.Lib.N77_5RayMeas

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-- The first path has the stub geometry. This is part of `geometry_ae` of the words (from node 77.2). -/
def GeometryAe : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂ P, x.1 ∈ properCurves ∧ stubGeometry x.1

theorem prefixMeas_of (hGeo : GeometryAe) : PrefixMeas := by
  intro p P hp hP s
  have : IsProbabilityMeasure P := hP.1
  have h := hGeo p P hp hP
  refine ⟨?_, ?_⟩
  · refine ((measurable_prefMap s).comp measurable_fst).aemeasurable.congr ?_
    filter_upwards [h] with x hx using prefMap_eq hx.1 hx.2 s
  · have hz : AEMeasurable (fun x : DirectedPair => pt (tipMap s x.1)) P :=
      (OnePoint.continuous_coe.measurable.comp ((measurable_tipMap s).comp measurable_fst)).aemeasurable
    have hc := aemeasurable_capMap P measurable_fst s h
    refine (nullMeasurableSet_once P measurable_fst hz hc).congr ?_
    filter_upwards [h] with x hx
    refine propext ?_
    change x.1.times (pt (tipMap s x.1)) = {capMap s x.1} ↔ singleTip x.1 s
    rw [tipMap_eq hx.1 hx.2, capMap_eq hx.1 hx.2]
    rfl


end IGBlueprint.E3
end
