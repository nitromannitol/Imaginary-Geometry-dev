import IGBlueprint.Lib.N78_MweGat
import IGBlueprint.Lib.N78_MhgEvt

/-!
# Node 78.1: what is kept of the pair is measurable

**`keptMeas`**: `KeptMeas`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mwe
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Muf

/-- **What is kept of the pair is measurable.** -/
theorem keptMeas : KeptMeas := by
  intro p P hp hP u _ j k m
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨g, hg, he⟩ := gate_aem (measurable_pr j).aemeasurable (fine_pr hP j) m
  have h1 : AEMeasurable (fun x : DirectedPair => (pr x (!j)).after ((pr x (!j)).through {lensGate (pr x j) m})) P :=
    ⟨_, N78_Mhg.past_meas (measurable_pr (!j)) hg, he.mono fun x hx => by
      change lensGate (pr x j) m = g x at hx
      exact congrArg (fun q => (pr x (!j)).after ((pr x (!j)).through {q})) hx⟩
  exact (measurable_pr j).aemeasurable.prodMk ((N78_TrlFin.prefixMeas p P hp hP _).1.prodMk h1)

end IGBlueprint.Lib.N78_Mwe
