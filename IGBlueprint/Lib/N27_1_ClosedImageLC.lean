import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1, card 62: a Hausdorff image of a compact locally connected space. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem ClosedImageLC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] [LocallyConnectedSpace X]
    {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f) :
    LocallyConnectedSpace Y :=
  (hf.isClosedMap.isQuotientMap hf hs).isCoinducing.locallyConnectedSpace

end IGBlueprint.Lib.N27_1
