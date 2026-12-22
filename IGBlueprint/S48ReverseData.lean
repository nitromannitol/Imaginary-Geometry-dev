import IGBlueprint.S57RootedData
import IGBlueprint.S70RangeData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def interiorCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) =>
    (stoppedArm K w (z i) g s).through (frontier half)

def tourTargets (K : ℝ) (w : Word) (v : Sph) (g : HField) :=
  (treeFill K w g,targetBranch K w v g)

end IGBlueprint
