import IGBlueprint.S69CopiesData
import IGBlueprint.S62ChordsData
import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N50_1FinDefs

/-!
# Node 69.2: the statement

The structures have the names of the shared main in the namespace of the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.SlitCopy (field chord marked calibrated)
export IGBlueprint.SlitJourney (orient base firstSlit resumes ofAccess)
export IGBlueprint (SlitCopy SlitJourney lowerFirstGenuine)
export IGBlueprint (radialTarget)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint.Lib.N50_1Fin (Open66_3)

section Rep

/-- **69.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g

end Rep

end IGBlueprint.Lib.N69_2Fin
