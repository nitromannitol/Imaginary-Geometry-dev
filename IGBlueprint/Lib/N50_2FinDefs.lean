import IGBlueprint.S50ProperData
import IGBlueprint.S42OccupiedData
import IGBlueprint.Exceptional
import IGBlueprint.S68OrderData
import IGBlueprint.S48ConcatData
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N48_3FinDefs

/-!
# Node 50.2: the statement

The functions of a `Host` which read the plain filling or a chord with a random word are repeated here (`cut` … `resolved`), because ours
read `diskVersion`, `graphPath`, `sampleStage` where theirs read `jointDisk`, `jointGraph`, `criticalStage`. `Dev49_5`, `Dev48_4` are their
statements of 49.5 and 48.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Host (cut stage driver toV inD depth word field closing resolved)
export IGBlueprint (IntersectionHost criticalStage fourIntervals sampledHosts readsArms markedMerge sameReturnTails)
export IGBlueprint.IntersectionHost (wholeTarget actual)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch plainFill)
export IGBlueprint.Lib.N36_2Fin (Open35_3 Repaired36_2)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint (earlyBanks properProduct coverGraphs)
export IGBlueprint.Lib.N34_5Fin (Open34_4)
export IGBlueprint.Lib.N48_1Fin (pairG Dev48_1)
export IGBlueprint.Lib.N48_3Fin (Dev48_3)

section Rep

def pairedFill (K : ℝ) (g : HField) : Curve := ((plainFill K (reverseSigned K g)).map exchange).rev

theorem pairedFill_eq (K : ℝ) : pairedFill K = pairG K (plainFill K) := rfl

/-! ### The functions of a host -/

/-! ### The intersection host -/

/-- **50.2**. -/
def Statement : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H →
    earlyBanks K .bare u ∧ sampledHosts K ∧
    (∀ᵐ g ∂Word.bare.field K, ∃ B : IntersectionHost, actual B K u g)

/-! ### 49.5 and 48.4 -/

/-- **49.5**. -/
def Dev49_5 : Prop := ∀ (K : ℝ) (w : Word) (z : SeedList) (u : ℂ)
    (_hK : narrow K) (_hw : w = .bare ∨ w = criticalPair K)
    (_hz : inHalf z) (_hu : u ∈ H)
    (A : HField → BankPair) (_hBanks : ∀ i, earlyBanks K w (z i))
    (_hTail : (u ∈ range z ∧ readsArms K w u A) ∨ sameReturnTails K w z u A),
    earlyBanks K w u ∧ readsArms K w u A

end Rep

end IGBlueprint.Lib.N50_2Fin
