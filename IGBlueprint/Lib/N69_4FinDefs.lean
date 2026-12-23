import IGBlueprint.S69CopiesData
import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N69_2FinDefs
import IGBlueprint.Lib.N62_6FinDefs

/-!
# Node 69.4: the statement

What 69.1 and 69.2 already have is imported from their files (`N69_1Fin.pending`, `N69_1Fin.precedingRead`, `N69_2Fin.SlitJourney.ofAccess`).

Since `realized` is `gates ∧ seedSeam`, 69.4 contains 69.3: `three_of_four`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (programLift lowList)
export IGBlueprint.SlitCopy (run out)
export IGBlueprint.SlitJourney (atCopy piece passages junctions seedSeam gates realized)
export IGBlueprint (jointGraph)
export IGBlueprint.Lib.N47_2Fin (Open42_2)
export IGBlueprint.HitProgram (origin)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks)
export IGBlueprint.Lib.N50_1Fin (Open66_3)
export IGBlueprint.Lib.N62_6Fin (witness)
export IGBlueprint (pendingTests commonInterior beforeGenuine precedingRead)
export IGBlueprint.HitProgram (pending)
export IGBlueprint (SlitCopy SlitJourney)
export IGBlueprint (lowerFirstGenuine)

section Rep

/-- **69.3**. -/
def Statement69_3 : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H) (_hD : D.forProfile w u),
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), gates J D K w u g W

/-- **69.4**. -/
def Statement : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H) (_hD : D.forProfile w u),
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), realized J D K w u g W

/-- **69.4 contains 69.3.** -/
theorem three_of_four (h : Statement) : Statement69_3 := fun D K w u hK hw hu hD =>
  (h D K w u hK hw hu hD).mono fun _ h1 h2 => (h1 h2).imp fun _ h3 => h3.imp fun _ h4 => h4.1

end Rep

end IGBlueprint.Lib.N69_4Fin
