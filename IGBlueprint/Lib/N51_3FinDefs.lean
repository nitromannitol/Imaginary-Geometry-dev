import IGBlueprint.S51TourData
import IGBlueprint.S49FillData
import IGBlueprint.FusionCells
import IGBlueprint.BoundaryTour
import IGBlueprint.Lib.N51_1FinDefs

/-!
# Node 51.3: the statement, and the steps

The definitions which read them are those of 51.1 (`Lib/N51_1FinDefs.lean`: `boundaryTree`, `decodes`, `Fu.…`), of 49.2 (`rootFill`) and of
36.2 (`targetBranch`, `FillingGraph`, `physicalFilling`); the remaining ones are written again here.

Truth: the statement as typed needs `RootBlocks` (at the end of this file), which 49.2 as typed does not give. Inputs which are used:
`Open35_3`, `Stm49_2`, `N51_1Fin.Statement`, `N51_2Fin.Statement`. 43.4 is
used only through 51.2; the use of 2.6 in the source is replaced by the clause `miss` of `BTree`: with `twoEnded` a branch does not visit a
boundary point between its target and the closing, on the shore of the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (inserted)
export IGBlueprint (chordInsertions jordanFilling insertsInChord insertedFill tourInsertions toursBoundary treeFill)
export IGBlueprint.BoundaryTree (position)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch FillingGraph physicalFilling)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (rootFill)
export IGBlueprint.Lib.N49_2Fin (Stm49_2)
export IGBlueprint (boundaryTree)
export IGBlueprint.BoundaryTree (decodes)

open IGBlueprint.Lib.N51_1Fin

/-! ### The statement -/

/-- **51.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (_hK : narrow K) (_hw : w.twoEnded K),
    toursBoundary K w (treeFill K w) ∧
    (∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w) ∧
    (w.filling K → treeFill K w =ᵐ[w.field K] insertedFill K w)

/-- **The rooted fillings have blocks.** This is NOT an input of the blueprint as typed: `FillingGraph` asks for `blocks half`, and in each fused cell
the curve is `rootFill`, but `rooted` (49.2) has no clause about blocks. It becomes a part of 49.2 if this clause is added to `rooted`. -/
def RootBlocks : Prop := ∀ (K : ℝ) (s : Side), narrow K → ∀ᵐ h ∂s.rootLaw K, (rootFill K s h).blocks half

end IGBlueprint.Lib.N51_3Fin
