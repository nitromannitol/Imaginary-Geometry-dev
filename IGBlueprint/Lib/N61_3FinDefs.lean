import IGBlueprint.S61CompareData
import IGBlueprint.Lib.N61_2FinDefs
import IGBlueprint.Lib.N50_2FinDefs

/-!
# Node 61.3: the statement

Inputs: `Open35_3`; of 50.2 the first clause (`Used50_2`, only `liftedGeometry` of the bare word); of 61.2 the first clause (`Used61_2`).
47.2, 51.1, 58.1 are not used.

The proof. At a cut at the time `t` the disc field after the cut has, given the past, the law of the disk kernel at the word `b` of the cut
(`N61_3FinGiv`), and the bare word at the cut is the word `b'` with one mark of the weight `K - 6` at the middle of the old arc.
* `N61_3FinDsc`, `N61_3FinCmp`: the comparison field `cmpF` is the field minus the difference of the means of `b` and `b'`, cut off outside a cap.
  Its law is equivalent to the law for `b'` (Cameron and Martin).
* `N61_3FinPth`: if the path up to the full fusion is in the cap, the two fields have the same path (4.1 for the chords, 35.3 for the change of
  the target, and the restart at the fusion).
* `N61_3FinCap`: every compact set off the old arc is in a cap.
* `N61_3FinTra`, `N61_3FinCnd`: both statements at the cut, for a measurable choice of the cap.
* `N61_3FinShp`: `properShape` does not depend on the opening angle, so 50.2 for rational targets is enough.
* The number of the cap at each rational time is chosen before the sample (Borel and Cantelli).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (midCut)
export IGBlueprint.OneCut (plainMatch)
export IGBlueprint (lateComparison)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint.Fusion (clearCut closingSegment)

/-! ### The statement -/

section Rep

/-- **61.3**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    ∃ G, lateComparison K w u G

/-- The part of 50.2 which is used. -/
def Used50_2 : Prop := ∀ (K : ℝ) (v : ℂ), narrow K → v ∈ H → liftedGeometry K .bare v

/-- The part of 61.2 which is used. -/
def Used61_2 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  ∀ᵐ g ∂w.field K, (Fusion.past (fusedAt K w g u)).finish ∈ half

theorem used50 (h : N50_2Fin.Statement) : Used50_2 := fun K v hK hv => (h K v hK hv).1.1

theorem used61 (h : N61_2Fin.Statement) : Used61_2 := fun K w u hK hw hu =>
  (h K w u hK hw hu).1.mono fun _ hg => hg.1

end Rep

end IGBlueprint.Lib.N61_3Fin
