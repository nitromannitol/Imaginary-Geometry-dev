import IGBlueprint.S51BoundaryData
import IGBlueprint.S51TourData
import IGBlueprint.Lib.N51_2FinLoc

/-!
# Node 51.2: the statement

43.4 and 51.1 are not needed.  The only input is 35.3 (`Open35_3`), and `branching` is enough.

The steps, each proved in its own file:
* `N51_2FinEn*`, `N51_2FinLcl`, `N51_2FinChl`, `N51_2FinChr`, `N51_2FinCor`: the exit estimate for the first visit of a closed part of an arc;
* `N51_2FinLev`, `N51_2FinLvm`, `N51_2FinExd`, `N51_2FinExs`: the levels of a curve; one more level costs a factor `1/4`;
* `N51_2FinTrp`, `N51_2FinSid`: between two levels a branch stays on one side of its target;
* `N51_2FinFam`, `N51_2FinLdr`, `N51_2FinExp`: the groups of a finite family; high levels are rare for any number of targets;
* `N51_2FinAef`, `N51_2FinTal`: there is no infinite set of late exits on an arc;
* `N51_2FinTop`, `N51_2FinSfx`, `N51_2Fin`: countably many arcs are enough, and the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (boundaryTree)

/-- **51.2**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (e : BoundaryList) (U : Window) (a b : Sph)
    (f : SphereMap) (_hK : narrow K) (_hw : w.twoEnded K) (_he : e.good)
    (_hb : Bornology.IsBounded (points U)) (_hf : StripChart f (onSphere U) a b),
    ∀ᵐ g ∂w.field K, (boundaryTree K w e g).smallSuffixes (onSphere U) f

end IGBlueprint.Lib.N51_2Fin
