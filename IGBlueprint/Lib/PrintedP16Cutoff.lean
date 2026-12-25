import IGBlueprint.Lib.PrintedP16CutoffK4
import IGBlueprint.Lib.PrintedP16CutoffK5
import IGBlueprint.Lib.PrintedP16CutoffB
import IGBlueprint.Lib.PrintedP16CutoffK6
import IGBlueprint.Lib.PrintedP16CutoffLabels
import IGBlueprint.Lib.PrintedP16CutoffClosing
import IGBlueprint.Lib.PrintedP16CutoffStep7
import IGBlueprint.Lib.PrintedP16CutoffStep8
import IGBlueprint.Lib.PrintedP16CutoffStep10

/-!
# Theorem 1.6: the components cut off by the path

`cutoffLaw_of_prescription` and `exists_cutoffLaw` are the two theorems of the statements file
without their premises `TheoremA` and `TheoremB`. Whole plane only. At a stopping time of the
record, on each component of the complement of the path which is not the outer one, the conditional
mean read in the disk is bounded and harmonic and has the data of the left and the right side of the
path, up to one constant in the lattice of `period`. Left and right are the labels of the marked
point. The conditional law of the field given the path is the hypothesis `PlanePrescription`; the
library proves it for one coupling, and `exists_cutoffLaw` is about that one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.PrintedIV.Cutoff

theorem k4 : K4 := k4_of k2

theorem restOff : RestOff := restOff_of k5

theorem closing : K6 := k6 k3 k4 k5 restOff

theorem step8 : Step8 := step8_of step7 labels

theorem step10 : Step10 := step10_of k5 closing closingEnd step8

/-- The arcs of the boundary of a component which is cut off. -/
theorem theoremA : TheoremA := theoremA_of closing labels

/-- The limit of the mean on a component which is cut off. -/
theorem theoremB : TheoremB := theoremB_of closing step8 step10

/-- Every coupling with the conditional law of the library has the stated mean on each component
which is cut off. -/
theorem cutoffLaw_of_prescription (p : Seed) (hp : p.good) (J : Measure (PlanePair p))
    (hJ : PlanePrescription p J) : CutoffLaw p J :=
  cutoff_of_AB theoremA theoremB p hp J hJ

/-- Such a coupling exists, with the law of the path and of the field. -/
theorem exists_cutoffLaw (p : Seed) (hp : p.good) :
    ∃ J : Measure (PlanePair p), Coupling J p.rayLaw (wpField p.r) ∧ CutoffLaw p J :=
  exists_cutoff_of_AB theoremA theoremB p hp

end IGBlueprint.PrintedIV.Cutoff
