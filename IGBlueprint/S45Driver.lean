import IGBlueprint.LogDriving
import IGBlueprint.Lib.N45_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 45.1. Single continuous radial driving is unconditional.
A separator is specified in the two cases only. In the bounded
case its tested values on a dense set determine the extension. -/
theorem n45_1 (d : InwardLift) (hd : d.valid) :
    d.clock ∧ (∃! w, d.drives w) ∧
      ∀ w, d.drives w → d.readFromPast w ∧
        (d.openEnd ∨ d.boundedCase w → ∃! v, d.separator w v) := by
  exact Lib.N45_1Fin.n45_1 d hd

end IGBlueprint
