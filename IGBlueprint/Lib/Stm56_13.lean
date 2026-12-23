import IGBlueprint.S56ExamplesData
import IGBlueprint.S05

/-! The statement of node 56.13 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 56.13. -/
abbrev n56_13 : Prop :=
  ∀ (μ w v : ℝ) (hv : sidedStart v),
    twoAngle π = 1 ∧ lam 2 / chi 2 = π ∧
    ((2+2)*lam 8-period 2/2)/chi 2 = π ∧
    (∀ᵐ a ∂wpLaw 2 (-1) μ,
      let E := a.path.exactLevel ({0}ᶜ) 2
      E = ∅ ∧ dimH E = 0) ∧
    (let p := counterSource 8 2 μ
     ∀ᵐ h ∂wpField p.r,
       let X := (conicalPath 8 p h.rep).map expPacked
       let E := X.exactLevel (bankUnion p (sectorWalls p h.rep)) 2
       E.Nonempty ∧ E.Countable ∧ dimH E = 0) ∧
    ∀ᵐ a ∂OneRadial 8 2 (-μ) w v, a.firstCircle true = ∅ ∧
      (a.typeLevel false 2).Nonempty

end IGBlueprint.Lib.Stm
