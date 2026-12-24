import IGBlueprint.Lib.N78_MzuBef
import IGBlueprint.Lib.N78_MylLaw
import IGBlueprint.Lib.N78_MxnEnd
import IGBlueprint.Lib.N78_Mxq
import IGBlueprint.Lib.N78_MvtFin
import IGBlueprint.Lib.N78_MufRoo

/-!
# Node 78.1, root of `cross_exists`: `cross_exists` from the texts of `cx_flow`, `cx_mass`, `cx_held`, `cx_cond`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- **`cross_exists` from the texts of `cx_flow`, `cx_mass`, `cx_held`, `cx_cond`.** -/
theorem cross_exists_of_fourC (hflow : N78_Muf.CxFlow) (hmass : CxMass) (hheld : CxHeld) (hcond : N78_Mzf.CxCond) : CrossExists := by
  intro p P hp hP u hu δ hm hf ht J hJ e S D htr j
  have h3 := hheld p P hp hP u hu δ hm hf ht J hJ e S D htr j
  have h1 := cx_term p P hp hP u hu δ hm hf ht J hJ e S D htr j targetChange h3
  have h2 := cx_split p P hp hP u hu δ hm hf ht J hJ e S D htr j h3 h1
  exact cross_of_flow hflow p P hp hP u hu δ hm hf ht J hJ e S D htr j h3 h1 h2
    (cx_restC p P hcond hmass N78_Mvt.linesValuedOnce hp hP u hu δ hm hf ht J hJ e S D htr j targetChange h3 h1 h2)

end IGBlueprint.E3
