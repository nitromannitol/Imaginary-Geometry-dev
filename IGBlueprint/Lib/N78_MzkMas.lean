import IGBlueprint.Lib.N78_MylTxt
import IGBlueprint.Lib.N78_MxuFin
import IGBlueprint.Lib.N78_MylCho
import IGBlueprint.Lib.N78_Myp
import IGBlueprint.Lib.N78_Myr
import IGBlueprint.Lib.N78_MziEnd
import IGBlueprint.Lib.N78_MzdAsm

/-! # Node 78.1: `cx_mass` from the reading step alone -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3
open IGBlueprint.Lib

/-- **`CxMass`** from `ReadStepC joinedH`: the bound of the law, the capacity stop and the chord step are proved. -/
theorem cxMass_ofRead (hread : N78_Mzd.ReadStepC N78_Mzd.joinedH) : CxMass :=
  fun L p P hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS =>
    cx_mass_ofC p P N78_Mzi.worldStepH N78_Mxu.stopStep (IGBlueprint.E3.chordStepB_of_two N78_Myr.vanishStep N78_Myp.sameStep) hread L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS

end IGBlueprint.E3
