import IGBlueprint.Lib.N78_MzjDom
import IGBlueprint.Lib.N78_1FinDcl

/-! Node 78.1: `decor_law` from `cross_law`, `means_exist` and `chambers_exist`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

theorem decorLaw_of_pieces (cross_law : CrossLaw) (means_exist : MeansExist) (chambers_exist : N78_Mhd.ChambersExist) : DecorLaw :=
  decorLaw_of (fun p P J hp hP u hu hJ e S δ hm hf D => trial_measurable p P J hp hP u hu hJ e S δ hm hf D)
    fun p P hp hP u hu => domination_of_pieces cross_law means_exist chambers_exist p P hp hP u hu

end IGBlueprint.Lib.N78_Mzj
