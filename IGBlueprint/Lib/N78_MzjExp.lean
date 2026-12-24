import IGBlueprint.Lib.N78_MzjDec
import IGBlueprint.Lib.N78_KerFin
import IGBlueprint.Lib.N78_1FinOnc
import IGBlueprint.Lib.N78_1FinHru
import IGBlueprint.Lib.N78_1FinHdt
import IGBlueprint.Lib.N78_1FinPos

/-! Node 78.1: `ExperimentsEndWell` from `cross_law`, `means_exist`, `chambers_exist` and `positive`. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N78_Mzj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

theorem innerIndependent : InnerIndependent := fun p P J hp hP u hu hJ δ hδ e S D h hh hae K hK =>
  inner_of_pieces p P J hp hP u hu hJ δ hδ e S D h hh hae K hK

theorem trialMeas : TrialMeas := fun p P J hp hP u hu hJ e S δ hm hf D => trial_measurable p P J hp hP u hu hJ e S δ hm hf D

theorem experimentsEndWell_of_pieces (cross_law : CrossLaw) (means_exist : MeansExist) (chambers_exist : N78_Mhd.ChambersExist)
    (positive : E3.Positive) : ExperimentsEndWell :=
  experimentsEndWell_of_open source_exists trialMeas (decorLaw_of_pieces cross_law means_exist chambers_exist) onceStep heldRules
    (heldDetermines trialMeas) innerIndependent positive

end IGBlueprint.Lib.N78_Mzj
