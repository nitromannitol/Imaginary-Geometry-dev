import IGBlueprint.Lib.N42_1ConnectorLaw
import IGBlueprint.Lib.N76_1CircleKernel
import IGBlueprint.Lib.N76_1WeightedReader
import IGBlueprint.Lib.N76_1VagueLocal
import IGBlueprint.Lib.N42_1StepProgress
import IGBlueprint.Lib.N42_1Spec
import IGBlueprint.Lib.N42_1CutLawCongr
import IGBlueprint.Lib.N42_1UniformTermination
import IGBlueprint.S42Continuation

#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.shift_translate
#print axioms IGBlueprint.Lib.N42_1ConnectorLaw.connector_field_law
#print axioms IGBlueprint.Lib.N76_1CircleKernel.smooth_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.support_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.measurable_circle_convolution
#print axioms IGBlueprint.Lib.N76_1CircleKernel.measurable_guarded_pairing
#print axioms IGBlueprint.Lib.N76_1WeightedReader.measurable_weight
#print axioms IGBlueprint.Lib.N76_1WeightedReader.measurable_weight_integral
#print axioms IGBlueprint.Lib.N76_1VagueLocal.LocalVague
#print axioms IGBlueprint.Lib.N76_1VagueLocal.integrable_of_testFun
#print axioms IGBlueprint.Lib.N76_1VagueLocal.exists_localVague_of_tendsto
#print axioms IGBlueprint.Lib.N76_1VagueLocal.tendsto_of_approx
#print axioms IGBlueprint.Lib.N42_1StepProgress.flow_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.walk_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.step_index_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.step_rank_le
#print axioms IGBlueprint.Lib.N42_1StepProgress.progress_of_branches
#print axioms IGBlueprint.Lib.N42_1Spec.recordsOnly
#print axioms IGBlueprint.Lib.N42_1Spec.avoidsVertices
#print axioms IGBlueprint.Lib.N42_1Spec.heights
#print axioms IGBlueprint.Lib.N42_1Spec.works
#print axioms IGBlueprint.Lib.N42_1Spec.cutLaw
#print axioms IGBlueprint.Lib.N42_1CutLawCongr.cutLaw_congr
#print axioms IGBlueprint.Lib.N42_1UniformTermination.uniform_end
#print axioms IGBlueprint.Lib.N42_1UniformTermination.result_cutLaw

open IGBlueprint

example : Outward.recordsOnly = Lib.N42_1Spec.recordsOnly := rfl
example : Outward.heights = Lib.N42_1Spec.heights := rfl
example : Outward.avoidsVertices = Lib.N42_1Spec.avoidsVertices := rfl
example : Outward.works = Lib.N42_1Spec.works := rfl
example : Outward.cutLaw = Lib.N42_1Spec.cutLaw := rfl
