import IGBlueprint.Lib.N21_1DiskRestartFieldFiber
import IGBlueprint.Lib.N21_1DiskRestartFixedTail
import IGBlueprint.Lib.N21_1DiskRestartMeanAt
import IGBlueprint.Lib.N21_1DiskRestartParamConv
import IGBlueprint.Lib.N21_1DiskRestartParamEval
import IGBlueprint.Lib.N21_1DiskRestartParamFiber
import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N21_1DiskRestartReadEq
import IGBlueprint.Lib.N21_1DiskRestartTailLimit
import IGBlueprint.Lib.N21_1DiskRestartTailMean
import IGBlueprint.Lib.N21_1DiskRestartTestBound
import IGBlueprint.Lib.N21_1RestartGivenFiber
import IGBlueprint.Lib.N21_1RestartIndicator
import IGBlueprint.Lib.N4_1ActualSlabObserved
import IGBlueprint.Lib.N4_1BoundedStops
import IGBlueprint.Lib.N4_1CompactControl
import IGBlueprint.Lib.N4_1SlabControlBounds
import IGBlueprint.Lib.N4_1SlabControlProcess
import IGBlueprint.Lib.N4_1SlabLocalize
import IGBlueprint.Lib.N4_1SlabRestrict
import IGBlueprint.Lib.N4_1SpatialControlRead
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N5_3FullLawReduction
import IGBlueprint.Lib.N5_3IndependentKernel
import IGBlueprint.Lib.N5_3PairOrder
import IGBlueprint.Lib.N5_3RandomHolderPaste
import IGBlueprint.Lib.N5_3SampledBoth
import IGBlueprint.Lib.N5_3SampledOrder

#print axioms IGBlueprint.Lib.N21_1Pair.diskField_map_eq_of_char
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskRechart_field
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestart_fiberLaw
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskRestart_fixedTail
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskRestart_meanAt
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestart_paramConv
#print axioms IGBlueprint.Lib.N21_1Pair.ae_restart_validity
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskParam_eval
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskRestart_paramFiber
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskRestart_randomTest
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskRandomPairing
#print axioms IGBlueprint.Lib.N21_1Pair.restart_stoppedNoise_eq
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestart_predSum_eq
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestart_tail_limit
#print axioms IGBlueprint.Lib.N21_1Pair.disk_greenCov_sub_bound
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestartTail
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestartTail_sub
#print axioms IGBlueprint.Lib.N21_1Pair.diskRestartTail_energy_le
#print axioms IGBlueprint.Lib.N21_1Pair.ae_diskRestartTail_mean
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_diskTestEnergy
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskTest_boundedApprox
#print axioms IGBlueprint.Lib.N21_1Pair.given_of_fiberLaw
#print axioms IGBlueprint.Lib.N21_1Pair.restart_tendstoInMeasure_indicator
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.of_actual_chart
#print axioms IGBlueprint.Lib.N4_1.exists_exhausting_threshold_stops
#print axioms IGBlueprint.Lib.N4_1.adapted_compact_sup
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.variation_of_control
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_uniform_control_bounds
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.exists_control_process
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.ControlAt
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.ControlAt.mono
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.local_system_exhaustion
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.restrict
#print axioms IGBlueprint.Lib.N4_1.SharedSlab.Observed.restrict
#print axioms IGBlueprint.Lib.N4_1.measurable_chartVelocity_real
#print axioms IGBlueprint.Lib.N4_1.measurable_real_third_deriv
#print axioms IGBlueprint.Lib.N5_3.field_shift_of_diffBy
#print axioms IGBlueprint.Lib.N5_3.conditional_of_joint_eq
#print axioms IGBlueprint.Lib.N5_3.actual_reads_of_full_law
#print axioms IGBlueprint.Lib.N5_3.measurable_infinite_kernel
#print axioms IGBlueprint.Lib.N5_3.coordinateKernel
#print axioms IGBlueprint.Lib.N5_3.coordinateKernel_markov
#print axioms IGBlueprint.Lib.N5_3.compProd_coordinateKernel
#print axioms IGBlueprint.Lib.N5_3.sampled_pair_eq_of
#print axioms IGBlueprint.Lib.N5_3.rectangle_of_holder_conditionals
#print axioms IGBlueprint.Lib.N5_3.exists_random_holder_graph
#print axioms IGBlueprint.Lib.N5_3.sampled_both
#print axioms IGBlueprint.Lib.N5_3.given_dependent_output
#print axioms IGBlueprint.Lib.N5_3.sampled_order_of
