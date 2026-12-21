import IGBlueprint.Lib.N21_3CoherentContinuity
import IGBlueprint.Lib.N21_3CoherentLocal
import IGBlueprint.Lib.N21_3ItoFVAppend
import IGBlueprint.Lib.N21_3KPath
import IGBlueprint.Lib.N21_3KRead
import IGBlueprint.Lib.N29_4DriverBound
import IGBlueprint.Lib.N29_4ForceWindow
import IGBlueprint.Lib.N29_4InfiniteCapacity
import IGBlueprint.Lib.N29_4InitialCollider
import IGBlueprint.Lib.N29_4LocalWindowFamily
import IGBlueprint.Lib.N29_4OrdinaryContinue
import IGBlueprint.Lib.N29_4ReferenceLaw
import IGBlueprint.Lib.N29_4RemoveEnds
import IGBlueprint.Lib.N29_4WindowLaw
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_1ActiveTransitionGeometry
import IGBlueprint.Lib.N4_1LaunchPhysicalTransition

#print axioms IGBlueprint.Lib.N21_3.continuous_cut_of_coherent
#print axioms IGBlueprint.Lib.N21_3.continuous_X_of_admissible
#print axioms IGBlueprint.Lib.N21_3.exists_local_old_path
#print axioms IGBlueprint.Lib.N21_3.martingale_mul_initial_bdd
#print axioms IGBlueprint.Lib.N21_3.ItoData_append_fv
#print axioms IGBlueprint.Lib.N21_3.continuous_kCoef_of_admissible
#print axioms IGBlueprint.Lib.N21_3.exists_kCoef_path_event
#print axioms IGBlueprint.Lib.N21_3.exists_measurable_seq_limit
#print axioms IGBlueprint.Lib.N21_3.exists_kCoef_read
#print axioms IGBlueprint.Lib.N29_4.driverBound
#print axioms IGBlueprint.Lib.N29_4.measurableSet_driverBound
#print axioms IGBlueprint.Lib.N29_4.driverBound_iff
#print axioms IGBlueprint.Lib.N29_4.driverBound_tail
#print axioms IGBlueprint.Lib.N29_4.actual_prefix_bound
#print axioms IGBlueprint.Lib.N29_4.actual_force_window
#print axioms IGBlueprint.Lib.N29_4.physicalBound
#print axioms IGBlueprint.Lib.N29_4.measurableSet_physicalBound
#print axioms IGBlueprint.Lib.N29_4.physicalBound_iff
#print axioms IGBlueprint.Lib.N29_4.measure_le_of_exhaustion
#print axioms IGBlueprint.Lib.N29_4.infinite_capacity_of_local_window_family
#print axioms IGBlueprint.Lib.N29_4.initial_collider_sum
#print axioms IGBlueprint.Lib.N29_4.initial_collider_ne
#print axioms IGBlueprint.Lib.N29_4.small_driver_colliderNe
#print axioms IGBlueprint.Lib.N29_4.exterior_driver_adapted_version
#print axioms IGBlueprint.Lib.N29_4.ordinary_local_window_family
#print axioms IGBlueprint.Lib.N29_4.positive_stop_patch
#print axioms IGBlueprint.Lib.N29_4.ordinary_continue
#print axioms IGBlueprint.Lib.N29_4.measurable_driveW
#print axioms IGBlueprint.Lib.N29_4.measurable_driveLife
#print axioms IGBlueprint.Lib.N29_4.measurableSet_driveContinuous
#print axioms IGBlueprint.Lib.N29_4.reference_driving_law
#print axioms IGBlueprint.Lib.N29_4.remove_zero_ends
#print axioms IGBlueprint.Lib.N29_4.goodWord_remove_zero_ends
#print axioms IGBlueprint.Lib.N29_4.ordinary_window_law
#print axioms IGBlueprint.Lib.N4_1.physical_segment_trace_inner
#print axioms IGBlueprint.Lib.N4_1.trace_map_compact
#print axioms IGBlueprint.Lib.N4_1.finite_stage_trace
#print axioms IGBlueprint.Lib.N4_1.physical_record_trace
#print axioms IGBlueprint.Lib.N4_1.active_transition_of_physical_charts
#print axioms IGBlueprint.Lib.N4_1.launch_physical_transition
#print axioms IGBlueprint.Lib.N4_1.outer_closed_off_edge
