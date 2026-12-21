import IGBlueprint.Lib.N4_1BoundaryAffine
import IGBlueprint.Lib.N4_1BufferedInverse
import IGBlueprint.Lib.N4_1ClosedApprox
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N4_1ClosedSeparation
import IGBlueprint.Lib.N4_1CommonBankImage
import IGBlueprint.Lib.N4_1CommonInitialChart
import IGBlueprint.Lib.N4_1CommonTargetWords
import IGBlueprint.Lib.N4_1CommonWord
import IGBlueprint.Lib.N4_1ControlSuccess
import IGBlueprint.Lib.N4_1DirectedCapacity
import IGBlueprint.Lib.N4_1DirectedRead
import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_1InitialRealChart
import IGBlueprint.Lib.N4_1InverseCollar
import IGBlueprint.Lib.N4_1InverseStage
import IGBlueprint.Lib.N4_1InverseTrace
import IGBlueprint.Lib.N4_1LaunchInverse
import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1MappedApprox
import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1RecordPoisson
import IGBlueprint.Lib.N4_1ReferenceCap
import IGBlueprint.Lib.N4_1ReferenceCapStop
import IGBlueprint.Lib.N4_1ReferenceClosed
import IGBlueprint.Lib.N4_1ReferenceInverse
import IGBlueprint.Lib.N4_1ReferenceObservation
import IGBlueprint.Lib.N4_1ReferenceOriginalRead
import IGBlueprint.Lib.N4_1RelativeImage
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_1StoppedRecordRead
import IGBlueprint.Lib.N4_1StoppedThrough
import IGBlueprint.Lib.N4_1TargetInverse
import IGBlueprint.Lib.N4_1TargetWallLimit
import IGBlueprint.Lib.N4_1TiltedRegionTrades

#print axioms IGBlueprint.Lib.N4_1.reflected_real_interval
#print axioms IGBlueprint.Lib.N4_1.initialRealChart_zero
#print axioms IGBlueprint.Lib.N4_1.initialRealChart_order
#print axioms IGBlueprint.Lib.N4_1.common_bank_image
#print axioms IGBlueprint.Lib.N4_1.boundary_affine_of_tendsto
#print axioms IGBlueprint.Lib.N4_1.centered_affine_values
#print axioms IGBlueprint.Lib.N4_1.stopped_force_read
#print axioms IGBlueprint.Lib.N4_1.record_innovation_of_stopped_driver
#print axioms IGBlueprint.Lib.N4_1.measurable_record_innovation
#print axioms IGBlueprint.Lib.N4_1.measurable_record_poisson
#print axioms IGBlueprint.Lib.N4_1.record_poisson_eq
#print axioms IGBlueprint.Lib.N4_1.measurableSet_successfulRecord
#print axioms IGBlueprint.Lib.N4_1.successfulRecord_iff
#print axioms IGBlueprint.Lib.N4_1.eventual_successfulRecord
#print axioms IGBlueprint.Lib.N4_1.early_recordControlStop
#print axioms IGBlueprint.Lib.N4_1.successfulRecord_agrees
#print axioms IGBlueprint.Lib.N4_1.exact_recordControlStops
#print axioms IGBlueprint.Lib.N4_1.tilted_region_trades
#print axioms IGBlueprint.Lib.N4_1.intervalIntegral_pos_of_ae_interior
#print axioms IGBlueprint.Lib.N4_1.closed_force_cross_sep
#print axioms IGBlueprint.Lib.N4_1.closed_state_good_or_threshold
#print axioms IGBlueprint.Lib.N4_1.finite_closed_simple_approx
#print axioms IGBlueprint.Lib.N4_1.mapped_simple_approx
#print axioms IGBlueprint.Lib.N4_1.mapped_loewner_of_simple_approx
#print axioms IGBlueprint.Lib.N4_1.compact_inverse_collar
#print axioms IGBlueprint.Lib.N4_1.relative_image_halfball
#print axioms IGBlueprint.Lib.N4_1.buffered_inverse_collar
#print axioms IGBlueprint.Lib.N4_1.targetChange_differentiableAt
#print axioms IGBlueprint.Lib.N4_1.targetChartDomain_open
#print axioms IGBlueprint.Lib.N4_1.targetInitialChart_local
#print axioms IGBlueprint.Lib.N4_1.target_initial_inverse
#print axioms IGBlueprint.Lib.N4_1.targetChange_hull
#print axioms IGBlueprint.Lib.N4_1.protected_chart_filling
#print axioms IGBlueprint.Lib.N4_1.launch_initial_chart_data
#print axioms IGBlueprint.Lib.N4_1.launch_initial_inverse
#print axioms IGBlueprint.Lib.N4_1.inverse_trace_driver
#print axioms IGBlueprint.Lib.N4_1.stage_of_real_clock
#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_raw
#print axioms IGBlueprint.Lib.N4_1.finite_stage_path_of_clock
#print axioms IGBlueprint.Lib.N4_1.reference_closed_trace
#print axioms IGBlueprint.Lib.N4_1.reference_inverse_stage
#print axioms IGBlueprint.Lib.N4_1.target_wall_limit
#print axioms IGBlueprint.Lib.N4_1.common_image_word_law
#print axioms IGBlueprint.Lib.N4_1.common_initial_chart
#print axioms IGBlueprint.Lib.N4_1.common_target_words
#print axioms IGBlueprint.Lib.N4_1.directed_eta_eq_before_end
#print axioms IGBlueprint.Lib.N4_1.directed_life_eta_eq_of_path_eq
#print axioms IGBlueprint.Lib.N4_1DirectedRead.exists_directed_stage_read
#print axioms IGBlueprint.Lib.N4_1DirectedRead.exists_directed_driver_read
#print axioms IGBlueprint.Lib.N4_1.actualStoppedStage_W
#print axioms IGBlueprint.Lib.N4_1.actualStoppedStage_life
#print axioms IGBlueprint.Lib.N4_1.generated_actualStoppedStage
#print axioms IGBlueprint.Lib.N4_1.exists_stopped_record_read
#print axioms IGBlueprint.Lib.N4_1.launch_segment_map_spec
#print axioms IGBlueprint.Lib.N4_1.measurable_launchRecordMap
#print axioms IGBlueprint.Lib.N4_1.launchRecordMap_segment
#print axioms IGBlueprint.Lib.N4_1.stopped_through_eq
#print axioms IGBlueprint.Lib.N4_1.exists_launch_record_read
#print axioms IGBlueprint.Lib.N4_1.launchClosedCap_pt
#print axioms IGBlueprint.Lib.N4_1.launchCapEdge_subset
#print axioms IGBlueprint.Lib.N4_1.launchCapEdge_pt
#print axioms IGBlueprint.Lib.N4_1.isCompact_launchCapEdge
#print axioms IGBlueprint.Lib.N4_1.launch_cap_local_ball
#print axioms IGBlueprint.Lib.N4_1.image_cap_local_ball
#print axioms IGBlueprint.Lib.N4_1.relative_cap_stay
#print axioms IGBlueprint.Lib.N4_1.finite_reference_cap_stop
#print axioms IGBlueprint.Lib.N4_1.cap_root_off_edge
#print axioms IGBlueprint.Lib.N4_1.launch_edge_root_off
#print axioms IGBlueprint.Lib.N4_1.reference_image_geometry
#print axioms IGBlueprint.Lib.N4_1.reference_image_stop
#print axioms IGBlueprint.Lib.N4_1.target_physical_chart
#print axioms IGBlueprint.Lib.N4_1.measurable_compactCurveRead
#print axioms IGBlueprint.Lib.N4_1.measurable_referenceRecord
#print axioms IGBlueprint.Lib.N4_1.referenceRecord_exact
#print axioms IGBlueprint.Lib.N4_1.map_ofFun_closed
#print axioms IGBlueprint.Lib.N4_1.trace_ofFun_closed
#print axioms IGBlueprint.Lib.N4_1.reference_original_stage
