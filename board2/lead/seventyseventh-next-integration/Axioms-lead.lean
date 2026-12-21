import IGBlueprint.Lib.N42_1ActiveConclude
import IGBlueprint.Lib.N28_1GapVisit
import IGBlueprint.Lib.N28_1RepeatStop
import IGBlueprint.Lib.N28_1VariableCap
import IGBlueprint.Lib.N28_1StationaryEarly
import IGBlueprint.Lib.N28_1CleanExterior
import IGBlueprint.Lib.N28_1AntipodalSlit
import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N28_1BankState
import IGBlueprint.Lib.N42_1AdvanceField
import IGBlueprint.Lib.N28_1LaunchFiber
import IGBlueprint.Lib.N28_1ClosedAccess
import IGBlueprint.Lib.N42_1ActiveTests
import IGBlueprint.Lib.N42_1ConnectorHeights
import IGBlueprint.Lib.N42_1ConnectorOpen
import IGBlueprint.Lib.N42_1InitialGeometry
import IGBlueprint.Lib.N28_1JordanGeom
import IGBlueprint.Lib.N30_1RayLoops

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.given_on_finite_record
#print axioms IGBlueprint.Lib.N28_1GapVisit.measurableSet_piVisit
#print axioms IGBlueprint.Lib.N28_1GapVisit.piVisit_spec
#print axioms IGBlueprint.Lib.N28_1GapVisit.ae_reciprocal_piVisit
#print axioms IGBlueprint.Lib.N28_1GapVisit.ae_plane_visits_pi
#print axioms IGBlueprint.Lib.N28_1GapVisit.gapRead
#print axioms IGBlueprint.Lib.N28_1GapVisit.piVisit
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_bounds
#print axioms IGBlueprint.Lib.N28_1RepeatStop.exists_firstRepeatBy_of_noninjective
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_of_noninjective
#print axioms IGBlueprint.Lib.N28_1RepeatStop.firstRepeatBy_unique
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_eq_of_first
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop_le_iff
#print axioms IGBlueprint.Lib.N28_1RepeatStop.recordStop_repeatStop
#print axioms IGBlueprint.Lib.N28_1RepeatStop.FirstRepeatBy
#print axioms IGBlueprint.Lib.N28_1RepeatStop.repeatStop
#print axioms IGBlueprint.Lib.N28_1VariableCap.recordStop_repeatStop_variable
#print axioms IGBlueprint.Lib.N28_1StationaryEarly.early_of_stationary_stop
#print axioms IGBlueprint.Lib.N28_1CleanExterior.unboundedComp_union_of_inside
#print axioms IGBlueprint.Lib.N28_1CleanExterior.preconnected_stem
#print axioms IGBlueprint.Lib.N28_1CleanExterior.clean_exterior
#print axioms IGBlueprint.Lib.N28_1AntipodalSlit.ae_antipodal_slit
#print axioms IGBlueprint.Lib.N28_1AntipodalSlit.ae_antipodal_gap_zero
#print axioms IGBlueprint.Lib.N28_1TipCode.tipCode
#print axioms IGBlueprint.Lib.N28_1TipCode.measurable_tipCode
#print axioms IGBlueprint.Lib.N28_1TipCode.tipCode_eq
#print axioms IGBlueprint.Lib.N28_1TipCode.ae_tipCode_eq
#print axioms IGBlueprint.Lib.N28_1TipCode.segment
#print axioms IGBlueprint.Lib.N28_1TipCode.measurable_segment
#print axioms IGBlueprint.Lib.N28_1TipCode.segment_noninjective_iff
#print axioms IGBlueprint.Lib.N28_1TipCode.repeatEvent
#print axioms IGBlueprint.Lib.N28_1TipCode.measurableSet_repeatEvent
#print axioms IGBlueprint.Lib.N28_1BankState.hits
#print axioms IGBlueprint.Lib.N28_1BankState.BankState
#print axioms IGBlueprint.Lib.N28_1BankState.bank_zero
#print axioms IGBlueprint.Lib.N28_1BankState.bank_arc_avoids
#print axioms IGBlueprint.Lib.N28_1BankState.retained_of_bank
#print axioms IGBlueprint.Lib.N42_1AdvanceField.recField_shift
#print axioms IGBlueprint.Lib.N42_1AdvanceField.field_shift_finite
#print axioms IGBlueprint.Lib.N42_1AdvanceField.turned_shift_eq
#print axioms IGBlueprint.Lib.N42_1AdvanceField.turned_field_map
#print axioms IGBlueprint.Lib.N42_1AdvanceField.walk_fiber_map
#print axioms IGBlueprint.Lib.N28_1LaunchFiber.finite_access_of_simple
#print axioms IGBlueprint.Lib.N28_1LaunchFiber.ae_no_launch_through_simple
#print axioms IGBlueprint.Lib.N28_1ClosedAccess.closing_access_subsingleton
#print axioms IGBlueprint.Lib.N28_1ClosedAccess.no_physical_return
#print axioms IGBlueprint.Lib.N42_1ActiveTests.transport_test
#print axioms IGBlueprint.Lib.N42_1ConnectorHeights.rear_of_side_change
#print axioms IGBlueprint.Lib.N42_1ConnectorHeights.connector_readings
#print axioms IGBlueprint.Lib.N42_1ConnectorOpen.finite_connector_open
#print axioms IGBlueprint.Lib.N42_1ConnectorOpen.connector_interval_ray
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_chart
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_trace
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_profile
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_origin
#print axioms IGBlueprint.Lib.N42_1InitialGeometry.initial_heights
#print axioms IGBlueprint.Lib.N30_1RayLoops.isJordanCurve_image_loop
#print axioms IGBlueprint.Lib.N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut
#print axioms IGBlueprint.Lib.N30_1RayLoops.closes_jordan
