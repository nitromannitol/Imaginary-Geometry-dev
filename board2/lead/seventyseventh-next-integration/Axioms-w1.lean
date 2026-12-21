import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.N29_1OpeningMeanBase
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N30_2Around
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N4_1CapImageFill
import IGBlueprint.Lib.N25_6AbsoluteRestartRead
import IGBlueprint.Lib.N25_6Calibration
import IGBlueprint.Lib.N25_6MaxOrdinary
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N25_6Tested
import IGBlueprint.Lib.N25_6TubeHull

#print axioms IGBlueprint.Lib.PlaneTurn.before
#print axioms IGBlueprint.Lib.PlaneTurn.sub_star_ne
#print axioms IGBlueprint.Lib.N29_1.opening_inv_f_real
#print axioms IGBlueprint.Lib.N29_1.opening_full_disk
#print axioms IGBlueprint.Lib.N28_3.opening_inv_f_inside
#print axioms IGBlueprint.Lib.N29_1.opening_log_specs
#print axioms IGBlueprint.Lib.N29_1.opening_real_ratio_positive
#print axioms IGBlueprint.Lib.N29_1.opening_real_arguments
#print axioms IGBlueprint.Lib.N29_1.opening_pivot_spec
#print axioms IGBlueprint.Lib.N29_1.opening_real_gap
#print axioms IGBlueprint.Lib.N29_1.anchor_interval_sign
#print axioms IGBlueprint.Lib.N29_1.opening_real_mean_eq
#print axioms IGBlueprint.Lib.N29_1.connected_turn_constant
#print axioms IGBlueprint.Lib.N30_2Around.hprop_of_samples
#print axioms IGBlueprint.Lib.N30_2Around.E0
#print axioms IGBlueprint.Lib.N30_2Around.energy_of_tsupport
#print axioms IGBlueprint.Lib.N30_2Around.S
#print axioms IGBlueprint.Lib.N30_2Around.c
#print axioms IGBlueprint.Lib.N30_2Around.dualNormSq_eq
#print axioms IGBlueprint.Lib.N30_2Around.E0_translate
#print axioms IGBlueprint.Lib.N30_2Around.tsupport_translate
#print axioms IGBlueprint.Lib.N30_2Around.mem_S_translate
#print axioms IGBlueprint.Lib.N30_2Around.integral_testMeasPos
#print axioms IGBlueprint.Lib.N30_2Around.testMeasPos_translate_apply
#print axioms IGBlueprint.Lib.N30_2Around.admissible_translate
#print axioms IGBlueprint.Lib.N30_2Around.zbAdmissible_translate
#print axioms IGBlueprint.Lib.N30_2Around.points_around
#print axioms IGBlueprint.Lib.N30_2Around.harmonicAt_comp_add_const
#print axioms IGBlueprint.Lib.N30_2Around.properData_around
#print axioms IGBlueprint.Lib.N4_1.cap_image_fill
#print axioms IGBlueprint.Lib.N4_1.cap_image_jordan
#print axioms IGBlueprint.Lib.N25_6.selected_stop_physical
#print axioms IGBlueprint.Lib.N25_6.raw_exterior_rechart
#print axioms IGBlueprint.Lib.N25_6.unforced_lifted_calibration
#print axioms IGBlueprint.Lib.N25_6.maximal_ordinary_levels
#print axioms IGBlueprint.Lib.N25_6.atClock_ordinary_lift
#print axioms IGBlueprint.Lib.N25_6.maximal_ordinary_from_exhaustion
#print axioms IGBlueprint.Lib.N25_6.ordinary_seed_good
#print axioms IGBlueprint.Lib.N25_6.proper_seed_steps
#print axioms IGBlueprint.Lib.N25_6.tested_of_equivalent
#print axioms IGBlueprint.Lib.N25_6.corridor_comparison
#print axioms IGBlueprint.Lib.N25_6.tested_equiv
#print axioms IGBlueprint.Lib.N25_6.fill_closed_cap
#print axioms IGBlueprint.Lib.N25_6.tube_target_survives
