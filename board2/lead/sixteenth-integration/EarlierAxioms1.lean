import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N21_2Canonical
import IGBlueprint.Lib.N21_2ChartRead
import IGBlueprint.Lib.N21_2ChartTermStep
import IGBlueprint.Lib.N21_2CommonMean
import IGBlueprint.Lib.N21_2CutChar
import IGBlueprint.Lib.N21_2CutClosure
import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.Lib.N21_2CutOrder
import IGBlueprint.Lib.N21_2CutUnique
import IGBlueprint.Lib.N21_2DiscLogSmall
import IGBlueprint.Lib.N21_2DiskUnique
import IGBlueprint.Lib.N21_2EarlyCov
import IGBlueprint.Lib.N21_2EarlyGreen
import IGBlueprint.Lib.N21_2EarlyMean
import IGBlueprint.Lib.N21_2EarlyPhysical
import IGBlueprint.Lib.N21_2EarlyScale
import IGBlueprint.Lib.N21_2EntranceWindow
import IGBlueprint.Lib.N21_2ExteriorSew
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2FiniteChar
import IGBlueprint.Lib.N21_2GapCompare
import IGBlueprint.Lib.N21_2GivenIntegral
import IGBlueprint.Lib.N21_2GivenMix
import IGBlueprint.Lib.N21_2GivenUnique
import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N21_2GreenTransport
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N21_2InwardRest
import IGBlueprint.Lib.N21_2JointRead
import IGBlueprint.Lib.N21_2KernelLive
import IGBlueprint.Lib.N21_2KernelTurn
import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_2LiftCoupling
import IGBlueprint.Lib.N21_2LogIntegrable
import IGBlueprint.Lib.N21_2LogRead
import IGBlueprint.Lib.N21_2MeasureLimit
import IGBlueprint.Lib.N21_2OldBand
import IGBlueprint.Lib.N21_2OldCompare
import IGBlueprint.Lib.N21_2OldOrder

#print axioms IGBlueprint.Lib.N21_2.anchorField_congr
#print axioms IGBlueprint.Lib.N21_2.anchorField_mem
#print axioms IGBlueprint.Lib.N21_2.anchorField_unique
#print axioms IGBlueprint.Lib.N21_2.anchorLift_reduce
#print axioms IGBlueprint.Lib.N21_2.fieldCongr_equivalence_window
#print axioms IGBlueprint.Lib.N21_2.measurable_anchorField
#print axioms IGBlueprint.Lib.N21_2.measurable_anchorLift
#print axioms IGBlueprint.Lib.N21_2.reduce_anchorLift
#print axioms IGBlueprint.Lib.N21_2.reduce_eq_iff_window
#print axioms IGBlueprint.Lib.N21_2.shift_apply_window
#print axioms IGBlueprint.Lib.N21_2.shift_shift_window
#print axioms IGBlueprint.Lib.N21_2.shift_zero_window
#print axioms IGBlueprint.Lib.N21_2.anchorField_restrict
#print axioms IGBlueprint.Lib.N21_2.character_reduce_window
#print axioms IGBlueprint.Lib.N21_2.mass_asTest
#print axioms IGBlueprint.Lib.N21_2.measurable_rep_window
#print axioms IGBlueprint.Lib.N21_2.part_reduce
#print axioms IGBlueprint.Lib.N21_2.rep_reduce_window
#print axioms IGBlueprint.Lib.N21_2.rep_spec_window
#print axioms IGBlueprint.Lib.N21_2.restrict_shift
#print axioms IGBlueprint.Lib.N21_2.unitTest_mass_of_exists
#print axioms IGBlueprint.Lib.N21_2.rayLaw_canonical
#print axioms IGBlueprint.Lib.N21_2.exists_measurable_recipInverse
#print axioms IGBlueprint.Lib.N21_2.hull_of_generated_eq
#print axioms IGBlueprint.Lib.N21_2.measurable_hull_of_generated
#print axioms IGBlueprint.Lib.N21_2.measurable_recipChart_joint
#print axioms IGBlueprint.Lib.N21_2.measurable_recipChart_of_generated
#print axioms IGBlueprint.Lib.N21_2.chartTerm_inverse_step
#print axioms IGBlueprint.Lib.N21_2.exists_common_disk_mean
#print axioms IGBlueprint.Lib.N21_2.plane_cut_char
#print axioms IGBlueprint.Lib.N21_2.cut_closure_lower
#print axioms IGBlueprint.Lib.N21_2.cut_closure_upper
#print axioms IGBlueprint.Lib.N21_2.cut_mem_closure_old
#print axioms IGBlueprint.Lib.N21_2.given_of_compProd_ae
#print axioms IGBlueprint.Lib.N21_2.lift_given_joint
#print axioms IGBlueprint.Lib.N21_2.old_cut_strict_order
#print axioms IGBlueprint.Lib.N21_2.old_cut_weak_order
#print axioms IGBlueprint.Lib.N21_2.plane_cut_joint_unique
#print axioms IGBlueprint.Lib.N21_2.denQ_L_near_one
#print axioms IGBlueprint.Lib.N21_2.extLogs_uniform_small
#print axioms IGBlueprint.Lib.N21_2.disk_joint_unique_live
#print axioms IGBlueprint.Lib.N21_2.earlyCov_error
#print axioms IGBlueprint.Lib.N21_2.earlyCov_error_integrable
#print axioms IGBlueprint.Lib.N21_2.norm_inv_sub_inv_eq
#print axioms IGBlueprint.Lib.N21_2.earlyGreen_uniform
#print axioms IGBlueprint.Lib.N21_2.earlyMean_oscillation
#print axioms IGBlueprint.Lib.N21_2.reciprocal_harmonic_oscillation
#print axioms IGBlueprint.Lib.N21_2.earlyPhysical_mean
#print axioms IGBlueprint.Lib.N21_2.early_jCoord_uniform
#print axioms IGBlueprint.Lib.N21_2.jCoord_eq_cInv
#print axioms IGBlueprint.Lib.N21_2.earlyScale_deriv_bound
#print axioms IGBlueprint.Lib.N21_2.earlyScale_difference_bound
#print axioms IGBlueprint.Lib.N21_2.earlyScale_normalized
#print axioms IGBlueprint.Lib.N21_2.earlyScale_value_bound
#print axioms IGBlueprint.Lib.N21_2.anchor_restrict_entrance
#print axioms IGBlueprint.Lib.N21_2.entranceWindow_mono
#print axioms IGBlueprint.Lib.N21_2.entranceWindow_subset_exterior
#print axioms IGBlueprint.Lib.N21_2.entranceWindow_union
#print axioms IGBlueprint.Lib.N21_2.mass_entranceAnchor
#print axioms IGBlueprint.Lib.N21_2.mass_entranceAnchorAt
#print axioms IGBlueprint.Lib.N21_2.exterior_logs_inverse_step
#print axioms IGBlueprint.Lib.N21_2.asTest_apply_of_le
#print axioms IGBlueprint.Lib.N21_2.entrance_sequence_restrict
#print axioms IGBlueprint.Lib.N21_2.lift_entrance_field
#print axioms IGBlueprint.Lib.N21_2.restrictField_self
#print axioms IGBlueprint.Lib.N21_2.restrictField_trans
#print axioms IGBlueprint.Lib.N21_2.diskField_map_eq_of_char_finite
#print axioms IGBlueprint.Lib.N21_2.abs_gapDiff_antitone
#print axioms IGBlueprint.Lib.N21_2.integral_given_complex
#print axioms IGBlueprint.Lib.N21_2.given_compProd_mix
#print axioms IGBlueprint.Lib.N21_2.given_joint_unique
#print axioms IGBlueprint.Lib.N21_2.exists_good_plane_codes
#print axioms IGBlueprint.Lib.N21_2.greenGiven_transport_shift
#print axioms IGBlueprint.Lib.N21_2.initial_ordered
#print axioms IGBlueprint.Lib.N21_2.inward_atCut
#print axioms IGBlueprint.Lib.N21_2.measurableSet_circleOrdered
#print axioms IGBlueprint.Lib.N21_2.reciprocal_ordered
#print axioms IGBlueprint.Lib.N21_2.diskReduction_shift_turn
#print axioms IGBlueprint.Lib.N21_2.inward_rest_turn
#print axioms IGBlueprint.Lib.N21_2.jointDecode_jointRead
#print axioms IGBlueprint.Lib.N21_2.jointRead_eq_of_record
#print axioms IGBlueprint.Lib.N21_2.measurable_jointDecode
#print axioms IGBlueprint.Lib.N21_2.measurable_jointRead
#print axioms IGBlueprint.Lib.N21_2.disk_kernel_live
#print axioms IGBlueprint.Lib.N21_2.diskKernel_reciprocal_turn
#print axioms IGBlueprint.Lib.N21_2.lifted_harmonic_initial
#print axioms IGBlueprint.Lib.N21_2.reciprocal_harmonic_turn
#print axioms IGBlueprint.Lib.N21_2.reciprocal_strength
#print axioms IGBlueprint.Lib.N21_2.lift_coupling
#print axioms IGBlueprint.Lib.N21_2.integrable_test_log_prod
#print axioms IGBlueprint.Lib.N21_2.measurable_denL_of_generated
#print axioms IGBlueprint.Lib.N21_2.measurable_denQ_of_generated
#print axioms IGBlueprint.Lib.N21_2.measurable_extL_of_generated
#print axioms IGBlueprint.Lib.N21_2.measurable_extQ_of_generated
#print axioms IGBlueprint.Lib.N21_2.measurable_normalized_log
#print axioms IGBlueprint.Lib.N21_2.tendstoInMeasure_map_iff_ae
#print axioms IGBlueprint.Lib.N21_2.oldPoint_band
#print axioms IGBlueprint.Lib.N21_2.old_cut_contract
#print axioms IGBlueprint.Lib.N21_2.oldPoint_eq_of_start_eq
#print axioms IGBlueprint.Lib.N21_2.oldPoint_strict_order
