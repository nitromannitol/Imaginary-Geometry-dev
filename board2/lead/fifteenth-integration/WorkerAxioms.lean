import IGBlueprint.Lib.N21_2CutChar
import IGBlueprint.Lib.N21_2CutUnique
import IGBlueprint.Lib.N21_2DiscLogSmall
import IGBlueprint.Lib.N21_2DiskUnique
import IGBlueprint.Lib.N21_2EarlyCov
import IGBlueprint.Lib.N21_2EarlyMean
import IGBlueprint.Lib.N21_2EarlyPhysical
import IGBlueprint.Lib.N21_2FieldSequence
import IGBlueprint.Lib.N21_2FiniteChar
import IGBlueprint.Lib.N21_2GivenIntegral
import IGBlueprint.Lib.N21_2GivenMix
import IGBlueprint.Lib.N21_2GivenUnique
import IGBlueprint.Lib.N21_2GreenTransport
import IGBlueprint.Lib.N21_2InwardRest
import IGBlueprint.Lib.N21_2JointRead
import IGBlueprint.Lib.N21_2KernelLive
import IGBlueprint.Lib.N21_2KernelTurn
import IGBlueprint.Lib.N21_2PastPull
import IGBlueprint.Lib.N21_2PhysicalChar
import IGBlueprint.Lib.N21_2PhysicalCut
import IGBlueprint.Lib.N21_2PhysicalSew
import IGBlueprint.Lib.N21_2PlaneRecordInjective
import IGBlueprint.Lib.N21_2PlaneRecordRead
import IGBlueprint.Lib.N21_2ReadTransport
import IGBlueprint.Lib.N21_2ReciprocalRead
import IGBlueprint.Lib.N21_2RecordCompare
import IGBlueprint.Lib.N21_2SequenceUnique
import IGBlueprint.Lib.N21_2TurnGeometry
import IGBlueprint.Lib.N21_2TurnGreen
import IGBlueprint.Lib.N21_2TurnMart
import IGBlueprint.Lib.N21_2TurnRead
import IGBlueprint.Lib.N4_1AmbientBlockFubini
import IGBlueprint.Lib.N4_1AmbientBlockIntegral
import IGBlueprint.Lib.N4_1AmbientBoundedIntegrand
import IGBlueprint.Lib.N4_1AmbientClockBracket
import IGBlueprint.Lib.N4_1AmbientClockChange
import IGBlueprint.Lib.N4_1AmbientClockCross
import IGBlueprint.Lib.N4_1AmbientClockIntegral
import IGBlueprint.Lib.N4_1AmbientMartingaleCut
import IGBlueprint.Lib.N4_1AmbientMeanClock
import IGBlueprint.Lib.N4_1AmbientPointIntegral
import IGBlueprint.Lib.N4_1AmbientPointLimit
import IGBlueprint.Lib.N4_1AmbientPoissonL1
import IGBlueprint.Lib.N4_1AmbientStopLimit
import IGBlueprint.Lib.N4_1ConditionalClosed
import IGBlueprint.Lib.N4_1ConditionalCovRead
import IGBlueprint.Lib.N4_1ConditionalRecord
import IGBlueprint.Lib.N4_1ConditionalStopIntegral
import IGBlueprint.Lib.N4_1ConditionalTerminalCharacter
import IGBlueprint.Lib.N4_1ConditionalTerminalCovRead
import IGBlueprint.Lib.N4_1ConditionalTerminalGreen
import IGBlueprint.Lib.N4_1ConditionalTerminalMean
import IGBlueprint.Lib.N4_1PairFieldActive
import IGBlueprint.Lib.N4_1PairFieldActiveLaw
import IGBlueprint.Lib.N5_3CellChart
import IGBlueprint.Lib.N5_3CellKinds
import IGBlueprint.Lib.N5_3CellMatchData
import IGBlueprint.Lib.N5_3Complete
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N5_3FixedPocketConditioning
import IGBlueprint.Lib.N5_3GapFieldLaw
import IGBlueprint.Lib.N5_3GapLawMatch
import IGBlueprint.Lib.N5_3MarkedBranch
import IGBlueprint.Lib.N5_3MarkedCellIndex
import IGBlueprint.Lib.N5_3MarkedCellRead
import IGBlueprint.Lib.N5_3MarkedCondition
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N5_3MarkedWordKernel
import IGBlueprint.Lib.N5_3MatchedCellLaw
import IGBlueprint.Lib.N5_3MatchedPairWindow
import IGBlueprint.Lib.N5_3PairPatchKernel
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_3RandomHolderPaste
import IGBlueprint.Lib.N5_3RecordRead
import IGBlueprint.Lib.N5_3SampledMarked

#print axioms IGBlueprint.Lib.N21_2.plane_cut_char
#print axioms IGBlueprint.Lib.N21_2.plane_cut_joint_unique
#print axioms IGBlueprint.Lib.N21_2.denQ_L_near_one
#print axioms IGBlueprint.Lib.N21_2.extLogs_uniform_small
#print axioms IGBlueprint.Lib.N21_2.disk_joint_unique_live
#print axioms IGBlueprint.Lib.N21_2.norm_inv_sub_inv_eq
#print axioms IGBlueprint.Lib.N21_2.earlyCov_error_integrable
#print axioms IGBlueprint.Lib.N21_2.earlyCov_error
#print axioms IGBlueprint.Lib.N21_2.reciprocal_harmonic_oscillation
#print axioms IGBlueprint.Lib.N21_2.earlyMean_oscillation
#print axioms IGBlueprint.Lib.N21_2.jCoord_eq_cInv
#print axioms IGBlueprint.Lib.N21_2.early_jCoord_uniform
#print axioms IGBlueprint.Lib.N21_2.earlyPhysical_mean
#print axioms IGBlueprint.Lib.N21_2.asTest_apply_of_le
#print axioms IGBlueprint.Lib.N21_2.restrictField_trans
#print axioms IGBlueprint.Lib.N21_2.restrictField_self
#print axioms IGBlueprint.Lib.N21_2.entrance_sequence_restrict
#print axioms IGBlueprint.Lib.N21_2.lift_entrance_field
#print axioms IGBlueprint.Lib.N21_2.diskField_map_eq_of_char_finite
#print axioms IGBlueprint.Lib.N21_2.integral_given_complex
#print axioms IGBlueprint.Lib.N21_2.given_compProd_mix
#print axioms IGBlueprint.Lib.N21_2.given_joint_unique
#print axioms IGBlueprint.Lib.N21_2.greenGiven_transport_shift
#print axioms IGBlueprint.Lib.N21_2.inward_rest_turn
#print axioms IGBlueprint.Lib.N21_2.diskReduction_shift_turn
#print axioms IGBlueprint.Lib.N21_2.measurable_jointRead
#print axioms IGBlueprint.Lib.N21_2.measurable_jointDecode
#print axioms IGBlueprint.Lib.N21_2.jointDecode_jointRead
#print axioms IGBlueprint.Lib.N21_2.jointRead_eq_of_record
#print axioms IGBlueprint.Lib.N21_2.disk_kernel_live
#print axioms IGBlueprint.Lib.N21_2.diskKernel_reciprocal_turn
#print axioms IGBlueprint.Lib.N21_2.trace_eq_of_past
#print axioms IGBlueprint.Lib.N21_2.physical_pull_eq_of_past
#print axioms IGBlueprint.Lib.N21_2.exists_cut_past_pull
#print axioms IGBlueprint.Lib.N21_2.disk_pull_char
#print axioms IGBlueprint.Lib.N21_2.exists_measurable_code_representative
#print axioms IGBlueprint.Lib.N21_2.aemeasurable_exterior_pull_of_family
#print axioms IGBlueprint.Lib.N21_2.aemeasurable_exterior_pull
#print axioms IGBlueprint.Lib.N21_2.exterior_pull_step
#print axioms IGBlueprint.Lib.N21_2.plane_eq_of_past_inward
#print axioms IGBlueprint.Lib.N21_2.measurable_encodePlanePast
#print axioms IGBlueprint.Lib.N21_2.encodePlanePast_injectiveOn
#print axioms IGBlueprint.Lib.N21_2.continuous_planePast
#print axioms IGBlueprint.Lib.N21_2.exists_plane_cut_decoder
#print axioms IGBlueprint.Lib.N21_2.readSigma_transport
#print axioms IGBlueprint.Lib.N21_2.known_transport
#print axioms IGBlueprint.Lib.N21_2.condExp_transport
#print axioms IGBlueprint.Lib.N21_2.measurable_radial_past
#print axioms IGBlueprint.Lib.N21_2.measurable_radial_record_reciprocal
#print axioms IGBlueprint.Lib.N21_2.radialRecordStop_const
#print axioms IGBlueprint.Lib.N21_2.ae_reciprocal_cont_live
#print axioms IGBlueprint.Lib.N21_2.disk_record_joint_eq
#print axioms IGBlueprint.Lib.N21_2.compatible_sequence_unique
#print axioms IGBlueprint.Lib.N21_2.radial_reciprocal_shift
#print axioms IGBlueprint.Lib.N21_2.turnRadial_cis
#print axioms IGBlueprint.Lib.N21_2.turnRadial_diskSol
#print axioms IGBlueprint.Lib.N21_2.turnRadial_dom
#print axioms IGBlueprint.Lib.N21_2.turnRadial_g
#print axioms IGBlueprint.Lib.N21_2.turnRadial_inv
#print axioms IGBlueprint.Lib.N21_2.turnRadial_residual
#print axioms IGBlueprint.Lib.N21_2.turnRadial_poisson
#print axioms IGBlueprint.Lib.N21_2.turnRadial_innovation
#print axioms IGBlueprint.Lib.N21_2.greenGiven_turn
#print axioms IGBlueprint.Lib.N21_2.disk_predSum_aemeasurable
#print axioms IGBlueprint.Lib.N21_2.fieldMart_turn
#print axioms IGBlueprint.Lib.N21_2.measurable_turnPast
#print axioms IGBlueprint.Lib.N21_2.turnRadial_past
#print axioms IGBlueprint.Lib.N21_2.turnRadial_inverse
#print axioms IGBlueprint.Lib.N21_2.measurable_turnPair
#print axioms IGBlueprint.Lib.N21_2.turnPair_inverse
#print axioms IGBlueprint.Lib.N21_2.reciprocal_record_past_sigma
#print axioms IGBlueprint.Lib.N4_1.ambient_avgB_integral
#print axioms IGBlueprint.Lib.N4_1.ambient_predSum_spatial_integral
#print axioms IGBlueprint.Lib.N4_1.exists_ambient_block_integral
#print axioms IGBlueprint.Lib.N4_1.isIntegrand_of_bounded_slab
#print axioms IGBlueprint.Lib.N4_1.ambient_clock_interval_read
#print axioms IGBlueprint.Lib.N4_1.ambient_clock_bracket_read
#print axioms IGBlueprint.Lib.N4_1.ambient_clock_change
#print axioms IGBlueprint.Lib.N4_1.ambient_hasCross_sampled_cut
#print axioms IGBlueprint.Lib.N4_1.ambient_clock_integral_hasCross
#print axioms IGBlueprint.Lib.N4_1.ambient_clock_integral_eq
#print axioms IGBlueprint.Lib.N4_1.ambient_martingale_min
#print axioms IGBlueprint.Lib.N4_1.martingale_ambientMartCut
#print axioms IGBlueprint.Lib.N4_1.martingale_ambientMartCut_cross
#print axioms IGBlueprint.Lib.N4_1.ambient_predSum_driver_add
#print axioms IGBlueprint.Lib.N4_1.ambient_predSum_coefficient_sub
#print axioms IGBlueprint.Lib.N4_1.ambient_mean_difference_clock
#print axioms IGBlueprint.Lib.N4_1.protected_point_integral_eq
#print axioms IGBlueprint.Lib.N4_1.ambient_point_difference_limit
#print axioms IGBlueprint.Lib.N4_1.ambient_lost_difference_tendsto
#print axioms IGBlueprint.Lib.N4_1.forward_poisson_time_L1
#print axioms IGBlueprint.Lib.N4_1.ambient_integral_sq_difference
#print axioms IGBlueprint.Lib.N4_1.ambient_energy_tendsto_stop
#print axioms IGBlueprint.Lib.N4_1.ambient_integral_tendsto_stop
#print axioms IGBlueprint.Lib.N4_1.terminal_fieldMartAt
#print axioms IGBlueprint.Lib.N4_1.launch_conditional_closed
#print axioms IGBlueprint.Lib.N4_1.vcov_eq_actual_bracket
#print axioms IGBlueprint.Lib.N4_1.exists_launch_terminal_cov_reader
#print axioms IGBlueprint.Lib.N4_1.exists_launch_cov_reader
#print axioms IGBlueprint.Lib.N4_1.launch_kernel_gaussian_record_general
#print axioms IGBlueprint.Lib.N4_1.launch_kernel_gaussian_record
#print axioms IGBlueprint.Lib.N4_1.martingale_ambientGridProcess
#print axioms IGBlueprint.Lib.N4_1.continuous_ambientGridProcess
#print axioms IGBlueprint.Lib.N4_1.ambientGridProcess_read
#print axioms IGBlueprint.Lib.N4_1.ambient_predSum_condExp
#print axioms IGBlueprint.Lib.N4_1.ambient_integral_condExp
#print axioms IGBlueprint.Lib.N4_1.terminal_record_character
#print axioms IGBlueprint.Lib.N4_1.vcov_tendsto_stop
#print axioms IGBlueprint.Lib.N4_1.greenCov_closed_left
#print axioms IGBlueprint.Lib.N4_1.vcov_eq_terminal_greenCov
#print axioms IGBlueprint.Lib.N4_1.predSum_tendsto_stop
#print axioms IGBlueprint.Lib.N4_1.aesm_terminal_record
#print axioms IGBlueprint.Lib.N4_1.terminal_condExp_cexp
#print axioms IGBlueprint.Lib.N4_1.terminal_conditional_mean
#print axioms IGBlueprint.Lib.N4_1.equivalent_active_mean_difference
#print axioms IGBlueprint.Lib.N4_1.actual_active_read_pair
#print axioms IGBlueprint.Lib.N5_3.pocket_coord_pt
#print axioms IGBlueprint.Lib.N5_3.nested_coord_facts
#print axioms IGBlueprint.Lib.N5_3.nested_coord_image
#print axioms IGBlueprint.Lib.N5_3.coordField_comp_H
#print axioms IGBlueprint.Lib.N5_3.nested_field_eq
#print axioms IGBlueprint.Lib.N5_3.nested_shifted_field_eq
#print axioms IGBlueprint.Lib.N5_3.passive_cells_distinct
#print axioms IGBlueprint.Lib.N5_3.passive_active_genuine
#print axioms IGBlueprint.Lib.N5_3.matched_active_gap
#print axioms IGBlueprint.Lib.N5_3.secondPocketWord_reads
#print axioms IGBlueprint.Lib.N5_3.unshifted_gap_word
#print axioms IGBlueprint.Lib.N5_3.cell_read_passive_law
#print axioms IGBlueprint.Lib.N5_3.cell_read_active_law
#print axioms IGBlueprint.Lib.N5_3.restrict_field_shift_H
#print axioms IGBlueprint.Lib.N5_3.shifted_measure_physical
#print axioms IGBlueprint.Lib.N5_3.shifted_measure_cancel
#print axioms IGBlueprint.Lib.N5_3.two_angle_reads
#print axioms IGBlueprint.Lib.N5_3.field_shift_of_diffBy
#print axioms IGBlueprint.Lib.N5_3.representativeMark_exists
#print axioms IGBlueprint.Lib.N5_3.all_rep_info
#print axioms IGBlueprint.Lib.N5_3.allRepresentative_rational
#print axioms IGBlueprint.Lib.N5_3.countable_all_disks
#print axioms IGBlueprint.Lib.N5_3.independent_all_fields
#print axioms IGBlueprint.Lib.N5_3.fixed_pocket_conditioning
#print axioms IGBlueprint.Lib.N5_3.gapWord_ordered
#print axioms IGBlueprint.Lib.N5_3.gap_field_law
#print axioms IGBlueprint.Lib.N5_3.gap_field_shift
#print axioms IGBlueprint.Lib.N5_3.word_field_dilation
#print axioms IGBlueprint.Lib.N5_3.gap_field_dilation
#print axioms IGBlueprint.Lib.N5_3.coordinate_read_dilation
#print axioms IGBlueprint.Lib.N5_3.matched_gap_physical_law
#print axioms IGBlueprint.Lib.N5_3.measurable_markedBranch
#print axioms IGBlueprint.Lib.N5_3.markedBranch_spec
#print axioms IGBlueprint.Lib.N5_3.marked_rep_of_first
#print axioms IGBlueprint.Lib.N5_3.marked_rep_unique
#print axioms IGBlueprint.Lib.N5_3.measurable_markCellValid
#print axioms IGBlueprint.Lib.N5_3.markedCell_of_label
#print axioms IGBlueprint.Lib.N5_3.markCorresponds_valid
#print axioms IGBlueprint.Lib.N5_3.mark_valid_corresponds
#print axioms IGBlueprint.Lib.N5_3.markCorresponds_unique_mark
#print axioms IGBlueprint.Lib.N5_3.markCorresponds_unique_cell
#print axioms IGBlueprint.Lib.N5_3.measurable_markedFieldCode
#print axioms IGBlueprint.Lib.N5_3.measurable_markedRead
#print axioms IGBlueprint.Lib.N5_3.measurable_markedWord
#print axioms IGBlueprint.Lib.N5_3.markedRead_spec
#print axioms IGBlueprint.Lib.N5_3.markedWord_spec
#print axioms IGBlueprint.Lib.N5_3.orderedWordKernel_spec
#print axioms IGBlueprint.Lib.N5_3.measurableSet_markedCondition
#print axioms IGBlueprint.Lib.N5_3.markedCondition_of_cell_law
#print axioms IGBlueprint.Lib.N5_3.markedCondition_finite
#print axioms IGBlueprint.Lib.N5_3.cell_law_of_markedCondition
#print axioms IGBlueprint.Lib.N5_3.measurable_simple_halfChord
#print axioms IGBlueprint.Lib.N5_3.measurable_sideThin
#print axioms IGBlueprint.Lib.N5_3.measurable_tracePoint
#print axioms IGBlueprint.Lib.N5_3.measurable_precedes_points
#print axioms IGBlueprint.Lib.N5_3.measurable_markSelected
#print axioms IGBlueprint.Lib.N5_3.measurable_markedBetween
#print axioms IGBlueprint.Lib.N5_3.measurable_markedTimes
#print axioms IGBlueprint.Lib.N5_3.markedTimes_spec
#print axioms IGBlueprint.Lib.N5_3.measurable_markedFollows
#print axioms IGBlueprint.Lib.N5_3.markedFollows_spec
#print axioms IGBlueprint.Lib.N5_3.marked_cover_equiv
#print axioms IGBlueprint.Lib.N5_3.measurable_markedCover
#print axioms IGBlueprint.Lib.N5_3.measurable_ordinary_pasted
#print axioms IGBlueprint.Lib.N5_3.measurable_threshold_variable
#print axioms IGBlueprint.Lib.N5_3.measurable_readMarks_variable
#print axioms IGBlueprint.Lib.N5_3.measurable_bankWord_joint
#print axioms IGBlueprint.Lib.N5_3.exists_word_field_kernel
#print axioms IGBlueprint.Lib.N5_3.nested_read_shift_law
#print axioms IGBlueprint.Lib.N5_3.matched_cell_restriction_law
#print axioms IGBlueprint.Lib.N5_3.matched_pairWindow_law
#print axioms IGBlueprint.Lib.N5_3.compProd_map_observation
#print axioms IGBlueprint.Lib.N5_3.pairPatch_fixed_law
#print axioms IGBlueprint.Lib.N5_3.sampled_full_law
#print axioms IGBlueprint.Lib.N5_3.pocket_read_shift
#print axioms IGBlueprint.Lib.N5_3.shifted_word_cum
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_fieldLaw_fixed
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_fieldLaw
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_across
#print axioms IGBlueprint.Lib.N5_3.pathOf_graphPath
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_graph
#print axioms IGBlueprint.Lib.N5_3.exists_random_holder_graph_explicit
#print axioms IGBlueprint.Lib.N5_3.exists_random_holder_graph
#print axioms IGBlueprint.Lib.N5_3.measurable_firstTime_point
#print axioms IGBlueprint.Lib.N5_3.measurable_between_points
#print axioms IGBlueprint.Lib.N5_3.sampled_marked_condition
