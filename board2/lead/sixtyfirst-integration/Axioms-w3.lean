import IGBlueprint.S05
import IGBlueprint.Lib.N5_2Complete
import IGBlueprint.Lib.N5_2ContactInput
import IGBlueprint.Lib.N5_2InteriorContact
import IGBlueprint.Lib.N5_2ActualEvents
import IGBlueprint.Lib.N5_2BankTransfer
import IGBlueprint.Lib.N5_2BaseMeasure
import IGBlueprint.Lib.N5_2BaseReady
import IGBlueprint.Lib.N5_2BoundaryLimits
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2ChronologicalContact
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2ClosingExclusion
import IGBlueprint.Lib.N5_2CompletionData
import IGBlueprint.Lib.N5_2ConditionalBank
import IGBlueprint.Lib.N5_2ConditionalClosing
import IGBlueprint.Lib.N5_2ConditionalPocket
import IGBlueprint.Lib.N5_2ConnectedPrefix
import IGBlueprint.Lib.N5_2EntryAvoid
import IGBlueprint.Lib.N5_2FieldMatch
import IGBlueprint.Lib.N5_2FiniteExtension
import IGBlueprint.Lib.N5_2FiniteLocalLaw
import IGBlueprint.Lib.N5_2FiniteSimple
import IGBlueprint.Lib.N5_2FirstBank
import IGBlueprint.Lib.N5_2FirstContactMeasure
import IGBlueprint.Lib.N5_2FixedGraph
import IGBlueprint.Lib.N5_2FlowCompletion
import IGBlueprint.Lib.N5_2FullSafeTransfer
import IGBlueprint.Lib.N5_2IncidentMeasure
import IGBlueprint.Lib.N5_2IncidentRead
import IGBlueprint.Lib.N5_2InverseLift
import IGBlueprint.Lib.N5_2JointBank
import IGBlueprint.Lib.N5_2JointClosing
import IGBlueprint.Lib.N5_2LocalBankLaw
import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N5_2MappedCap
import IGBlueprint.Lib.N5_2MappedFlared
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N5_2MeasuredPocket
import IGBlueprint.Lib.N5_2PairedComparison
import IGBlueprint.Lib.N5_2PhysicalCapFamily
import IGBlueprint.Lib.N5_2PocketBoundaryRead
import IGBlueprint.Lib.N5_2PocketBuffer
import IGBlueprint.Lib.N5_2PocketBufferSelection
import IGBlueprint.Lib.N5_2PocketField
import IGBlueprint.Lib.N5_2PocketFromFit
import IGBlueprint.Lib.N5_2PocketGeometry
import IGBlueprint.Lib.N5_2PocketImageCap
import IGBlueprint.Lib.N5_2PocketImageNest
import IGBlueprint.Lib.N5_2PocketInverse
import IGBlueprint.Lib.N5_2PocketLanding
import IGBlueprint.Lib.N5_2PocketMatch
import IGBlueprint.Lib.N5_2PocketPrefix
import IGBlueprint.Lib.N5_2PocketProfile
import IGBlueprint.Lib.N5_2PocketReady
import IGBlueprint.Lib.N5_2PocketReflection
import IGBlueprint.Lib.N5_2PocketSafe
import IGBlueprint.Lib.N5_2PocketTerminalLaw
import IGBlueprint.Lib.N5_2PocketTotals
import IGBlueprint.Lib.N5_2PriorSafe
import IGBlueprint.Lib.N5_2ProfileHeight
import IGBlueprint.Lib.N5_2RayGeometry
import IGBlueprint.Lib.N5_2RestrictedLaunch
import IGBlueprint.Lib.N5_2ReversePocket
import IGBlueprint.Lib.N5_2SafeComparison
import IGBlueprint.Lib.N5_2SegmentTransfer
import IGBlueprint.Lib.N5_2StrictRealRead
import IGBlueprint.Lib.N5_2ThresholdProfile

#print axioms IGBlueprint.Lib.N5_2.ae_actual_bank_closing
#print axioms IGBlueprint.Lib.N5_2.ae_chronological_contact
#print axioms IGBlueprint.Lib.N5_2.safe_prefix_buffer
#print axioms IGBlueprint.Lib.N5_2.inverse_buffer
#print axioms IGBlueprint.Lib.N5_2.prefix_transfer_at_limit
#print axioms IGBlueprint.Lib.N5_2.bank_transfer
#print axioms IGBlueprint.Lib.N5_2.measurableSet_bank_mem
#print axioms IGBlueprint.Lib.N5_2.strict_base_of_rational
#print axioms IGBlueprint.Lib.N5_2.measuredBaseLegal
#print axioms IGBlueprint.Lib.N5_2.measurable_measuredBaseLegal
#print axioms IGBlueprint.Lib.N5_2.ready_of_strict_base
#print axioms IGBlueprint.Lib.N5_2.one_sided_chart_heights
#print axioms IGBlueprint.Lib.N5_2.mem_jumpSet_iff_lims_ne
#print axioms IGBlueprint.Lib.N5_2.translate_pullAdd
#print axioms IGBlueprint.Lib.N5_2.translate_eq_pullAdd
#print axioms IGBlueprint.Lib.N5_2.law_recentered_field
#print axioms IGBlueprint.Lib.N5_2.pole_only_terminal
#print axioms IGBlueprint.Lib.N5_2.firstPhysical_of_chronological
#print axioms IGBlueprint.Lib.N5_2.capacityClock
#print axioms IGBlueprint.Lib.N5_2.capacityClock_mono
#print axioms IGBlueprint.Lib.N5_2.ct_capacity_positive
#print axioms IGBlueprint.Lib.N5_2.capacityClock_run
#print axioms IGBlueprint.Lib.N5_2.capacity_of_finiteTrace
#print axioms IGBlueprint.Lib.N5_2.capacityClock_lt_one
#print axioms IGBlueprint.Lib.N5_2.closing_excluded_from_records
#print axioms IGBlueprint.Lib.N5_2.CompletionData
#print axioms IGBlueprint.Lib.N5_2.completion_complete
#print axioms IGBlueprint.Lib.N5_2.completion_of_generated_trace
#print axioms IGBlueprint.Lib.N5_2.completion_of_live_driver
#print axioms IGBlueprint.Lib.N5_2.conditional_local_records
#print axioms IGBlueprint.Lib.N5_2.conditional_bank
#print axioms IGBlueprint.Lib.N5_2.conditional_closing
#print axioms IGBlueprint.Lib.N5_2.conditional_holder
#print axioms IGBlueprint.Lib.N5_2.prefix_subset_of_connected
#print axioms IGBlueprint.Lib.N5_2.finite_point_of_stage_trace
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_avoid_right_mark
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_avoid_left_mark
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_pole_only_finish
#print axioms IGBlueprint.Lib.N5_2.common_pocket_field
#print axioms IGBlueprint.Lib.N5_2.finite_complete
#print axioms IGBlueprint.Lib.N5_2.ae_noPole_of_right_total
#print axioms IGBlueprint.Lib.N5_2.ae_noPole_of_left_total
#print axioms IGBlueprint.Lib.N5_2.finite_path_simple
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_simple_ready
#print axioms IGBlueprint.Lib.N5_2.first_bank_hit
#print axioms IGBlueprint.Lib.N5_2.measurable_pair_firstTime
#print axioms IGBlueprint.Lib.N5_2.measurable_run_pair
#print axioms IGBlueprint.Lib.N5_2.pairFirstPoint
#print axioms IGBlueprint.Lib.N5_2.measurable_pairFirstPoint
#print axioms IGBlueprint.Lib.N5_2.fixed_launch_graph
#print axioms IGBlueprint.Lib.N5_2.fixed_ambient_graph
#print axioms IGBlueprint.Lib.N5_2.ae_flow_completion
#print axioms IGBlueprint.Lib.N5_2.full_safe_transfer
#print axioms IGBlueprint.Lib.N5_2.measurable_incident_witness
#print axioms IGBlueprint.Lib.N5_2.incidentClock
#print axioms IGBlueprint.Lib.N5_2.measurable_incidentClock
#print axioms IGBlueprint.Lib.N5_2.incidentClock_eq
#print axioms IGBlueprint.Lib.N5_2.base_eq_of_region
#print axioms IGBlueprint.Lib.N5_2.incident_read_of_pocket
#print axioms IGBlueprint.Lib.N5_2.inverse_lift
#print axioms IGBlueprint.Lib.N5_2.firstPhysical
#print axioms IGBlueprint.Lib.N5_2.measurable_firstPhysical
#print axioms IGBlueprint.Lib.N5_2.firstPhysical_eq
#print axioms IGBlueprint.Lib.N5_2.BankEvent
#print axioms IGBlueprint.Lib.N5_2.measurable_BankEvent
#print axioms IGBlueprint.Lib.N5_2.ae_paired_bank
#print axioms IGBlueprint.Lib.N5_2.incidentExit
#print axioms IGBlueprint.Lib.N5_2.measurable_incidentExit
#print axioms IGBlueprint.Lib.N5_2.ClosingEvent
#print axioms IGBlueprint.Lib.N5_2.measurable_ClosingEvent
#print axioms IGBlueprint.Lib.N5_2.ae_paired_closing
#print axioms IGBlueprint.Lib.N5_2.local_bank_law
#print axioms IGBlueprint.Lib.N5_2.imageCap
#print axioms IGBlueprint.Lib.N5_2.closed_cap_image
#print axioms IGBlueprint.Lib.N5_2.image_flared_valid
#print axioms IGBlueprint.Lib.N5_2.cap_component_of_frontier
#print axioms IGBlueprint.Lib.N5_2.mapped_cap_valid
#print axioms IGBlueprint.Lib.N5_2.mapped_flared_edge
#print axioms IGBlueprint.Lib.N5_2.mapped_cap_within
#print axioms IGBlueprint.Lib.N5_2.incidentAvailable
#print axioms IGBlueprint.Lib.N5_2.measurable_incidentAvailable
#print axioms IGBlueprint.Lib.N5_2.incidentAvailable_spec
#print axioms IGBlueprint.Lib.N5_2.incidentAvailable_of_ispec
#print axioms IGBlueprint.Lib.N5_2.recenter_comp
#print axioms IGBlueprint.Lib.N5_2.measurable_recenter
#print axioms IGBlueprint.Lib.N5_2.recentered_word_law
#print axioms IGBlueprint.Lib.N5_2.fixed_conditional_comparison
#print axioms IGBlueprint.Lib.N5_2.innerRelative
#print axioms IGBlueprint.Lib.N5_2.outerRelative
#print axioms IGBlueprint.Lib.N5_2.countable_physical_nests
#print axioms IGBlueprint.Lib.N5_2.innerRelative_of_mem
#print axioms IGBlueprint.Lib.N5_2.word_height_right_limit
#print axioms IGBlueprint.Lib.N5_2.word_height_left_limit
#print axioms IGBlueprint.Lib.N5_2.pocket_base_limits
#print axioms IGBlueprint.Lib.N5_2.pocket_word_base_read
#print axioms IGBlueprint.Lib.N5_2.compact_base_interval
#print axioms IGBlueprint.Lib.N5_2.exists_physical_buffer
#print axioms IGBlueprint.Lib.N5_2.select_pocket_buffer
#print axioms IGBlueprint.Lib.N5_2.pocketWord_heights_eqOn
#print axioms IGBlueprint.Lib.N5_2.eligible_pocket_field_law
#print axioms IGBlueprint.Lib.N5_2.wordSteps
#print axioms IGBlueprint.Lib.N5_2.wordSteps_valid
#print axioms IGBlueprint.Lib.N5_2.wordSteps_marks
#print axioms IGBlueprint.Lib.N5_2.gff_wordSteps
#print axioms IGBlueprint.Lib.N5_2.gff_eligible_pocket
#print axioms IGBlueprint.Lib.N5_2.pocket_of_fit
#print axioms IGBlueprint.Lib.N5_2.prefix_shore_order
#print axioms IGBlueprint.Lib.N5_2.height_base_of_order
#print axioms IGBlueprint.Lib.N5_2.gap_side_of_order
#print axioms IGBlueprint.Lib.N5_2.incident_exit_of_first_far
#print axioms IGBlueprint.Lib.N5_2.pocketForward
#print axioms IGBlueprint.Lib.N5_2.pocketForward_eq
#print axioms IGBlueprint.Lib.N5_2.pocket_image_flared_cap
#print axioms IGBlueprint.Lib.N5_2.pocket_image_nest
#print axioms IGBlueprint.Lib.N5_2.pocket_inverse_facts
#print axioms IGBlueprint.Lib.N5_2.pocket_inverse_base
#print axioms IGBlueprint.Lib.N5_2.pocket_inverse_launch
#print axioms IGBlueprint.Lib.N5_2.finish_stage
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_landing_right
#print axioms IGBlueprint.Lib.N5_2.ae_chordal_landing_left
#print axioms IGBlueprint.Lib.N5_2.inverse_arg_tendsto
#print axioms IGBlueprint.Lib.N5_2.pocket_launch_matches
#print axioms IGBlueprint.Lib.N5_2.pocket_of_prefix
#print axioms IGBlueprint.Lib.N5_2.height_pred_of_finite_exception
#print axioms IGBlueprint.Lib.N5_2.pocket_height_read
#print axioms IGBlueprint.Lib.N5_2.left_pocket_profile
#print axioms IGBlueprint.Lib.N5_2.right_pocket_profile
#print axioms IGBlueprint.Lib.N5_2.pocket_ready_of_ambient
#print axioms IGBlueprint.Lib.N5_2.pocket_reflection
#print axioms IGBlueprint.Lib.N5_2.pocket_safe_nhds
#print axioms IGBlueprint.Lib.N5_2.translated_safe_open
#print axioms IGBlueprint.Lib.N5_2.ae_terminal_swallows_right
#print axioms IGBlueprint.Lib.N5_2.ae_terminal_beyond_right
#print axioms IGBlueprint.Lib.N5_2.eventually_cum_total
#print axioms IGBlueprint.Lib.N5_2.eventual_total_height
#print axioms IGBlueprint.Lib.N5_2.pocket_totals
#print axioms IGBlueprint.Lib.N5_2.prior_safe
#print axioms IGBlueprint.Lib.N5_2.right_profile_of_heights
#print axioms IGBlueprint.Lib.N5_2.left_profile_of_heights
#print axioms IGBlueprint.Lib.N5_2.ray_abs_sign
#print axioms IGBlueprint.Lib.N5_2.tendsto_rayFormula_one
#print axioms IGBlueprint.Lib.N5_2.continuousOn_rayFormula
#print axioms IGBlueprint.Lib.N5_2.rayFormula_lt
#print axioms IGBlueprint.Lib.N5_2.ray_formula_injective
#print axioms IGBlueprint.Lib.N5_2.ray_along_eq
#print axioms IGBlueprint.Lib.N5_2.ray_along_start
#print axioms IGBlueprint.Lib.N5_2.ray_along_finish
#print axioms IGBlueprint.Lib.N5_2.ray_along_openTrace
#print axioms IGBlueprint.Lib.N5_2.normalized_prefix_run
#print axioms IGBlueprint.Lib.N5_2.trace_open_or_endpoint
#print axioms IGBlueprint.Lib.N5_2.localCoord_embedAt_on
#print axioms IGBlueprint.Lib.N5_2.launch_valid_restricted
#print axioms IGBlueprint.Lib.N5_2.reverse_pocket
#print axioms IGBlueprint.Lib.N5_2.safe_comparison
#print axioms IGBlueprint.Lib.N5_2.prefix_mem_through
#print axioms IGBlueprint.Lib.N5_2.physical_point_of_common_record
#print axioms IGBlueprint.Lib.N5_2.ae_real_reading
#print axioms IGBlueprint.Lib.N5_2.ae_terminal_of_right_profile

#print axioms IGBlueprint.Lib.N5_2.interior_of_bank_closing
#print axioms IGBlueprint.Lib.N5_2.ae_ready_pocket_contact
#print axioms IGBlueprint.Lib.N5_2.ae_no_pocket_unready
#print axioms IGBlueprint.Lib.N5_2.n5_2_of_launch41

#print axioms IGBlueprint.n5_2
