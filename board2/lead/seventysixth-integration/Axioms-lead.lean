import IGBlueprint.Lib.N42_1ComponentPair
import IGBlueprint.Lib.N42_1CutLawOfCode
import IGBlueprint.Lib.N76_1ClippedContinuity
import IGBlueprint.Lib.N76_1ReflectionRead
import IGBlueprint.Lib.N28_1CollisionGap
import IGBlueprint.Lib.N28_1FirstRepeat
import IGBlueprint.Lib.N28_1Encloses
import IGBlueprint.Lib.N28_1RadialRepeat
import IGBlueprint.Lib.N28_1FiniteChain
import IGBlueprint.Lib.N76_1CoupledProbe
import IGBlueprint.Lib.N28_1InitialSlit
import IGBlueprint.Lib.N28_1HoldInterior
import IGBlueprint.Lib.N28_1ShiftClean
import IGBlueprint.Lib.N28_1CoverChain
import IGBlueprint.Lib.N28_1WindowEnd
import IGBlueprint.Lib.N28_1StopKnown
import IGBlueprint.Lib.N28_1Early
import IGBlueprint.Lib.N28_1BankSegment
import IGBlueprint.Lib.N28_1BankRestrict
import IGBlueprint.Lib.N76_1SourceMixture

#print axioms IGBlueprint.Lib.N42_1ComponentPair.pair_covariance
#print axioms IGBlueprint.Lib.N42_1ComponentPair.all_ambient_after_active
#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.given_read_ae
#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.cutLaw_of_code
#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.continuous_clipped
#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.compact_radius_buffer
#print axioms IGBlueprint.Lib.N76_1ClippedContinuity.eventually_clipped_eq
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.bump_conj
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.real_kernel_conj
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.reflected_circleTerm
#print axioms IGBlueprint.Lib.N76_1ReflectionRead.reflected_quantumCircle
#print axioms IGBlueprint.Lib.N28_1CollisionGap.norm_sub_ge_of_exp_eq
#print axioms IGBlueprint.Lib.N28_1CollisionGap.exists_collision_gap
#print axioms IGBlueprint.Lib.N28_1FirstRepeat.exists_first_repeat
#print axioms IGBlueprint.Lib.N28_1Encloses.not_unbounded_of_bounded_component
#print axioms IGBlueprint.Lib.N28_1Encloses.repeated_lift_encloses
#print axioms IGBlueprint.Lib.N28_1RadialRepeat.noninjective_of_compact_domain
#print axioms IGBlueprint.Lib.N28_1RadialRepeat.ae_finite_repeat
#print axioms IGBlueprint.Lib.N28_1FiniteChain.finite_chain
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.base
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.probe
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.measurable_probe
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.base_probability
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.probe_law
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.ae_probe_distance
#print axioms IGBlueprint.Lib.N76_1CoupledProbe.exists_probe_coupling
#print axioms IGBlueprint.Lib.N28_1InitialSlit.exists_initial_slit
#print axioms IGBlueprint.Lib.N28_1HoldInterior.tip_interior_of_control
#print axioms IGBlueprint.Lib.N28_1HoldInterior.held_preimages_and_interior
#print axioms IGBlueprint.Lib.N28_1HoldInterior.turn_interior
#print axioms IGBlueprint.Lib.N28_1ShiftClean.image_viewedAt
#print axioms IGBlueprint.Lib.N28_1ShiftClean.injOn_of_viewedAt
#print axioms IGBlueprint.Lib.N28_1ShiftClean.clean_geometry_of_viewedAt
#print axioms IGBlueprint.Lib.N28_1CoverChain.cover_by_first_repeats
#print axioms IGBlueprint.Lib.N28_1WindowEnd.small_window_end_interior
#print axioms IGBlueprint.Lib.N28_1WindowEnd.local_end_interior
#print axioms IGBlueprint.Lib.N28_1StopKnown.Param
#print axioms IGBlueprint.Lib.N28_1StopKnown.measurableSet_noninjective
#print axioms IGBlueprint.Lib.N28_1StopKnown.injective_rescale
#print axioms IGBlueprint.Lib.N28_1StopKnown.observed_past_mono
#print axioms IGBlueprint.Lib.N28_1StopKnown.measurable_clipped_stop
#print axioms IGBlueprint.Lib.N28_1StopKnown.measurable_stopped_point
#print axioms IGBlueprint.Lib.N28_1StopKnown.known_noninjective_since_stop
#print axioms IGBlueprint.Lib.N28_1Early.early_success_stops
#print axioms IGBlueprint.Lib.N28_1BankSegment.real_segment_after_force
#print axioms IGBlueprint.Lib.N28_1BankRestrict.restrict_open_interval
#print axioms IGBlueprint.Lib.N28_1BankRestrict.pullback_bank
#print axioms IGBlueprint.Lib.N76_1SourceMixture.circle_map
#print axioms IGBlueprint.Lib.N76_1SourceMixture.literal_kernel
#print axioms IGBlueprint.Lib.N76_1SourceMixture.literal_law
#print axioms IGBlueprint.Lib.N76_1SourceMixture.pushed_average
