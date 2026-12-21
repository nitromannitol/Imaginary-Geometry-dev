import IGBlueprint.Lib.N21_3ActualSlope
import IGBlueprint.Lib.N21_3GapCalc
import IGBlueprint.Lib.N21_3GapIto
import IGBlueprint.Lib.N21_3GapPhysical
import IGBlueprint.Lib.N21_3RestrictJoint
import IGBlueprint.Lib.N21_3SlopeExhaust
import IGBlueprint.Lib.N29_4ACWeightedSum
import IGBlueprint.Lib.N29_4CanonicalStage
import IGBlueprint.Lib.N29_4CollapseRead
import IGBlueprint.Lib.N29_4FullDriver
import IGBlueprint.Lib.N29_4FullDriverLaw
import IGBlueprint.Lib.N29_4JacobiAlgebra
import IGBlueprint.Lib.N29_4LocalWindowFamily
import IGBlueprint.Lib.N29_4LogGap
import IGBlueprint.Lib.N29_4NoGapEntrance
import IGBlueprint.Lib.N29_4RatioSums
import IGBlueprint.Lib.N29_4SampleBounds
import IGBlueprint.Lib.N29_4ShiftSplit
import IGBlueprint.Lib.N29_4StoppedForcePrimitive
import IGBlueprint.Lib.N29_4WeightedNoise
import IGBlueprint.Lib.N4_1PairFieldFlatAssembly
import IGBlueprint.Lib.N4_1PairedMeanHarmonic

#print axioms IGBlueprint.Lib.N21_3.actual_slope_ItoData
#print axioms IGBlueprint.Lib.N21_3.gapMap
#print axioms IGBlueprint.Lib.N21_3.contDiff_gapMap
#print axioms IGBlueprint.Lib.N21_3.fderiv_gapMap
#print axioms IGBlueprint.Lib.N21_3.fderiv2_gapMap
#print axioms IGBlueprint.Lib.N21_3.gapTransform
#print axioms IGBlueprint.Lib.N21_3.gapNoiseVec
#print axioms IGBlueprint.Lib.N21_3.gapDriftVec
#print axioms IGBlueprint.Lib.N21_3.gapTransform_smooth
#print axioms IGBlueprint.Lib.N21_3.gapTransform_noise
#print axioms IGBlueprint.Lib.N21_3.gapTransform_gen
#print axioms IGBlueprint.Lib.N21_3.actual_gap_ItoData
#print axioms IGBlueprint.Lib.N21_3.gapNoise
#print axioms IGBlueprint.Lib.N21_3.gapDrift
#print axioms IGBlueprint.Lib.N21_3.cis_eq_trig
#print axioms IGBlueprint.Lib.N21_3.physicalSlope_normSq
#print axioms IGBlueprint.Lib.N21_3.gapMap_physical
#print axioms IGBlueprint.Lib.N21_3.slope_noise_dot
#print axioms IGBlueprint.Lib.N21_3.slope_noise_sq
#print axioms IGBlueprint.Lib.N21_3.slope_drift_dot
#print axioms IGBlueprint.Lib.N21_3.fderiv_gap_physical
#print axioms IGBlueprint.Lib.N21_3.itoGen_gap_physical
#print axioms IGBlueprint.Lib.N21_3.restrict_joint_modes
#print axioms IGBlueprint.Lib.N21_3.slopeProcess
#print axioms IGBlueprint.Lib.N21_3.exists_slope_exhaust
#print axioms IGBlueprint.Lib.N29_4.tendsto_weighted_primitive_sum
#print axioms IGBlueprint.Lib.N29_4.canonicalDrive
#print axioms IGBlueprint.Lib.N29_4.canonicalStage
#print axioms IGBlueprint.Lib.N29_4.measurable_canonicalDrive
#print axioms IGBlueprint.Lib.N29_4.measurable_canonicalStage
#print axioms IGBlueprint.Lib.N29_4.canonicalStage_eq
#print axioms IGBlueprint.Lib.N29_4.canonical_stage_law
#print axioms IGBlueprint.Lib.N29_4.new_boundary_of_fill_growth
#print axioms IGBlueprint.Lib.N29_4.collapse_of_hull_agreement
#print axioms IGBlueprint.Lib.N29_4.firstIndex
#print axioms IGBlueprint.Lib.N29_4.measurable_firstIndex
#print axioms IGBlueprint.Lib.N29_4.full_capacity_driver
#print axioms IGBlueprint.Lib.N29_4.full_driver_law
#print axioms IGBlueprint.Lib.N29_4.jacobi_physical_drift
#print axioms IGBlueprint.Lib.N29_4.exterior_driver_adapted_version
#print axioms IGBlueprint.Lib.N29_4.ordinary_local_window_family
#print axioms IGBlueprint.Lib.N29_4.integral_log_gap
#print axioms IGBlueprint.Lib.N29_4.no_gap_entrance
#print axioms IGBlueprint.Lib.N29_4.ratio_increment_limit
#print axioms IGBlueprint.Lib.N29_4.sampled_window_bounds
#print axioms IGBlueprint.Lib.N29_4.augmented_zero_density_split
#print axioms IGBlueprint.Lib.N29_4.remote_left_gap
#print axioms IGBlueprint.Lib.N29_4.remote_right_gap
#print axioms IGBlueprint.Lib.N29_4.remote_term_bound
#print axioms IGBlueprint.Lib.N29_4.stopped_force_primitive
#print axioms IGBlueprint.Lib.N29_4.abs_weighted_increment_sum_le
#print axioms IGBlueprint.Lib.N29_4.integral_weighted_noise_zero
#print axioms IGBlueprint.Lib.N4_1.equivalent_of_record_cut_flat
#print axioms IGBlueprint.Lib.N4_1.closedLaunchMean
#print axioms IGBlueprint.Lib.N4_1.closed_launch_mean_harmonic
#print axioms IGBlueprint.Lib.N4_1.paired_mean_profile_harmonic
