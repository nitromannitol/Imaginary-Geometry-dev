import IGBlueprint.Lib.N22_1GroundedMeanLimit
import IGBlueprint.Lib.N22_1ProjectionResidualSupport
import IGBlueprint.Lib.N22_1ReverseGroundedMean
import IGBlueprint.Lib.N22_1ComplCharTransfer
import IGBlueprint.Lib.N22_1GivenSigmaPull
import IGBlueprint.Lib.N22_1RealInnovationRead
import IGBlueprint.Lib.N22_1BaselineScalarReader
import IGBlueprint.Lib.N22_1BufferedCollar
import IGBlueprint.Lib.N22_1FullSeamScalar
import IGBlueprint.Lib.N22_1ExteriorPredictor
import IGBlueprint.Lib.N22_1GroundedMeanReplateau
import IGBlueprint.Lib.N22_1StoppedModeClock
import IGBlueprint.Lib.N22_1ExteriorMeanPinLimit
import IGBlueprint.Lib.N22_1InnerKilledScalar
import IGBlueprint.Lib.N22_1OuterProperRetained
import IGBlueprint.Lib.N22_1ExteriorGivenCollar
import IGBlueprint.Lib.N22_1GivenResampleMarginal
import IGBlueprint.Lib.N22_1PlaneTwistStopped
import IGBlueprint.Lib.N22_1SplitRetainedExterior
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N22_1RealInnovationRecover
import IGBlueprint.Lib.N22_1SeamCollarData
import IGBlueprint.Lib.N22_1SeamCutoffs
import IGBlueprint.Lib.N22_1OuterPlaneRetained
import IGBlueprint.Lib.N22_1SeamProperOutside
import IGBlueprint.Lib.N22_1SeamPushReaders
import IGBlueprint.Lib.N22_1ProperBaselineModel
import IGBlueprint.Lib.N22_1ProperKilledModel
import IGBlueprint.Lib.N22_1SeamLawReferences

#print axioms IGBlueprint.Lib.N22_1.grounded_mean_difference_predictor
#print axioms IGBlueprint.Lib.N22_1.ambient_projection_residual_of_limit
#print axioms IGBlueprint.Lib.N22_1.ambient_projection_supported_side
#print axioms IGBlueprint.Lib.N22_1.exists_reverse_groundedMean
#print axioms IGBlueprint.Lib.N22_1.condExp_eq_of_product_boxes
#print axioms IGBlueprint.Lib.N22_1.complChar_twisted_step
#print axioms IGBlueprint.Lib.N22_1.given_sigmaFinite_pull
#print axioms IGBlueprint.Lib.N22_1.measurable_real_innovation_path
#print axioms IGBlueprint.Lib.N22_1.baseline_scalar_reader
#print axioms IGBlueprint.Lib.N22_1.buffered_collar_data
#print axioms IGBlueprint.Lib.N22_1.full_seam_scalar
#print axioms IGBlueprint.Lib.N22_1.plane_harmonic_predictor_limit
#print axioms IGBlueprint.Lib.N22_1.grounded_mean_change_plateau
#print axioms IGBlueprint.Lib.N22_1.stopped_three_mode_clock
#print axioms IGBlueprint.Lib.N22_1.modeFin
#print axioms IGBlueprint.Lib.N22_1.modeFin_noise
#print axioms IGBlueprint.Lib.N22_1.exterior_mean_pin_limit
#print axioms IGBlueprint.Lib.N22_1.inner_killed_scalar_reader
#print axioms IGBlueprint.Lib.N22_1.outer_proper_retained_reader
#print axioms IGBlueprint.Lib.N22_1.given_factor_observation
#print axioms IGBlueprint.Lib.N22_1.exterior_given_of_collar_readers
#print axioms IGBlueprint.Lib.N22_1.given_resample_marginal
#print axioms IGBlueprint.Lib.N22_1.plane_cov_linear_combination
#print axioms IGBlueprint.Lib.N22_1.plane_twisted_mean_stopped
#print axioms IGBlueprint.Lib.N22_1.common_retained_scalar_reader_of_split
#print axioms IGBlueprint.Lib.N22_1.grounded_represents_harmonic
#print axioms IGBlueprint.Lib.N22_1.real_innovation_recover_zero
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData
#print axioms IGBlueprint.Lib.N22_1.exists_seam_collar_data
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.anchor_in_collar
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.anchor_disjoint_germ
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.inner_retained_split
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.exterior_retained_split
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.retained_exterior_orth
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.abs_ψ
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.abs_θ
#print axioms IGBlueprint.Lib.N22_1.SeamCollarData.transition_swap
#print axioms IGBlueprint.Lib.N22_1.exists_supported_seam_plateau
#print axioms IGBlueprint.Lib.N22_1.outer_plane_retained_reader
#print axioms IGBlueprint.Lib.N22_1.seam_proper_outside
#print axioms IGBlueprint.Lib.N22_1.given_reader_push_retained
#print axioms IGBlueprint.Lib.N22_1.exists_proper_baseline_plane_model
#print axioms IGBlueprint.Lib.N22_1.exists_proper_killed_model
#print axioms IGBlueprint.Lib.N22_1.seam_law_references
