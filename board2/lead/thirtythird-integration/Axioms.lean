import IGBlueprint.Lib.N21_2AssemblyRestart
import IGBlueprint.Lib.N21_2CutBanks
import IGBlueprint.Lib.N21_2EntranceRestart
import IGBlueprint.Lib.N21_2PhysicalSew
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2GaussianConvergence
import IGBlueprint.Lib.N21_2GaussianLimit
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N21_2KernelMean
import IGBlueprint.Lib.N21_2NearCov
import IGBlueprint.Lib.N21_2PlaneApprox
import IGBlueprint.Lib.N21_2WPApprox
import IGBlueprint.Lib.N21_2AeDescendPred
import IGBlueprint.Lib.N21_2EntranceAe
import IGBlueprint.Lib.N21_2PlaneAllTests
import IGBlueprint.Lib.N21_2PlaneKernelMean
import IGBlueprint.Lib.N4_1RecordSuccessFamily
import IGBlueprint.Lib.N4_1RecordClosedForces
import IGBlueprint.Lib.N4_1RecordDriftSplit

#print axioms IGBlueprint.Lib.N21_2.EntranceSample
#print axioms IGBlueprint.Lib.N21_2.entranceJoin
#print axioms IGBlueprint.Lib.N21_2.measurable_entranceJoin
#print axioms IGBlueprint.Lib.N21_2.measurable_diskReduction
#print axioms IGBlueprint.Lib.N21_2.assembly_restart_on
#print axioms IGBlueprint.Lib.N21_2.plane_cut_sealed_means
#print axioms IGBlueprint.Lib.N21_2.assembly_hasBanks
#print axioms IGBlueprint.Lib.N21_2.exists_entrance_restart
#print axioms IGBlueprint.Lib.N21_2.exterior_pull_step
#print axioms IGBlueprint.Lib.N4_6FieldRead.receiving_read
#print axioms IGBlueprint.Lib.N4_6FieldRead.pullAdd_congr_on
#print axioms IGBlueprint.Lib.N21_2.centered_gaussian_tendstoInMeasure
#print axioms IGBlueprint.Lib.N21_2.given_ae_fiber
#print axioms IGBlueprint.Lib.N21_2.gaussian_limit_ae
#print axioms IGBlueprint.Lib.N21_2.integral_given_bounded
#print axioms IGBlueprint.Lib.N21_2.condExp_readSigma_given
#print axioms IGBlueprint.Lib.N21_2.given_pushforward
#print axioms IGBlueprint.Lib.N21_2.exists_comb_tendsto_all
#print axioms IGBlueprint.Lib.N21_2.gaussian_eval_integral
#print axioms IGBlueprint.Lib.N21_2.gaussian_mean_tendsto_zero
#print axioms IGBlueprint.Lib.N21_2.kernelMean
#print axioms IGBlueprint.Lib.N21_2.measurable_kernelMean
#print axioms IGBlueprint.Lib.N21_2.kernelMean_coords
#print axioms IGBlueprint.Lib.N21_2.kernelMean_test
#print axioms IGBlueprint.Lib.N21_2.plane_pos_riesz_normSq
#print axioms IGBlueprint.Lib.N21_2.plane_near_covVec_tendsto
#print axioms IGBlueprint.Lib.N21_2.plane_delta_covVec_tendsto
#print axioms IGBlueprint.Lib.N21_2.plane_approx_cov_tendsto
#print axioms IGBlueprint.Lib.N21_2.entranceRadius
#print axioms IGBlueprint.Lib.N21_2.entranceRadius_pos
#print axioms IGBlueprint.Lib.N21_2.entranceRadius_tendsto
#print axioms IGBlueprint.Lib.N21_2.entranceNear
#print axioms IGBlueprint.Lib.N21_2.entranceDelta
#print axioms IGBlueprint.Lib.N21_2.entranceApprox
#print axioms IGBlueprint.Lib.N21_2.entranceDelta_mass
#print axioms IGBlueprint.Lib.N21_2.entranceApprox_away
#print axioms IGBlueprint.Lib.N21_2.entranceNear_tendsto
#print axioms IGBlueprint.Lib.N21_2.entranceNear_abs_le
#print axioms IGBlueprint.Lib.N21_2.entranceNear_mass_tendsto
#print axioms IGBlueprint.Lib.N21_2.entranceDelta_tendsto
#print axioms IGBlueprint.Lib.N21_2.entranceDelta_support
#print axioms IGBlueprint.Lib.N21_2.entranceNear_mass_bound
#print axioms IGBlueprint.Lib.N21_2.entranceDelta_uniform_bound
#print axioms IGBlueprint.Lib.N21_2.planeCov_self_prod
#print axioms IGBlueprint.Lib.N21_2.entranceDelta_planeCov_tendsto
#print axioms IGBlueprint.Lib.N21_2.ae_map_pred_standard
#print axioms IGBlueprint.Lib.N21_2.ae_entranceJoin
#print axioms IGBlueprint.Lib.N21_2.away_test_window
#print axioms IGBlueprint.Lib.N21_2.selected_plane_zeroMass
#print axioms IGBlueprint.Lib.N21_2.plane_kernel_gaussian_test
#print axioms IGBlueprint.Lib.N21_2.plane_kernel_mean_test
#print axioms IGBlueprint.Lib.N21_2.kernel_mean_represents_plane
#print axioms IGBlueprint.Lib.N4_1.record_success_family
#print axioms IGBlueprint.Lib.N4_1.ClosedForce.congr_prefix
#print axioms IGBlueprint.Lib.N4_1.record_closed_forces
#print axioms IGBlueprint.Lib.N4_1.remoteRecordDrift_split
