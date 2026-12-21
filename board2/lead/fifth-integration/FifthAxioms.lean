import IGBlueprint.Lib.N25_5BankChartEnergy
import IGBlueprint.Lib.N25_5BankChartInverse
import IGBlueprint.Lib.N25_5BankComplete
import IGBlueprint.Lib.N25_5BankCovariance
import IGBlueprint.Lib.N25_5BankDenseMoment
import IGBlueprint.Lib.N25_5BankDyadic
import IGBlueprint.Lib.N25_5BankHarmonic
import IGBlueprint.Lib.N25_5BankHyp
import IGBlueprint.Lib.N25_5BankKernelBound
import IGBlueprint.Lib.N25_5BankLocalL1
import IGBlueprint.Lib.N25_5BankOddTest
import IGBlueprint.Lib.N25_5BankPairing
import IGBlueprint.Lib.N25_5BankProbe
import IGBlueprint.Lib.N25_5BankProbeRead
import IGBlueprint.Lib.N25_5BankPull
import IGBlueprint.Lib.N25_5BankRandomMoment
import IGBlueprint.Lib.N25_5BankRandomPull
import IGBlueprint.Lib.N25_5BankRead
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N25_5BankWeak
import IGBlueprint.Lib.N25_5BankWeyl
import IGBlueprint.Lib.N26_2
import IGBlueprint.Lib.N26_2Base
import IGBlueprint.Lib.N26_2Calc
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N26_6
import IGBlueprint.Lib.N26_6Base
import IGBlueprint.Lib.N26_6O
import IGBlueprint.Lib.N26_6OddBase
import IGBlueprint.Lib.N4_1ActualTargetRate
import IGBlueprint.Lib.N4_1PassiveFlow
import IGBlueprint.Lib.N4_1PassiveRead
import IGBlueprint.Lib.N4_1TargetChart
import IGBlueprint.Lib.N4_6CompactInverse
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N4_6InverseCurveCode
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.S25Bank

#print axioms IGBlueprint.Lib.N25_5BankChartEnergy.bankChart_collar_energy_le
#print axioms IGBlueprint.Lib.N25_5BankChartEnergy.bankChart_collar_sq_le
#print axioms IGBlueprint.Lib.N25_5BankChartEnergy.bankChart_conformal
#print axioms IGBlueprint.Lib.N25_5BankChartInverse.exists_recorded_chart_inverse
#print axioms IGBlueprint.Lib.N25_5BankChartInverse.exists_recorded_compact_inverse
#print axioms IGBlueprint.Lib.N25_5BankChartInverse.isClosed_mem_range
#print axioms IGBlueprint.Lib.N25_5BankComplete.splitMean_oddAcross
#print axioms IGBlueprint.Lib.N25_5BankCovariance.admissible_of_pair_bound
#print axioms IGBlueprint.Lib.N25_5BankCovariance.bankPush_admissible
#print axioms IGBlueprint.Lib.N25_5BankCovariance.bankPush_cov_le
#print axioms IGBlueprint.Lib.N25_5BankCovariance.bankPush_cov_smul_self
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.SupportIdx
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.dense_supportSeq
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.exists_supportIdx
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.lintegral_sq_le_of_dense
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.supportK
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.supportSeq
#print axioms IGBlueprint.Lib.N25_5BankDenseMoment.supportTest
#print axioms IGBlueprint.Lib.N25_5BankDyadic.ae_bankTest_tendsto_zero
#print axioms IGBlueprint.Lib.N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
#print axioms IGBlueprint.Lib.N25_5BankHarmonic.harmonicDist_sub_of_le
#print axioms IGBlueprint.Lib.N25_5BankHarmonic.harmonic_bank_difference
#print axioms IGBlueprint.Lib.N25_5BankKernelBound.BankChars
#print axioms IGBlueprint.Lib.N25_5BankKernelBound.bankKernel_sq_le
#print axioms IGBlueprint.Lib.N25_5BankKernelBound.tsupport_push_subset
#print axioms IGBlueprint.Lib.N25_5BankLocalL1.ae_integrable_bankStrip
#print axioms IGBlueprint.Lib.N25_5BankLocalL1.ae_integrable_halfDisk
#print axioms IGBlueprint.Lib.N25_5BankLocalL1.ae_locallyIntegrable_oddExt
#print axioms IGBlueprint.Lib.N25_5BankLocalL1.locallyIntegrable_oddExt_of_upper
#print axioms IGBlueprint.Lib.N25_5BankOddTest.integral_oddBank_mul
#print axioms IGBlueprint.Lib.N25_5BankOddTest.laplacian_antisym
#print axioms IGBlueprint.Lib.N25_5BankOddTest.oddBank_eq_sub
#print axioms IGBlueprint.Lib.N25_5BankPairing.bankBijection
#print axioms IGBlueprint.Lib.N25_5BankPairing.bankChart_pair_sq
#print axioms IGBlueprint.Lib.N25_5BankPairing.bankImage
#print axioms IGBlueprint.Lib.N25_5BankPairing.bank_pair_sq
#print axioms IGBlueprint.Lib.N25_5BankProbe.integral_meanTest
#print axioms IGBlueprint.Lib.N25_5BankProbe.integral_scaledRadial
#print axioms IGBlueprint.Lib.N25_5BankProbe.meanTest
#print axioms IGBlueprint.Lib.N25_5BankProbe.meanTest_fun
#print axioms IGBlueprint.Lib.N25_5BankProbe.meanTest_sq_le
#print axioms IGBlueprint.Lib.N25_5BankProbe.tsupport_meanTest
#print axioms IGBlueprint.Lib.N25_5BankProbe.tsupport_scaledRadial
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.bankStrip
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.bank_probe_geometry
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.isOpen_probeRect
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.localProbe
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.measurableSet_bankStrip
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.measurable_localProbe_read
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.probeRect
#print axioms IGBlueprint.Lib.N25_5BankProbeRead.probeRect_subset_bankRect
#print axioms IGBlueprint.Lib.N25_5BankPull.bankPullCut
#print axioms IGBlueprint.Lib.N25_5BankPull.bankPullCut_real
#print axioms IGBlueprint.Lib.N25_5BankPull.hasCompactSupport_bankPullCut
#print axioms IGBlueprint.Lib.N25_5BankPull.smooth_bankPullCut
#print axioms IGBlueprint.Lib.N25_5BankRandomMoment.exists_pulled_residual
#print axioms IGBlueprint.Lib.N25_5BankRandomPull.exists_pullback_on
#print axioms IGBlueprint.Lib.N25_5BankRandomPull.exists_recorded_pullback
#print axioms IGBlueprint.Lib.N25_5BankRead.pullAdd_zero_bank
#print axioms IGBlueprint.Lib.N25_5BankRead.residual_difference_bank
#print axioms IGBlueprint.Lib.N25_5BankTests.bankRect_subset_ball
#print axioms IGBlueprint.Lib.N25_5BankTests.bankTest_cov_decay
#print axioms IGBlueprint.Lib.N25_5BankTests.bankTest_exact
#print axioms IGBlueprint.Lib.N25_5BankTests.transverse_compact
#print axioms IGBlueprint.Lib.N25_5BankTests.transverse_integral_sq
#print axioms IGBlueprint.Lib.N25_5BankTests.transverse_smooth
#print axioms IGBlueprint.Lib.N25_5BankTests.transverse_support
#print axioms IGBlueprint.Lib.N25_5BankTests.transverse_support_rect
#print axioms IGBlueprint.Lib.N25_5BankWeak.ae_bankTest_of_compact
#print axioms IGBlueprint.Lib.N25_5BankWeak.ae_oddAcross_of_collarMoment
#print axioms IGBlueprint.Lib.N25_5BankWeak.lapTestCLM
#print axioms IGBlueprint.Lib.N25_5BankWeak.lapTestCLM_fun
#print axioms IGBlueprint.Lib.N25_5BankWeak.weak_lap_of_distGen
#print axioms IGBlueprint.Lib.N25_5BankWeyl.oddAcross_of_weak
#print axioms IGBlueprint.Lib.N25_5BankWeyl.oddBank
#print axioms IGBlueprint.Lib.N25_5BankWeyl.oddBank_star
#print axioms IGBlueprint.Lib.N26_2.ConditionalField
#print axioms IGBlueprint.Lib.N26_2.abs_gradInner_le
#print axioms IGBlueprint.Lib.N26_2.abs_le_of_lintegral
#print axioms IGBlueprint.Lib.N26_2.abs_oddExt_le
#print axioms IGBlueprint.Lib.N26_2.ae_eventually_lintegral_lt
#print axioms IGBlueprint.Lib.N26_2.ae_scale_bound
#print axioms IGBlueprint.Lib.N26_2.aestronglyMeasurable_oddExt
#print axioms IGBlueprint.Lib.N26_2.aff_image_closedBall
#print axioms IGBlueprint.Lib.N26_2.aff_shift
#print axioms IGBlueprint.Lib.N26_2.bumpField
#print axioms IGBlueprint.Lib.N26_2.bumpField_eq
#print axioms IGBlueprint.Lib.N26_2.chartBound
#print axioms IGBlueprint.Lib.N26_2.exists_bump
#print axioms IGBlueprint.Lib.N26_2.halfDisk_subset_ball
#print axioms IGBlueprint.Lib.N26_2.harmonic_oddExt_punct
#print axioms IGBlueprint.Lib.N26_2.hvalue_eq
#print axioms IGBlueprint.Lib.N26_2.im_star
#print axioms IGBlueprint.Lib.N26_2.integrableOn_logIm
#print axioms IGBlueprint.Lib.N26_2.integrable_lap_mul
#print axioms IGBlueprint.Lib.N26_2.integral_lap_conj
#print axioms IGBlueprint.Lib.N26_2.isOpen_halfDisk
#print axioms IGBlueprint.Lib.N26_2.isOpen_lowDisk
#print axioms IGBlueprint.Lib.N26_2.laplacian_comp_conj'
#print axioms IGBlueprint.Lib.N26_2.laplacian_mul'
#print axioms IGBlueprint.Lib.N26_2.lintegral_exp_abs_add_le
#print axioms IGBlueprint.Lib.N26_2.lintegral_exp_abs_condExp_le
#print axioms IGBlueprint.Lib.N26_2.lintegral_exp_bump_le
#print axioms IGBlueprint.Lib.N26_2.locallyIntegrableOn_oddExt
#print axioms IGBlueprint.Lib.N26_2.logIm
#print axioms IGBlueprint.Lib.N26_2.logIm_nonneg
#print axioms IGBlueprint.Lib.N26_2.lowDisk
#print axioms IGBlueprint.Lib.N26_2.measurable_bumpField
#print axioms IGBlueprint.Lib.N26_2.mem_halfDisk
#print axioms IGBlueprint.Lib.N26_2.oddExt
#print axioms IGBlueprint.Lib.N26_2.oddExt_conj
#print axioms IGBlueprint.Lib.N26_2.oddExt_eq_oddExtension
#print axioms IGBlueprint.Lib.N26_2.oddExt_of_neg
#print axioms IGBlueprint.Lib.N26_2.oddExt_of_pos
#print axioms IGBlueprint.Lib.N26_2.removable_access
#print axioms IGBlueprint.Lib.N26_2.removable_of_weak
#print axioms IGBlueprint.Lib.N26_2.removable_of_weak_chart
#print axioms IGBlueprint.Lib.N26_2.star_mem_ball
#print axioms IGBlueprint.Lib.N26_2.tsupport_subset_of_eventually
#print axioms IGBlueprint.Lib.N26_2.volume_im_eq_zero
#print axioms IGBlueprint.Lib.N26_2.weak_oddExt
#print axioms IGBlueprint.Lib.N26_2.weak_odd_core
#print axioms IGBlueprint.Lib.N26_2.weak_of_odd
#print axioms IGBlueprint.Lib.N26_6.Bm
#print axioms IGBlueprint.Lib.N26_6.Bm_const
#print axioms IGBlueprint.Lib.N26_6.Bm_le
#print axioms IGBlueprint.Lib.N26_6.Bm_nonneg
#print axioms IGBlueprint.Lib.N26_6.Bm_zero
#print axioms IGBlueprint.Lib.N26_6.E_bound
#print axioms IGBlueprint.Lib.N26_6.Gd
#print axioms IGBlueprint.Lib.N26_6.Gd_zero
#print axioms IGBlueprint.Lib.N26_6.Gp
#print axioms IGBlueprint.Lib.N26_6.Gp_nonneg
#print axioms IGBlueprint.Lib.N26_6.Gp_zero
#print axioms IGBlueprint.Lib.N26_6.Mf
#print axioms IGBlueprint.Lib.N26_6.Rf
#print axioms IGBlueprint.Lib.N26_6.Th
#print axioms IGBlueprint.Lib.N26_6.abs_mul_Gp_le
#print axioms IGBlueprint.Lib.N26_6.abs_sq_mul_Gd_le
#print axioms IGBlueprint.Lib.N26_6.bank_eq
#print axioms IGBlueprint.Lib.N26_6.bank_eq_of_locallyIntegrable
#print axioms IGBlueprint.Lib.N26_6.bb
#print axioms IGBlueprint.Lib.N26_6.bb_spec
#print axioms IGBlueprint.Lib.N26_6.bumpIn_spec
#print axioms IGBlueprint.Lib.N26_6.contDiff_Th
#print axioms IGBlueprint.Lib.N26_6.contDiff_th
#print axioms IGBlueprint.Lib.N26_6.continuous_Bm
#print axioms IGBlueprint.Lib.N26_6.continuous_Gd
#print axioms IGBlueprint.Lib.N26_6.continuous_Gp
#print axioms IGBlueprint.Lib.N26_6.dI
#print axioms IGBlueprint.Lib.N26_6.exists_bound_mul
#print axioms IGBlueprint.Lib.N26_6.fderiv_Th
#print axioms IGBlueprint.Lib.N26_6.gb
#print axioms IGBlueprint.Lib.N26_6.harm_step
#print axioms IGBlueprint.Lib.N26_6.harm_step_of_locallyIntegrable
#print axioms IGBlueprint.Lib.N26_6.hasDerivAt_Bm
#print axioms IGBlueprint.Lib.N26_6.hasDerivAt_Gp
#print axioms IGBlueprint.Lib.N26_6.hasDerivAt_th
#print axioms IGBlueprint.Lib.N26_6.hasFDerivAt_Th
#print axioms IGBlueprint.Lib.N26_6.hasFDerivAt_cim
#print axioms IGBlueprint.Lib.N26_6.integrable_mul_test
#print axioms IGBlueprint.Lib.N26_6.integral_even
#print axioms IGBlueprint.Lib.N26_6.laplacian_Th
#print axioms IGBlueprint.Lib.N26_6.mul_Gp_large
#print axioms IGBlueprint.Lib.N26_6.n26_6_of_odd
#print axioms IGBlueprint.Lib.N26_6.odd_case
#print axioms IGBlueprint.Lib.N26_6.odd_case_single_of_locallyIntegrable
#print axioms IGBlueprint.Lib.N26_6.odd_taylor
#print axioms IGBlueprint.Lib.N26_6.sq_mul_Gd_large
#print axioms IGBlueprint.Lib.N26_6.supp_bank
#print axioms IGBlueprint.Lib.N26_6.tendsto_mul_Gp
#print axioms IGBlueprint.Lib.N26_6.tendsto_sq_mul_Gd
#print axioms IGBlueprint.Lib.N26_6.tendsto_th
#print axioms IGBlueprint.Lib.N26_6.th
#print axioms IGBlueprint.Lib.N26_6.th_large
#print axioms IGBlueprint.Lib.N26_6.th_le_one
#print axioms IGBlueprint.Lib.N26_6.th_nonneg
#print axioms IGBlueprint.Lib.N26_6.th_zero
#print axioms IGBlueprint.Lib.N26_6.two_Gp_add
#print axioms IGBlueprint.Lib.N26_6.weak_of_odd_smooth
#print axioms IGBlueprint.Lib.N26_6.weak_of_odd_smooth_single
#print axioms IGBlueprint.Lib.N26_6.β_zero_of_ge
#print axioms IGBlueprint.Lib.N26_6.β_zero_of_le
#print axioms IGBlueprint.Lib.N4_1.exists_passive_pullData
#print axioms IGBlueprint.Lib.N4_1.exists_passive_pullData_beyond
#print axioms IGBlueprint.Lib.N4_1.launch_actual_target_rate
#print axioms IGBlueprint.Lib.N4_1.launch_anchor_off_filled_prefix
#print axioms IGBlueprint.Lib.N4_1.launch_inner_edge_upper
#print axioms IGBlueprint.Lib.N4_1.launch_inner_fill
#print axioms IGBlueprint.Lib.N4_1.launch_prefix_subset
#print axioms IGBlueprint.Lib.N4_1.launch_target_hull_data
#print axioms IGBlueprint.Lib.N4_1.passiveRead
#print axioms IGBlueprint.Lib.N4_1.passiveRead_adapted
#print axioms IGBlueprint.Lib.N4_1.passiveRead_eq_of_pullData
#print axioms IGBlueprint.Lib.N4_1.pullData_passiveRead
#print axioms IGBlueprint.Lib.N4_1.right_anchor_wall_pos
#print axioms IGBlueprint.Lib.N4_1.targetChange_eq_anchor_affine
#print axioms IGBlueprint.Lib.N4_6CompactInverse.exists_measurable_compact_inverse
#print axioms IGBlueprint.Lib.N4_6CompactInverse.isClosed_collision
#print axioms IGBlueprint.Lib.N4_6CompactInverse.measurableSet_injective
#print axioms IGBlueprint.Lib.N4_6FieldCode.exists_distribution_code
#print axioms IGBlueprint.Lib.N4_6FieldCode.exists_pullAdd_version
#print axioms IGBlueprint.Lib.N4_6FieldRandom.exists_measurable_deriv_at
#print axioms IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family
#print axioms IGBlueprint.Lib.N4_6SegmentCode.exists_inverse_curve_code
#print axioms IGBlueprint.Lib.N4_6TestCode.exists_supported_test_code
#print axioms IGBlueprint.Lib.N4_6TestCode.exists_test_pairing_version
#print axioms IGBlueprint.n25_5
