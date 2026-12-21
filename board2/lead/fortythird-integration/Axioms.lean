import IGBlueprint.Lib.N21_3AppendChart
import IGBlueprint.Lib.N21_3CenterReal
import IGBlueprint.Lib.N21_3ExpLinear
import IGBlueprint.Lib.N21_3KFlow
import IGBlueprint.Lib.N21_3ModePath
import IGBlueprint.Lib.N21_3RankGen
import IGBlueprint.Lib.N21_3SlopeCalc
import IGBlueprint.Lib.N21_3SlopeIto
import IGBlueprint.Lib.N21_3SlopePhysical
import IGBlueprint.Lib.N21_3SmoothBounded
import IGBlueprint.Lib.N4_1PairedSealedGeometry
import IGBlueprint.Lib.N4_1PairedRecordHull
import IGBlueprint.Lib.N4_1PairedActiveCut
import IGBlueprint.Lib.N4_1ActualPairWindows

#print axioms IGBlueprint.Lib.N21_3.chartCLM
#print axioms IGBlueprint.Lib.N21_3.chartCLM_norm_le
#print axioms IGBlueprint.Lib.N21_3.clock_primitive
#print axioms IGBlueprint.Lib.N21_3.append_chart_ItoData
#print axioms IGBlueprint.Lib.N21_3.centerValue_explicit
#print axioms IGBlueprint.Lib.N21_3.continuous_centerValue
#print axioms IGBlueprint.Lib.N21_3.ae_center_real_increments
#print axioms IGBlueprint.Lib.N21_3.fderiv_exp_linear
#print axioms IGBlueprint.Lib.N21_3.fderiv2_exp_linear_clock_zero
#print axioms IGBlueprint.Lib.N21_3.kVel
#print axioms IGBlueprint.Lib.N21_3.continuous_kVel
#print axioms IGBlueprint.Lib.N21_3.norm_kVel
#print axioms IGBlueprint.Lib.N21_3.k_coordinate_stopped
#print axioms IGBlueprint.Lib.N21_3.actualFirst
#print axioms IGBlueprint.Lib.N21_3.actualFirst_eq
#print axioms IGBlueprint.Lib.N21_3.continuous_actualFirst
#print axioms IGBlueprint.Lib.N21_3.modeRe_actualFirst
#print axioms IGBlueprint.Lib.N21_3.modeIm_actualFirst
#print axioms IGBlueprint.Lib.N21_3.ae_modes_all_times
#print axioms IGBlueprint.Lib.N21_3.itoGen_rank_one
#print axioms IGBlueprint.Lib.N21_3.brGen_rank_one
#print axioms IGBlueprint.Lib.N21_3.ModeIndex
#print axioms IGBlueprint.Lib.N21_3.ChartIndex
#print axioms IGBlueprint.Lib.N21_3.coord
#print axioms IGBlueprint.Lib.N21_3.clockCLM
#print axioms IGBlueprint.Lib.N21_3.slopeLinear
#print axioms IGBlueprint.Lib.N21_3.slopeMap
#print axioms IGBlueprint.Lib.N21_3.transformed
#print axioms IGBlueprint.Lib.N21_3.contDiff_transformed
#print axioms IGBlueprint.Lib.N21_3.fderiv_transformed_noise
#print axioms IGBlueprint.Lib.N21_3.fderiv2_transformed_noise
#print axioms IGBlueprint.Lib.N21_3.fderiv_transformed_drift
#print axioms IGBlueprint.Lib.N21_3.slopeNoise
#print axioms IGBlueprint.Lib.N21_3.slopeDrift
#print axioms IGBlueprint.Lib.N21_3.chartActive
#print axioms IGBlueprint.Lib.N21_3.slope_ItoData_of_chart
#print axioms IGBlueprint.Lib.N21_3.physicalSlope
#print axioms IGBlueprint.Lib.N21_3.slopeMap_physical
#print axioms IGBlueprint.Lib.N21_3.chartNoise
#print axioms IGBlueprint.Lib.N21_3.chartDrift
#print axioms IGBlueprint.Lib.N21_3.cis_inward_re_im
#print axioms IGBlueprint.Lib.N21_3.transformed_noise_physical
#print axioms IGBlueprint.Lib.N21_3.transformed_drift_physical
#print axioms IGBlueprint.Lib.N21_3.brGen_congr_local
#print axioms IGBlueprint.Lib.N21_3.ItoData_comp_smooth_bdd
#print axioms IGBlueprint.Lib.N4_1.closure_inner_upper_subset_middle
#print axioms IGBlueprint.Lib.N4_1.paired_sealed_geometry
#print axioms IGBlueprint.Lib.N4_1.paired_record_hulls
#print axioms IGBlueprint.Lib.N4_1.paired_active_cut
#print axioms IGBlueprint.Lib.N4_1.actual_pair_windows
