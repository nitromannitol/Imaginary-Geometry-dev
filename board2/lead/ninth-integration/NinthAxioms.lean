import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1RestartIntervalBound
import IGBlueprint.Lib.N21_1RestartIntervalSq
import IGBlueprint.Lib.N21_1RestartShiftSum
import IGBlueprint.Lib.N4_1AdaptedChartReads
import IGBlueprint.Lib.N4_1AdaptedObstacle
import IGBlueprint.Lib.N4_1CompositeDerivatives
import IGBlueprint.Lib.N4_1PassiveAdapted
import IGBlueprint.Lib.N4_1PassiveObstacleRead
import IGBlueprint.Lib.N4_1PassiveReadCoefficients
import IGBlueprint.Lib.N4_1ReflectedMapOutMeas
import IGBlueprint.Lib.N5_3ActualPocketGraph
import IGBlueprint.Lib.N5_3FixedHolderGraph
import IGBlueprint.Lib.N5_3GraphDilation
import IGBlueprint.Lib.N5_3PairedDilation
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_3PocketFieldDilation
import IGBlueprint.Lib.N5_3PocketWordDilation
import IGBlueprint.Lib.N5_3RectangleReduction
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N5_4BufferedEvents
import IGBlueprint.Lib.N5_4MappedLanding
import IGBlueprint.Lib.N5_4PositiveRecord
import IGBlueprint.Lib.N5_4PreparedCorridor
import IGBlueprint.Lib.N5_4ReferenceHeights
import IGBlueprint.Lib.N5_4TerminalGapEnergy

#print axioms IGBlueprint.Lib.N21_1Pair.diskRechartShift
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskRechartTest_read
#print axioms IGBlueprint.Lib.N21_1Pair.exists_diskRechartTest
#print axioms IGBlueprint.Lib.N21_1Pair.restartIntervalSum_energy_le
#print axioms IGBlueprint.Lib.N21_1Pair.restartIntervalStep_sq
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_restartIntervalStep_energy
#print axioms IGBlueprint.Lib.N21_1Pair.restartRound
#print axioms IGBlueprint.Lib.N21_1Pair.measurable_restartRound
#print axioms IGBlueprint.Lib.N21_1Pair.tendsto_restartRound
#print axioms IGBlueprint.Lib.N21_1Pair.restartIntervalCoef_energy
#print axioms IGBlueprint.Lib.N21_1Pair.tendsto_restartIntervalCoef_energy
#print axioms IGBlueprint.Lib.N21_1Pair.restartIntervalCoef_energy_bound
#print axioms IGBlueprint.Lib.N21_1Pair.tendsto_restartIntervalStep_energy
#print axioms IGBlueprint.Lib.N21_1Pair.tendsto_restart_predSum_diff
#print axioms IGBlueprint.Lib.N4_1.adapted_composite_reads
#print axioms IGBlueprint.Lib.N4_1.passiveObstaclePoint
#print axioms IGBlueprint.Lib.N4_1.adapted_obstacle_mapOut
#print axioms IGBlueprint.Lib.N4_1.mobC_deriv_hasDerivAt
#print axioms IGBlueprint.Lib.N4_1.composite_spatial_derivatives
#print axioms IGBlueprint.Lib.N4_1.adapted_passive_mobC_eval
#print axioms IGBlueprint.Lib.N4_1.adapted_passive_obstacle_point
#print axioms IGBlueprint.Lib.N4_1.passive_obstacle_point_eq
#print axioms IGBlueprint.Lib.N4_1.passive_coefficients_congr
#print axioms IGBlueprint.Lib.N4_1.passiveRead_coefficients_eq
#print axioms IGBlueprint.Lib.N4_1.measurable_reflected_mapOut
#print axioms IGBlueprint.Lib.N5_3.secondPocketWord
#print axioms IGBlueprint.Lib.N5_3.secondPocketPath
#print axioms IGBlueprint.Lib.N5_3.actual_pocket_graph_chart
#print axioms IGBlueprint.Lib.N5_3.fixed_holder_graph
#print axioms IGBlueprint.Lib.N5_3.graphPath_dilation
#print axioms IGBlueprint.Lib.N5_3.coupled_dilation
#print axioms IGBlueprint.Lib.N5_3.paired_dilation
#print axioms IGBlueprint.Lib.N5_3.shifted_word_cum
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_fieldLaw_fixed
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_fieldLaw
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_across
#print axioms IGBlueprint.Lib.N5_3.pathOf_graphPath
#print axioms IGBlueprint.Lib.N5_3.shifted_pocket_graph
#print axioms IGBlueprint.Lib.N5_3.chart_lift_dilation
#print axioms IGBlueprint.Lib.N5_3.dilField_eq_pullAdd
#print axioms IGBlueprint.Lib.N5_3.pocket_field_dilation
#print axioms IGBlueprint.Lib.N5_3.pullThreshold_dilation
#print axioms IGBlueprint.Lib.N5_3.sortedPullMarks_dilation
#print axioms IGBlueprint.Lib.N5_3.pocketWord_dilation
#print axioms IGBlueprint.Lib.N5_3.all_word_rectangle_of
#print axioms IGBlueprint.Lib.N5_3.exists_uniform_pathGraph
#print axioms IGBlueprint.Lib.N5_3.uniformGraph
#print axioms IGBlueprint.Lib.N5_3.measurable_uniformGraph
#print axioms IGBlueprint.Lib.N5_3.uniformGraph_spec
#print axioms IGBlueprint.Lib.N5_3.uniformGraph_ae_eq
#print axioms IGBlueprint.Lib.N5_4.collarOpen
#print axioms IGBlueprint.Lib.N5_4.innerRecord
#print axioms IGBlueprint.Lib.N5_4.observation
#print axioms IGBlueprint.Lib.N5_4.isCompact_innerRecord
#print axioms IGBlueprint.Lib.N5_4.observation_contacts
#print axioms IGBlueprint.Lib.N5_4.exists_innerRecord
#print axioms IGBlueprint.Lib.N5_4.direct_prefix_record
#print axioms IGBlueprint.Lib.N5_4.map_direct_landing
#print axioms IGBlueprint.Lib.N5_4.positive_reference_record
#print axioms IGBlueprint.Lib.N5_4.positive_matched_reference
#print axioms IGBlueprint.Lib.N5_4.prepare_unforced_corridor
#print axioms IGBlueprint.Lib.N5_4.reference_mark_free
#print axioms IGBlueprint.Lib.N5_4.reference_heights
#print axioms IGBlueprint.Lib.N5_4.unforced_heights_near_zero
#print axioms IGBlueprint.Lib.N5_4.receiving_height
#print axioms IGBlueprint.Lib.N5_4.match_reference_heights
#print axioms IGBlueprint.Lib.N5_4.separation_decay
#print axioms IGBlueprint.Lib.N5_4.terminal_gap_energy
