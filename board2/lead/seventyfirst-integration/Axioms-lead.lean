import IGBlueprint.Lib.N76_1CenteredCircles
import IGBlueprint.Lib.N76_1TargetSmooth
import IGBlueprint.Lib.N76_1TestPartition
import IGBlueprint.Lib.N76_1LogEnergy
import IGBlueprint.Lib.N76_1ScalarReadings
import IGBlueprint.Lib.N76_1ReadingWeights
import IGBlueprint.Lib.N76_1Readings
import IGBlueprint.Lib.N76_1AnalyticCoefficients
import IGBlueprint.Lib.N76_1FiniteMesh
import IGBlueprint.Lib.N42_1MarkOrigin
import IGBlueprint.Lib.N76_1ChainEvent
import IGBlueprint.Lib.N76_1ProbeMass
import IGBlueprint.Lib.N42_1RecordAgreementBase
import IGBlueprint.Lib.N42_1MeanTransport
import IGBlueprint.Lib.N42_1ActiveDomain
import IGBlueprint.Lib.N76_1GaussianEdges
import IGBlueprint.Lib.N76_1ConvolutionJets
import IGBlueprint.Lib.N42_1RecordAgreement
import IGBlueprint.Lib.N42_1Iteration
import IGBlueprint.Lib.N42_1Replay

#print axioms IGBlueprint.Lib.N76_1CenteredCircles.scaledBump_rotate
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_centered_rotate
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_integral
#print axioms IGBlueprint.Lib.N76_1CenteredCircles.exists_centered_potential
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_smooth
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_support
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_integral
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel_nonneg
#print axioms IGBlueprint.Lib.N76_1TargetSmooth.targetKernel
#print axioms IGBlueprint.Lib.N76_1TestPartition.exists_finite_test_partition
#print axioms IGBlueprint.Lib.N76_1LogEnergy.integral_log_ratio_le
#print axioms IGBlueprint.Lib.N76_1LogEnergy.paired_energy_bound
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_circleTerm
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_circleConverges
#print axioms IGBlueprint.Lib.N76_1Readings.points_strip
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripShore
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_inwardTerm
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_inwardInner
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_inwardAverage
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_inwardConverges
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_areaApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_areaIntegral
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_lineApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_lineIntegral
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripApprox
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripIntegral
#print axioms IGBlueprint.Lib.N76_1Readings.quantumReadingsMeasurable
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_areaLimit
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_lengthLimit
#print axioms IGBlueprint.Lib.N76_1Readings.measurable_stripLengthLimit
#print axioms IGBlueprint.Lib.N76_1AnalyticCoefficients.exists_coefficients
#print axioms IGBlueprint.Lib.N76_1AnalyticCoefficients.uniform_tail
#print axioms IGBlueprint.Lib.N76_1FiniteMesh.code
#print axioms IGBlueprint.Lib.N76_1FiniteMesh.close_of_code_eq
#print axioms IGBlueprint.Lib.N76_1FiniteMesh.exists_representatives
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.turn_origin
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.connector_origin
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.flow_origin
#print axioms IGBlueprint.Lib.N42_1MarkOrigin.MarkOrigin
#print axioms IGBlueprint.Lib.N76_1ChainEvent.summable_net_bound
#print axioms IGBlueprint.Lib.N76_1ChainEvent.ae_bounded_edges
#print axioms IGBlueprint.Lib.N76_1ChainEvent.ae_net_event
#print axioms IGBlueprint.Lib.N76_1ProbeMass.unitCircle_ball_le
#print axioms IGBlueprint.Lib.N76_1ProbeMass.fiber_ball_le
#print axioms IGBlueprint.Lib.N76_1ProbeMass.mixture_ball_le
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.Matches
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.info_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.map_piece_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.joined_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.appended_eq
#print axioms IGBlueprint.Lib.N42_1MeanTransport.integral_of_scalar_law
#print axioms IGBlueprint.Lib.N42_1MeanTransport.mean_read
#print axioms IGBlueprint.Lib.N42_1ActiveDomain.active_pt
#print axioms IGBlueprint.Lib.N42_1ActiveDomain.chart_comp_holomorphic
#print axioms IGBlueprint.Lib.N42_1ActiveDomain.active_passive
#print axioms IGBlueprint.Lib.N76_1GaussianEdges.geometric_tail
#print axioms IGBlueprint.Lib.N76_1GaussianEdges.ae_gaussian_edges
#print axioms IGBlueprint.Lib.N76_1ConvolutionJets.convolution_jet
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.matches_push
#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_atStage
#print axioms IGBlueprint.Lib.N42_1Iteration.initial_matches
#print axioms IGBlueprint.Lib.N42_1Iteration.initialRecord
#print axioms IGBlueprint.Lib.N42_1Iteration.initial
#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_initial
#print axioms IGBlueprint.Lib.N42_1Iteration.ended
#print axioms IGBlueprint.Lib.N42_1Iteration.measurableSet_ended
#print axioms IGBlueprint.Lib.N42_1Iteration.ended_iff
#print axioms IGBlueprint.Lib.N42_1Iteration.execute
#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_execute
#print axioms IGBlueprint.Lib.N42_1Iteration.atIndex
#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_atIndex
#print axioms IGBlueprint.Lib.N42_1Iteration.step
#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_step
#print axioms IGBlueprint.Lib.N42_1Iteration.atStage
#print axioms IGBlueprint.Lib.N42_1Replay.measurable_replay
#print axioms IGBlueprint.Lib.N42_1Replay.atStage_replay
#print axioms IGBlueprint.Lib.N42_1Replay.eventField
#print axioms IGBlueprint.Lib.N42_1Replay.measurable_eventField
#print axioms IGBlueprint.Lib.N42_1Replay.eventField_eq
#print axioms IGBlueprint.Lib.N42_1Replay.replayN
#print axioms IGBlueprint.Lib.N42_1Replay.measurable_replayN
#print axioms IGBlueprint.Lib.N42_1Replay.replayN_eq_take
#print axioms IGBlueprint.Lib.N42_1Replay.replay
#print axioms IGBlueprint.Lib.N42_1Replay.replay_append
#print axioms IGBlueprint.Lib.N42_1Replay.step_replay
