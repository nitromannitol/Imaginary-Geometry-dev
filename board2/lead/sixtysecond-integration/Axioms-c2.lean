import IGBlueprint.Lib.N6_4Bank
import IGBlueprint.Lib.N6_4Tip
import IGBlueprint.Lib.N6_4Real
import IGBlueprint.Lib.N6_4Turn
import IGBlueprint.Lib.N6_4Cluster
import IGBlueprint.Lib.N6_4Launch
import IGBlueprint.Lib.N6_4RestartFamily
import IGBlueprint.Lib.N6_4RestartSample
import IGBlueprint.Lib.N6_4Landing
import IGBlueprint.Lib.N6_4Hull
import IGBlueprint.Lib.N6_4TwoChart
import IGBlueprint.Lib.N6_4TwoTurn

#print axioms IGBlueprint.Lib.N6_4.MatchChart
#print axioms IGBlueprint.Lib.N6_4.mem_marks_left
#print axioms IGBlueprint.Lib.N6_4.mem_marks_right
#print axioms IGBlueprint.Lib.N6_4.cum_const_of_noMarks
#print axioms IGBlueprint.Lib.N6_4.stdCap
#print axioms IGBlueprint.Lib.N6_4.stdCap_valid
#print axioms IGBlueprint.Lib.N6_4.points_stdCap
#print axioms IGBlueprint.Lib.N6_4.closure_stdCap
#print axioms IGBlueprint.Lib.N6_4.halfDisk_sub_cdisk
#print axioms IGBlueprint.Lib.N6_4.capMap
#print axioms IGBlueprint.Lib.N6_4.aff
#print axioms IGBlueprint.Lib.N6_4.capMap_pt
#print axioms IGBlueprint.Lib.N6_4.localCoord_capMap
#print axioms IGBlueprint.Lib.N6_4.continuous_aff
#print axioms IGBlueprint.Lib.N6_4.differentiable_aff
#print axioms IGBlueprint.Lib.N6_4.injective_aff
#print axioms IGBlueprint.Lib.N6_4.deriv_aff
#print axioms IGBlueprint.Lib.N6_4.aff_real
#print axioms IGBlueprint.Lib.N6_4.bankA
#print axioms IGBlueprint.Lib.N6_4.bankB
#print axioms IGBlueprint.Lib.N6_4.CapFits
#print axioms IGBlueprint.Lib.N6_4.aff_flat
#print axioms IGBlueprint.Lib.N6_4.CapFits.aff_disk
#print axioms IGBlueprint.Lib.N6_4.CapFits.aff_half
#print axioms IGBlueprint.Lib.N6_4.CapFits.aff_cdisk
#print axioms IGBlueprint.Lib.N6_4.CapFits.Φ_aff
#print axioms IGBlueprint.Lib.N6_4.CapFits.Φ_real
#print axioms IGBlueprint.Lib.N6_4.bankA_good
#print axioms IGBlueprint.Lib.N6_4.bankB_good
#print axioms IGBlueprint.Lib.N6_4.bank_angle
#print axioms IGBlueprint.Lib.N6_4.bank_read
#print axioms IGBlueprint.Lib.N6_4.trace_eq_run
#print axioms IGBlueprint.Lib.N6_4.part_trace_sub
#print axioms IGBlueprint.Lib.N6_4.piece_of_clock
#print axioms IGBlueprint.Lib.N6_4.prefix_of_clock
#print axioms IGBlueprint.Lib.N6_4.prefix_join
#print axioms IGBlueprint.Lib.N6_4.tail_of_prefix
#print axioms IGBlueprint.Lib.N6_4.inverseOn_self
#print axioms IGBlueprint.Lib.N6_4.nbhd_bankA
#print axioms IGBlueprint.Lib.N6_4.nbhd_bankB
#print axioms IGBlueprint.Lib.N6_4.CapFits.continuousOn_Φ
#print axioms IGBlueprint.Lib.N6_4.isCompact_nbhd
#print axioms IGBlueprint.Lib.N6_4.CapFits.bank_piece_eq
#print axioms IGBlueprint.Lib.N6_4.exists_clear_start
#print axioms IGBlueprint.Lib.N6_4.real_tip_next
#print axioms IGBlueprint.Lib.N6_4.ae_bank_agree
#print axioms IGBlueprint.Lib.N6_4.isClosed_marks
#print axioms IGBlueprint.Lib.N6_4.isOpen_ray
#print axioms IGBlueprint.Lib.N6_4.exists_rat_cap
#print axioms IGBlueprint.Lib.N6_4.ae_real_tips
#print axioms IGBlueprint.Lib.N6_4.local_turn
#print axioms IGBlueprint.Lib.N6_4.TurnRegular
#print axioms IGBlueprint.Lib.N6_4.interval_turn
#print axioms IGBlueprint.Lib.N6_4.anchored_turn
#print axioms IGBlueprint.Lib.N6_4.isPreconnected_clusterSet
#print axioms IGBlueprint.Lib.N6_4.exists_real_limit_of_fibre
#print axioms IGBlueprint.Lib.N6_4.chartLaunch
#print axioms IGBlueprint.Lib.N6_4.launch_restore
#print axioms IGBlueprint.Lib.N6_4.MatchChart.opening_radius
#print axioms IGBlueprint.Lib.N6_4.exists_opening_launch
#print axioms IGBlueprint.Lib.N6_4.opening_localField
#print axioms IGBlueprint.Lib.N6_4.ae_opening_prefix
#print axioms IGBlueprint.Lib.N6_4.ae_interior_receiving_family
#print axioms IGBlueprint.Lib.N6_4.InteriorSample
#print axioms IGBlueprint.Lib.N6_4.ae_interior_sample
#print axioms IGBlueprint.Lib.N6_4.exists_interior_graphs
#print axioms IGBlueprint.Lib.N6_4.isCompact_trace
#print axioms IGBlueprint.Lib.N6_4.tendsto_bext
#print axioms IGBlueprint.Lib.N6_4.landing_cases
#print axioms IGBlueprint.Lib.N6_4.zero_mem_closure_hull
#print axioms IGBlueprint.Lib.N6_4.landing_live
#print axioms IGBlueprint.Lib.N6_4.landing_pos
#print axioms IGBlueprint.Lib.N6_4.landing_le
#print axioms IGBlueprint.Lib.N6_4.landing_anchor
#print axioms IGBlueprint.Lib.N6_4.landing_interval
#print axioms IGBlueprint.Lib.N6_4.fillH_iff_of_isPreconnected
#print axioms IGBlueprint.Lib.N6_4.isPreconnected_halfBall
#print axioms IGBlueprint.Lib.N6_4.mem_halfBall_up
#print axioms IGBlueprint.Lib.N6_4.halfBall_common
#print axioms IGBlueprint.Lib.N6_4.hull_correspondence
#print axioms IGBlueprint.Lib.N6_4.image_avoid
#print axioms IGBlueprint.Lib.N6_4.mem_fillH_of_mem
#print axioms IGBlueprint.Lib.N6_4.fwdMapInv_notMem_trace
#print axioms IGBlueprint.Lib.N6_4.TwoChart
#print axioms IGBlueprint.Lib.N6_4.TwoChart.ξ
#print axioms IGBlueprint.Lib.N6_4.TwoChart.xi_pos
#print axioms IGBlueprint.Lib.N6_4.TwoChart.xi_eq
#print axioms IGBlueprint.Lib.N6_4.TwoChart.ofReal_mem_Hbar
#print axioms IGBlueprint.Lib.N6_4.TwoChart.good_Icc
#print axioms IGBlueprint.Lib.N6_4.TwoChart.isOpen_good
#print axioms IGBlueprint.Lib.N6_4.TwoChart.exists_interval
#print axioms IGBlueprint.Lib.N6_4.TwoChart.local_dom
#print axioms IGBlueprint.Lib.N6_4.TwoChart.isClosed_trace₂
#print axioms IGBlueprint.Lib.N6_4.TwoChart.live_interval
#print axioms IGBlueprint.Lib.N6_4.hasDerivAt_fwdMapInv'
#print axioms IGBlueprint.Lib.N6_4.TwoChart.ψ
#print axioms IGBlueprint.Lib.N6_4.TwoChart.μ
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.diff
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.maps
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.inj
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.fibre
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.inv
#print axioms IGBlueprint.Lib.N6_4.TwoChart.Live.lift
#print axioms IGBlueprint.Lib.N6_4.TwoChart.tendsto_chart
#print axioms IGBlueprint.Lib.N6_4.TwoChart.halfBall_mem
#print axioms IGBlueprint.Lib.N6_4.TwoChart.real_limit
#print axioms IGBlueprint.Lib.N6_4.TwoChart.turnRegular
#print axioms IGBlueprint.Lib.N6_4.TwoChart.anchor_limit
#print axioms IGBlueprint.Lib.N6_4.TwoChart.tip_turn
