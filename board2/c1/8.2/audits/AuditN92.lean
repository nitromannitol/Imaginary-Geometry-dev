import IGBlueprint.S09
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2FarCum
import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Chain
import IGBlueprint.Lib.N8_2TV
import IGBlueprint.Lib.N8_2Totals
import IGBlueprint.Lib.N8_2ReadMeas
import IGBlueprint.Lib.N8_2Match
import IGBlueprint.Lib.N8_2Iter
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N8_2Markov
import IGBlueprint.Lib.N8_2Hull
import IGBlueprint.Lib.N8_2FarGap
import IGBlueprint.Lib.N8_2DensCoup
-- C1 audit: the unfolded Lib premise N92 is exactly the frozen n9_2 (CapPower, approaches unfolded).
open IGBlueprint
example (k : ℝ) (hk : ordinary k) : Lib.N8_2Cap.N92 k := n9_2 k hk
example (k : ℝ) (h : Lib.N8_2Cap.N92 k) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧ CapPower k B (avoid k) (avoid k) a C := h
#print axioms Lib.N8_2Cap.tendsto_meet_ball
#print axioms Lib.N8_2Cap.meets_translate
#print axioms Lib.N8_2Split.recordNear_of_match
#print axioms Lib.N8_2Split.downMatch_of_levels
#print axioms Lib.N8_2FarCum.protected_far
#print axioms Lib.N8_2Lift.record_stepWith_lift
#print axioms Lib.N8_2Lift.connect_lift
#print axioms Lib.N8_2Lift.connect_lift_last
#print axioms Lib.N8_2Lift.ready_farLeft_iff
#print axioms Lib.N8_2FarCum.protected_far_last
#print axioms Lib.N8_2Chain.cursor_succ_of_ready
#print axioms Lib.N8_2Chain.stage_given
#print axioms Lib.N8_2Split.near_of_given_tv
#print axioms Lib.N8_2Split.nearTop_of_recordsTV
#print axioms Lib.N8_2TV.tvLe_of_coupling
#print axioms Lib.N8_2TV.tvLe_bind
#print axioms Lib.N8_2TV.near_of_tvLe
#print axioms Lib.N8_2Split.nearTop_of_readingTV
#print axioms Lib.N8_2Heights.atNewRoot_heights
#print axioms Lib.N8_2TV.farStage_tv
#print axioms Lib.N8_2TV.farStage_tv_on
#print axioms Lib.N8_2Totals.total_atNewRoot
#print axioms Lib.N8_2Totals.total_cursor
#print axioms Lib.N8_2Totals.cum_left_zero_of_last
#print axioms Lib.N8_2Totals.total_passWord_left
#print axioms Lib.N8_2Totals.last_facts
#print axioms Lib.N8_2Totals.protected_at_last
#print axioms Lib.N8_2Totals.protected_at_last_of_ok
#print axioms Lib.N8_2ReadMeas.measurable_readKernel
#print axioms Lib.N8_2Match.recordNearTV_of_match
#print axioms Lib.N8_2Match.upMatchTV_of_lift
#print axioms Lib.N8_2Match.nearTop_of_matchTV
#print axioms Lib.N8_2Match.upMatchTV_of_kernelLift
#print axioms Lib.N8_2Iter.tvLe_chain
#print axioms Lib.N8_2Iter.tvLe_chain_bounded
#print axioms Lib.N8_2Mirror.stageLaw_swap
#print axioms Lib.N8_2Mirror.leftFiniteLife
#print axioms Lib.N8_2Markov.compProd_map_eq_bind
#print axioms Lib.N8_2Markov.map_step_of_given
#print axioms Lib.N8_2Markov.map_stop_step
#print axioms Lib.N8_2Markov.map_iterate_of_given
#print axioms Lib.N8_2Hull.fwdHull_subset_small
#print axioms Lib.N8_2Hull.norm_fwdMapInv_sub_small
#print axioms Lib.N8_2FarGap.vL_le_start
#print axioms Lib.N8_2FarGap.start_le_vR
#print axioms Lib.N8_2FarGap.abs_driftL_le
#print axioms Lib.N8_2FarGap.abs_driftR_le
#print axioms Lib.N8_2FarGap.eAcc_le_of_bound
#print axioms Lib.N8_2FarGap.eCut_eq_of_bound
#print axioms Lib.N8_2FarGap.driver_time_of_hull
#print axioms Lib.N8_2FarGap.far_drift_energy
#print axioms Lib.N8_2DensCoup.exists_coupling_of_density
