import IGBlueprint.S09
import IGBlueprint.Lib.N8_2Cap
import IGBlueprint.Lib.N8_2Split
import IGBlueprint.Lib.N8_2FarCum
import IGBlueprint.Lib.N8_2Lift
import IGBlueprint.Lib.N8_2Chain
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
