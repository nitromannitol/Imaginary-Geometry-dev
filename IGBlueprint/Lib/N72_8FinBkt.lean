import IGBlueprint.Lib.N72_8FinBktMir
import IGBlueprint.Lib.N72_8FinBktEnd

/-!
# Node 72.8: `BackTurn`

`backTurn`: the program is mirrored, so that its line is beyond `m` on the right (`left_come`). There the old and the new program are compared stage by stage as for `TurnStep`
(`sim_two`), but the link has the angle `φ` at which the reading beyond `m` is `k - 4`, and not the angle `θ` of the last strand. The new strand comes to `q` before its end, since its
weight there is `k - 4 > -2`. `stgS_of` reads this in the old plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib

/-- **The change of the target at a wall of the weight `-2`.** -/
theorem Fsc.backTurn : Fsc.BackTurn := by
  intro k b u θ s m hk hk3 hb hU ha hθ hm hF E hE hE'
  filter_upwards [Bkt.left_come hk (by linarith) hb hU ha hθ hm hF hE hE'] with h h1 c q hA
  obtain ⟨b', V, n, T, y, hi, hP, hL, hC⟩ := h1 c q hA
  obtain ⟨a1, -, -, a4, ⟨c₀, hc₀, -⟩, a6, -⟩ := hA
  refine Bkt.stgS_of hm hP hi (hL n) hC (N43_4Fin.part_simple a1 (hc₀.1.trans_lt hc₀.2) a6.le) ?_
  have h2 : ((N72_7Fin.Fot.cu k b (N72_7Fin.Fot.up u θ s) h).part 0 c).finish = _ := N60_4Fin.part_finish _ _ _
  rw [← a4, ← h2]; rfl

end IGBlueprint.Lib.N72_8Fin
