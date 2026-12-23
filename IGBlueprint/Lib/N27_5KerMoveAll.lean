import IGBlueprint.Lib.N27_5KerMove
import IGBlueprint.Lib.N27_5FinTrans

/-!
# Node 27.5: the conditional laws move with conformal charts

`clMove`: the statement `ClMove`, from `cl_move` and `cl_move_trace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint

/-- **The conditional laws move with conformal charts.** -/
theorem clMove {k : ℝ} (hk : flowing k) : ClMove k := by
  intro D V F G A C X hX hDX m hm c z w hw hz
  filter_upwards [cl_move hk C hX hDX hm c hw hz, cl_move_trace hk C hX hDX hm c hw hz] with g h1 h2 U h hU he
  exact ⟨h1 U h hU he, h2 U h hU he⟩

end IGBlueprint.Lib.N27_5Fin
