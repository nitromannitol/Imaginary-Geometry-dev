import IGBlueprint.Lib.N8_2Fin
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 8.2, without hypotheses

`n8_2`: `n8_2_of` with the proof of node 7.3 (`N7_3Fin.n7_3_of`).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint

/-- **Node 8.2**, changing the top displacement. -/
theorem n8_2 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_of N7_3Fin.n7_3_of k hk M hm u hu h b hc hb

end IGBlueprint.Lib.N8_2Fin
