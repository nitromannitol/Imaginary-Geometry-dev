import IGBlueprint.Lib.N8_2ArcUpEnd
import IGBlueprint.Lib.N8_2ArcClose
import IGBlueprint.Lib.N8_2ArcCharts

/-! Node 8.2: no restriction at the near end. -/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib

/-- Node 8.2. -/
theorem n8_2_strict (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.top < 0) (b : ℕ → ℝ)
    (hc : ∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) (hb : Tendsto b atTop atTop) :
    u.shieldLimit (fun n => u.changeTop (b n)) k .left M :=
  n8_2_of_obsClose k hk (fun _ hw htop _ hθ => obs_close_of far_chart hw htop hθ
    fun _ hz hl => last_chart hk hw htop hz hl) M hm u hu h b hc hb

end IGBlueprint.Lib.N8_2Arc
