import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far

/-! Node 27.1, card 69: rotating the disc coordinate. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut
open HydroBdry

theorem mulH_image_disc {c : ℂ} (hc : ‖c‖ = 1) (hn : c ≠ 0) : (mulH c hn) '' disc = disc := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨c * z, ?_, rfl⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    exact mem_ball_zero_iff.2 (by rwa [norm_mul, hc, one_mul])
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    refine ⟨pt (z / c), ⟨z / c, mem_ball_zero_iff.2 (by rwa [norm_div, hc, div_one]), rfl⟩, ?_⟩
    rw [mulH_pt, mul_div_cancel₀ z hn]

theorem RotateDisc {U : Set Sph} {g : SphereMap} (hg : Extended g disc U)
    {c : ℂ} (hc : ‖c‖ = 1) (hn : c ≠ 0) :
    Extended (g ∘ (mulH c hn)) disc U := by
  refine extended_comp hg (mulH_image_disc hc hn) hg.1.1 (fun z _ => ?_)
  refine ⟨c * z, mulH_pt c hn z, ?_⟩
  show DifferentiableAt ℂ (fun w : ℂ => c * w) z
  fun_prop

end IGBlueprint.Lib.N27_1
