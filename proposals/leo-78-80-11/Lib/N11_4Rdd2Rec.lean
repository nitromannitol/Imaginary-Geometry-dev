import IGBlueprint.Lib.N11_4Rdd2Defs
import IGBlueprint.Lib.S2_N11_4WalkRoot

/-! # Node 11.4: `RecPart`, proved

The records of the walks of the test, with their missing ends, are a Borel set (`record_image` of the walk half). -/

set_option autoImplicit false
open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib.N11_4

/-- **`RecPart`**, for any condition on the labels which says that they are valid. -/
theorem recPart {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A) (p : Profile) :
    RecPart Adm p := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL A hA
  refine ⟨40*L + 1, fun C _ D hD _ => ?_⟩
  have h := (record_image hL (hAdm hA).1 C (D := D) (p := p) (by linarith)).1
  rwa [← image_congr fun w hw => recEnds_read hw] at h

end IGBlueprint.Lib.N11_4Rdd2
