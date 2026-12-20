import IGBlueprint.Lib.N4_1AmbientCumulativeRead
import IGBlueprint.Lib.N4_1AmbientCommonReferenceTest

/-! The paired reference tested initial means agree after scaling and
aggregation of coincident marks. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N61_1

theorem ambient_common_cumulative_initial_mean {q : ℝ} {w v : Word} {c : ℝ} (hc : 0<c)
    (hw : w.ordered) (hv : (wdil c⁻¹ v).ordered)
    (h : ∀ s r, w.cum s r=(wdil c⁻¹ v).cum s r) (ξ η : HTest)
    (hpair : ∀ u, against u ξ=against (fun z => u (z/(c:ℂ))) η) :
    against (w.mean q) ξ=against (v.mean q) η := by
  have he : against (w.mean q) ξ=against ((wdil c⁻¹ v).mean q) ξ := by
    unfold against
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z∈H
    · rw [ambient_cumulative_initial_mean hw hv h q hz]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (ξ.tsupport_subset h)),mul_zero,mul_zero]
  rw [he]
  exact ambient_common_reference_initial_mean hc rfl ξ η hpair

end IGBlueprint.Lib.N4_1
