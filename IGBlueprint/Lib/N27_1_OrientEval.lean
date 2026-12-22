import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.SphereTopology

/-! Node 27.1, card 239: the real Moebius change of the half plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)

def orientH (c d : ℝ) : Sph ≃ₜ Sph :=
  (toPole (d : ℂ)).trans ((mulH (-1) (by norm_num)).trans (shiftH (c : ℂ)))

theorem OrientEval (c d : ℝ) {z : ℂ} (hz : z ≠ (d : ℂ)) :
    orientH c d (pt z) = pt (-(z - d)⁻¹ + c) ∧ HoloAt (orientH c d) z := by
  have h : ∀ w : ℂ, w ≠ (d : ℂ) → orientH c d (pt w) = pt (-(w - d)⁻¹ + c) := by
    intro w hw
    have h1 : toPole (d : ℂ) (pt w) = pt (w - d)⁻¹ := toPole_pt (sub_ne_zero.2 hw)
    show shiftH (c : ℂ) (mulH (-1) (by norm_num) (toPole (d : ℂ) (pt w))) = _
    rw [h1, mulH_pt, shiftH_pt, neg_one_mul]
  refine ⟨h z hz, ?_⟩
  have hd : DifferentiableAt ℂ (fun w : ℂ => -(w - d)⁻¹ + c) z :=
    (((differentiableAt_id.sub_const (d : ℂ)).inv (sub_ne_zero.2 hz)).neg).add_const _
  have he : (value ∘ orientH c d ∘ pt) =ᶠ[𝓝 z] fun w : ℂ => -(w - d)⁻¹ + c := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    show value (orientH c d (pt w)) = _
    rw [h w hw]
    rfl
  exact hd.congr_of_eventuallyEq he

end IGBlueprint.Lib.N27_1
