import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas

/-! 27.1: a small affine image of a bounded cap stays in the observed window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)

theorem CapFits {Ob : Window} {ρ : ℝ} (hr : 0 < ρ)
    (hi : ∀ z ∈ ball (0 : ℂ) ρ, z ∈ (hWin : Set ℂ) → z ∈ points Ob)
    {D : Set ℂ} (hd : D ⊆ ball (0 : ℂ) 3) {x y : ℝ} (hy : 0 < y) (h : |x| + 3*y < ρ) :
    ∀ z ∈ closure ((affChart x y).2.1 '' D), z ∈ (hWin : Set ℂ) → z ∈ points Ob := by
  intro z hz hzW
  have hsub : (affChart x y).2.1 '' D ⊆ closedBall (0 : ℂ) (|x| + 3 * y) := by
    rintro _ ⟨w, hw, rfl⟩
    have h3 : ‖w‖ < 3 := by simpa using hd hw
    rw [mem_closedBall_zero_iff]
    show ‖(x : ℂ) + (y : ℂ) * w‖ ≤ |x| + 3 * y
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hy]
    nlinarith
  have h1 := closure_minimal hsub isClosed_closedBall hz
  exact hi z (closedBall_subset_ball h h1) hzW

end IGBlueprint.Lib.N27_1
