import IGBlueprint.Lib.N4_1TargetIntervalFlow
import IGBlueprint.Lib.N4_1FixedCollarRectangle
import InteractingSLE.Foundations.Loewner.ConformalImageFullClearance

/-! The whole protected real interval contains the centered driver,
so its uniform clearance is also genuine driver clearance. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem driver_clearance_of_interval {V : ℝ → ℝ} (hV : Continuous V) (hV0 : V 0 = 0)
    {T l r δ : ℝ} (hT : 0 ≤ T) (hl : l < 0) (hr : 0 < r) {u v : ℝ → ℂ}
    (hu : IsForwardSol V (l : ℂ) T u) (hv : IsForwardSol V (r : ℂ) T v)
    {K : Set ℂ} (hclear : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc (fwdMap V t l).re (fwdMap V t r).re,
      ∀ z ∈ closure (fwdMap V t '' K), δ ≤ ‖z-(y : ℂ)‖) :
    ∀ t ∈ Icc 0 T, Disjoint (ball (V t : ℂ) δ) (obstacle V K t) := by
  intro t ht
  have hl' : (fwdMap V t l).re < 0 := by
    rw [fwdMap_eq_of_isForwardSol hV hu ht]
    exact QuantumZipper.re_neg_isForwardSol_real hV hT hu (by rwa [hV0]) t ht
  have hr' : 0 < (fwdMap V t r).re := by
    rw [fwdMap_eq_of_isForwardSol hV hv ht]
    exact QuantumZipper.re_pos_isForwardSol_real hV hT hv (by rwa [hV0]) t ht
  refine Set.disjoint_left.2 fun z hz hze => ?_
  have h := uncentered_interval_clearance hclear t ht (V t) ⟨by linarith,by linarith⟩ z hze
  rw [mem_ball,dist_eq_norm] at hz
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.driver_clearance_of_interval
