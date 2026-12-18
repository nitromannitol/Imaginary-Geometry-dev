import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.N21_1PairExtendedDrift

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- The extended path equations expressed directly through the three
extended drift densities. -/
theorem ExtendedPairPath.read_densities {q μ l r : ℝ} {R : ℝ → ℝ}
    (hRc : Continuous R) {B X Y W : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h : ExtendedPairPath q μ l r R B X Y W T) (hXc : Continuous X) (hYc : Continuous Y) :
    ∀ t ≤ T,
      (IntervalIntegrable (fun u : ℝ => extendedDx q μ l r R (X u.toNNReal) (Y u.toNNReal)) volume 0 t ∧
       IntervalIntegrable (fun u : ℝ => extendedDy q μ l r R (X u.toNNReal) (Y u.toNNReal)) volume 0 t ∧
       IntervalIntegrable (fun u : ℝ => extendedDW q μ l r R (X u.toNNReal) (Y u.toNNReal)) volume 0 t) ∧
      X t = X 0+Real.sqrt q*B t+∫ u in (0:ℝ)..t, extendedDx q μ l r R (X u.toNNReal) (Y u.toNNReal) ∧
      Y t = Y 0-Real.sqrt q*B t+∫ u in (0:ℝ)..t, extendedDy q μ l r R (X u.toNNReal) (Y u.toNNReal) ∧
      W t = W 0+Real.sqrt q*B t+∫ u in (0:ℝ)..t, extendedDW q μ l r R (X u.toNNReal) (Y u.toNNReal) := by
  intro t ht
  have h' := h.restrict ht
  have hix : IntervalIntegrable (fun u : ℝ => 2/X u.toNNReal+R (X u.toNNReal)) volume 0 t := by
    simp only [div_eq_mul_inv]
    exact (h'.intX.const_mul _).add ((hRc.comp (hXc.comp continuous_real_toNNReal)).intervalIntegrable _ _)
  have hiy : IntervalIntegrable (fun u : ℝ => 2/Y u.toNNReal+R (Y u.toNNReal)) volume 0 t := by
    simp only [div_eq_mul_inv]
    exact (h'.intY.const_mul _).add ((hRc.comp (hYc.comp continuous_real_toNNReal)).intervalIntegrable _ _)
  refine ⟨⟨(intervalIntegrable_const.add (hix.const_mul _)).sub (hiy.const_mul _),
    (intervalIntegrable_const.add (hiy.const_mul _)).sub (hix.const_mul _),
    (intervalIntegrable_const.sub (hiy.const_mul _)).add (hix.const_mul _)⟩,?_⟩
  obtain ⟨hx,hy,hw⟩ := h.eq t ht
  unfold extendedDx extendedDy extendedDW
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hix.const_mul _)) (hiy.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hix.const_mul _),
    intervalIntegral.integral_sub (intervalIntegrable_const.add (hiy.const_mul _)) (hix.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hiy.const_mul _),
    intervalIntegral.integral_add (intervalIntegrable_const.sub (hiy.const_mul _)) (hix.const_mul _),
    intervalIntegral.integral_sub intervalIntegrable_const (hiy.const_mul _)]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul,sub_zero]
  exact ⟨by rw [hx]; ring,by rw [hy]; ring,by rw [hw]; ring⟩

end IGBlueprint.Lib.N21_1Pair
