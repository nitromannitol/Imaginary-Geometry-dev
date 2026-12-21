import IGBlueprint.Lib.N76_1ReadBasics
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A continuous positive coarse radius inside any open patch, with
uniformly bounded radius, and a fixed translation of bounded planar
patches well inside the upper half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology Bornology
open scoped Classical

namespace IGBlueprint.Lib.N76_1CoarseRadius

/-- The cap radius is positive on the open patch and at most one half.
The whole-space case uses the same constant upper bound. -/
def coarseRadius {E : Type*} [MetricSpace E] (D : Set E) (x : E) : ℝ :=
  if Dᶜ.Nonempty then min 1 (infDist x Dᶜ)/2 else 1/2

theorem continuous_radius {E : Type*} [MetricSpace E] (D : Set E) : Continuous (coarseRadius D) := by
  by_cases h : Dᶜ.Nonempty
  · simpa [coarseRadius,h] using (continuous_const.min (continuous_infDist_pt Dᶜ)).div_const (2:ℝ)
  · simp [coarseRadius,h,continuous_const]

theorem radius_pos {E : Type*} [MetricSpace E] {D : Set E} (hD : IsOpen D) {x : E} (hx : x∈D) :
    0<coarseRadius D x := by
  by_cases h : Dᶜ.Nonempty
  · have hp := (hD.isClosed_compl.notMem_iff_infDist_pos h).1 (show x∉Dᶜ from fun hn=>hn hx)
    simp only [coarseRadius,if_pos h]
    positivity
  · simp [coarseRadius,h]
    norm_num

theorem radius_le_half {E : Type*} [MetricSpace E] (D : Set E) (x : E) : coarseRadius D x≤1/2 := by
  by_cases h : Dᶜ.Nonempty
  · simp only [coarseRadius,if_pos h]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  · simp [coarseRadius,h]

theorem radius_lt_infDist {E : Type*} [MetricSpace E] {D : Set E} (hD : IsOpen D) (hne : Dᶜ.Nonempty)
    {x : E} (hx : x∈D) : coarseRadius D x<infDist x Dᶜ := by
  have hp := (hD.isClosed_compl.notMem_iff_infDist_pos hne).1 (show x∉Dᶜ from fun hn=>hn hx)
  simp only [coarseRadius,if_pos hne]
  linarith [min_le_right (1:ℝ) (infDist x Dᶜ)]

/-- Every smaller closed ball, including the capped radius, stays in
the original open patch. -/
theorem closedBall_subset {E : Type*} [MetricSpace E] {D : Set E} (hD : IsOpen D)
    {x : E} (hx : x∈D) {r : ℝ} (hr : r≤coarseRadius D x) : closedBall x r⊆D := by
  intro y hy
  by_contra hn
  have hne : Dᶜ.Nonempty := ⟨y,hn⟩
  have hd := infDist_le_dist_of_mem (show y∈Dᶜ from hn) (x:=x)
  rw [dist_comm] at hd
  exact (not_lt_of_ge hd) (((mem_closedBall.1 hy).trans hr).trans_lt (radius_lt_infDist hD hne hx))

/-- For a bounded planar domain, one common vertical translation puts
all centers above height two. The coarse disks, with radius at most
one half, therefore stay strictly above the real line. -/
theorem exists_vertical_shift {D : Set ℂ} (hD : IsBounded D) :
    ∃ c : ℝ,∀ x∈D,2≤(x+(c:ℂ)*Complex.I).im := by
  obtain ⟨R,hR⟩ := hD.subset_closedBall (0:ℂ)
  refine ⟨R+2,fun x hx=>?_⟩
  have hb : ‖x‖≤R := by simpa [mem_closedBall,dist_zero_right] using hR hx
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
  linarith [Complex.abs_im_le_norm x,neg_abs_le x.im]

end IGBlueprint.Lib.N76_1CoarseRadius

#print axioms IGBlueprint.Lib.N76_1CoarseRadius.coarseRadius
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.continuous_radius
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.radius_pos
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.radius_le_half
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.radius_lt_infDist
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.closedBall_subset
#print axioms IGBlueprint.Lib.N76_1CoarseRadius.exists_vertical_shift
