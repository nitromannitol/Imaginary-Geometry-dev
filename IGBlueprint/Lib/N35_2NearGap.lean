import IGBlueprint.Lib.N35_2ReferenceCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N20_2 IGBlueprint.Lib.GapContraction

/-- The cotangent difference of two nearby ordered gaps is comparable
to their separation divided by the square of the terminal sine. -/
theorem near_gap_cot_bounds {x y : ℝ} (hy : y ∈ Ioo 0 (2*π))
    (hxy : x ≤ y) (hd : y-x ≤ Real.sin (y/2)) :
    x ∈ Ioo 0 (2*π) ∧
      (y-x)/(8*Real.sin (y/2)^2) ≤ Real.cot (x/2)-Real.cot (y/2) ∧
      Real.cot (x/2)-Real.cot (y/2) ≤ (y-x)/Real.sin (y/2)^2 := by
  have hD : 0 ≤ y-x := sub_nonneg.2 hxy
  have hs : 0 < Real.sin (y/2) := sin_half_pos hy
  have hxs : x ∈ Ioo 0 (2*π) := by
    have h := Real.sin_le (by linarith [hy.1] : 0 ≤ y/2)
    exact ⟨by linarith [hy.1],hxy.trans_lt hy.2⟩
  have hsinx : 0 < Real.sin (x/2) := sin_half_pos hxs
  have hsine := Real.abs_sin_sub_sin_le (x/2) (y/2)
  rw [show x/2-y/2 = -(y-x)/2 by ring,abs_div,abs_neg,abs_of_nonneg hD,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hsine
  have hbounds : Real.sin (y/2)/2 ≤ Real.sin (x/2) ∧ Real.sin (x/2) ≤ 2*Real.sin (y/2) := by
    have h := abs_le.1 hsine
    constructor <;> linarith
  have htrig : Real.cot (x/2)-Real.cot (y/2) =
      Real.sin ((y-x)/2)/(Real.sin (x/2)*Real.sin (y/2)) := by
    rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,show (y-x)/2=y/2-x/2 by ring,Real.sin_sub]
    field_simp [hs.ne',hsinx.ne']
  have hnum₀ : 0 ≤ Real.sin ((y-x)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hxs.1,hy.2])
  have hnum₁ : (y-x)/4 ≤ Real.sin ((y-x)/2) := by
    have h := Real.mul_le_sin (x := (y-x)/2) (by positivity) (by linarith [Real.sin_le_one (y/2),Real.pi_gt_three])
    have hD' : 0 ≤ y-x := hD
    have hp : π ≤ 4 := Real.pi_lt_four.le
    calc (y-x)/4 ≤ (y-x)/π := div_le_div_of_nonneg_left hD Real.pi_pos hp
      _ ≤ _ := by convert h using 1 <;> ring
  have hnum₂ := Real.sin_le (by positivity : 0 ≤ (y-x)/2)
  have hden₀ := mul_pos hsinx hs
  refine ⟨hxs,?_,?_⟩
  · rw [htrig,div_le_div_iff₀ (by positivity) hden₀]
    have hh := mul_le_mul_of_nonneg_right hbounds.2 hs.le
    have hh' := mul_le_mul_of_nonneg_left hh hD
    have hm := mul_le_mul_of_nonneg_right hnum₁ (by positivity : 0 ≤ 8*Real.sin (y/2)^2)
    nlinarith
  · rw [htrig,div_le_div_iff₀ hden₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hbounds.1 hs.le
    have hh' := mul_le_mul_of_nonneg_left hh hD
    have hm := mul_le_mul_of_nonneg_right hnum₂ (by positivity : 0 ≤ Real.sin (y/2)^2)
    nlinarith

end IGBlueprint.Lib.N35_2
