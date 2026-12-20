import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.N21_1PairCornerLimit

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N21_1Pair

/-- The width at every positive cut from the corner is bounded below
deterministically by the square root of eight times the original clock.
The distance of two states driven from the same corner is controlled by
the sum of their widths. -/
theorem extended_corner_geometry {q μ l r : ℝ} {R : ℝ → ℝ} (hRc : Continuous R)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+R x)
    {B X₁ X₂ Y₁ Y₂ W₁ W₂ : ℝ≥0 → ℝ} {T : ℝ≥0}
    (h₁ : ExtendedPairPath q μ l r R B X₁ Y₁ W₁ T)
    (h₂ : ExtendedPairPath q μ l r R B X₂ Y₂ W₂ T)
    (hx₁ : Continuous X₁) (hx₂ : Continuous X₂) (hy₁ : Continuous Y₁) (hy₂ : Continuous Y₂)
    (hx₁₀ : X₁ 0 = 0) (hx₂₀ : X₂ 0 = 0) (hy₁₀ : Y₁ 0 = 0) (hy₂₀ : Y₂ 0 = 0)
    (hw₀ : W₁ 0 = W₂ 0) (t : ℝ≥0) (ht : t ≤ T) :
    Real.sqrt (8*(t:ℝ)) ≤ X₁ t+Y₁ t ∧ Real.sqrt (8*(t:ℝ)) ≤ X₂ t+Y₂ t ∧
    |X₁ t-X₂ t|+|Y₁ t-Y₂ t|+|W₁ t-W₂ t| ≤
      (1+|r/2|+|l/2|)*((X₁ t+Y₁ t)+(X₂ t+Y₂ t)) := by
  have hwidth₁ := (h₁.width_growth hx₁ hy₁ hRc hRp t ht).1
  rw [hx₁₀,hy₁₀,add_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add] at hwidth₁
  have hwidth₂ := (h₂.width_growth hx₂ hy₂ hRc hRp t ht).1
  rw [hx₂₀,hy₂₀,add_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add] at hwidth₂
  have hn₁ := h₁.nonneg t ht
  have hn₂ := h₂.nonneg t ht
  refine ⟨(Real.sqrt_le_iff.2 ⟨add_nonneg hn₁.1 hn₁.2,hwidth₁⟩),
    (Real.sqrt_le_iff.2 ⟨add_nonneg hn₂.1 hn₂.2,hwidth₂⟩),?_⟩
  let I₁ := ∫ u in (0:ℝ)..t, 2/X₁ u.toNNReal+R (X₁ u.toNNReal)
  let J₁ := ∫ u in (0:ℝ)..t, 2/Y₁ u.toNNReal+R (Y₁ u.toNNReal)
  let I₂ := ∫ u in (0:ℝ)..t, 2/X₂ u.toNNReal+R (X₂ u.toNNReal)
  let J₂ := ∫ u in (0:ℝ)..t, 2/Y₂ u.toNNReal+R (Y₂ u.toNNReal)
  have hpos₁ := (h₁.restrict ht).pos
  have hpos₂ := (h₂.restrict ht).pos
  have hI₁ : 0 ≤ I₁ := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
    filter_upwards [hpos₁] with u hu
    exact (one_div_nonneg.2 hu.1.le).trans (hRp _ hu.1)
  have hJ₁ : 0 ≤ J₁ := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
    filter_upwards [hpos₁] with u hu
    exact (one_div_nonneg.2 hu.2.le).trans (hRp _ hu.2)
  have hI₂ : 0 ≤ I₂ := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
    filter_upwards [hpos₂] with u hu
    exact (one_div_nonneg.2 hu.1.le).trans (hRp _ hu.1)
  have hJ₂ : 0 ≤ J₂ := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict t.2
    filter_upwards [hpos₂] with u hu
    exact (one_div_nonneg.2 hu.2.le).trans (hRp _ hu.2)
  obtain ⟨hxe₁,hye₁,hwe₁⟩ := h₁.eq t ht
  obtain ⟨hxe₂,hye₂,hwe₂⟩ := h₂.eq t ht
  have he₁ : X₁ t+Y₁ t = I₁+J₁ := by
    change X₁ t = X₁ 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*I₁-l/2*J₁ at hxe₁
    change Y₁ t = Y₁ 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*J₁-r/2*I₁ at hye₁
    rw [hxe₁,hye₁,hx₁₀,hy₁₀]
    ring
  have he₂ : X₂ t+Y₂ t = I₂+J₂ := by
    change X₂ t = X₂ 0+Real.sqrt q*B t+q*μ*t+(1+r/2)*I₂-l/2*J₂ at hxe₂
    change Y₂ t = Y₂ 0-Real.sqrt q*B t-q*μ*t+(1+l/2)*J₂-r/2*I₂ at hye₂
    rw [hxe₂,hye₂,hx₂₀,hy₂₀]
    ring
  exact corner_distance_bound hn₁.1 hn₂.1 hn₁.2 hn₂.2 hI₁ hI₂ hJ₁ hJ₂ he₁ he₂ hwe₁ hwe₂ hw₀

end IGBlueprint.Lib.N21_1Pair
