import IGBlueprint.Lib.PrintedMeanBoundStmt
import IGBlueprint.Lib.PrintedMeanBoundOne

/-!
The bound on the mean near an old arc, for a half disk of any radius.
-/

open Set Filter Topology Metric Complex
open scoped Real NNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N21_2Fin
  N27_5

theorem meanUniformBound_holds : MeanUniformBoundStmt := by
  intro p _ e B he t0 T hT hTB f z0 R hR hfc hfi hfd hext x0 δ hδ hI τ hτ
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  set g : ℂ → ℂ := fun w => f ((R : ℂ) * w) with hg
  have hmap : MapsTo (fun w : ℂ => (R : ℂ) * w) (halfDisk 1) (halfDisk R) := by
    intro w hw
    have h1 : 0 < w.im := hw.1
    refine ⟨show 0 < ((R : ℂ) * w).im by rw [Complex.im_ofReal_mul]; exact mul_pos hR h1, ?_⟩
    have h2 := mem_ball_zero_iff.1 hw.2
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc R * ‖w‖ < R * 1 := mul_lt_mul_of_pos_left h2 hR
      _ = R := mul_one R
  have hcm : Continuous (fun w : ℂ => (R : ℂ) * w) := continuous_const.mul continuous_id
  have hmapc := hmap.closure hcm
  have hinj : Function.Injective (fun w : ℂ => (R : ℂ) * w) := mul_right_injective₀ hR0
  have hx0 : x0 ∈ Ioo (-R) R := hI ⟨by linarith, by linarith⟩
  set x1 := x0 / R with hx1
  have hx1a : |x1| < 1 := by
    rw [hx1, abs_div, abs_of_pos hR, div_lt_one hR, abs_lt]; exact hx0
  set δ1 := min (δ / R) (1 - |x1|) with hδ1
  have hδ10 : 0 < δ1 := lt_min (div_pos hδ hR) (by linarith)
  have hδ1a : δ1 ≤ δ / R := min_le_left _ _
  have hδ1b : δ1 ≤ 1 - |x1| := min_le_right _ _
  have hsub : ball (x1 : ℂ) δ1 ∩ IGBlueprint.H ⊆ halfDisk 1 := by
    intro w hw
    refine ⟨hw.2, mem_ball_zero_iff.2 ?_⟩
    have h1 : ‖w - x1‖ < δ1 := by rw [← dist_eq_norm]; exact hw.1
    have h2 := norm_le_norm_sub_add w (x1 : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith
  have hI1 : Ioo (x1 - δ1) (x1 + δ1) ⊆ Ioo (-1 : ℝ) 1 := by
    intro y hy
    have h1 := le_abs_self x1
    have h2 := neg_abs_le x1
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hτ1 : ∀ y ∈ Ioo (x1 - δ1) (x1 + δ1),
      τ (R * y) ≤ t0 ∧ g y - z0 = e.η (τ (R * y)) := by
    intro y hy
    have hxR : R * x1 = x0 := by rw [hx1]; field_simp
    have hδR : R * (δ / R) = δ := by field_simp
    have h1 : R * y ∈ Ioo (x0 - δ) (x0 + δ) := by
      have a := mul_lt_mul_of_pos_left (show x1 - δ / R < y by linarith [hy.1]) hR
      have b := mul_lt_mul_of_pos_left (show y < x1 + δ / R by linarith [hy.2]) hR
      rw [mul_sub, hxR, hδR] at a
      rw [mul_add, hxR, hδR] at b
      exact ⟨a, b⟩
    have h2 := hτ _ h1
    refine ⟨h2.1, ?_⟩
    have h3 : g y = f ((R * y : ℝ) : ℂ) := by rw [ofReal_mul]
    rw [h3]; exact h2.2
  obtain ⟨r, hr, M, h⟩ := mean_uniform_one p he hT hTB (f := g) (z0 := z0)
    (hfc.comp hcm.continuousOn hmapc)
    (fun a ha b hb hab => hinj (hfi (hmapc ha) (hmapc hb) hab))
    (hfd.comp (differentiableOn_id.const_mul _) hmap)
    (fun t ht w hw => hext t ht _ (hmap hw)) hδ10 hsub hI1 hτ1
  refine ⟨R * r, mul_pos hR hr, M, fun t ht w hw => ?_⟩
  have hgw : g (w / R) = f w := by simp only [hg]; rw [mul_div_cancel₀ w hR0]
  have h1 : w / (R : ℂ) ∈ halfDisk 1 := by
    have h2 : 0 < w.im := hw.1.1
    refine ⟨show 0 < (w / (R : ℂ)).im by rw [Complex.div_ofReal_im]; exact div_pos h2 hR, ?_⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_lt_one hR]
    exact mem_ball_zero_iff.1 hw.1.2
  have h3 : w / (R : ℂ) ∈ ball (x1 : ℂ) r := by
    have h4 : w / (R : ℂ) - x1 = (w - x0) / R := by rw [hx1]; push_cast; ring
    rw [mem_ball, dist_eq_norm, h4, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, div_lt_iff₀ hR, ← dist_eq_norm, mul_comm r]
    exact hw.2
  have := h t ht _ ⟨h1, h3⟩
  rwa [hgw] at this

end IGBlueprint.PrintedP5
