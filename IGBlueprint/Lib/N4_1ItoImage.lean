import IGBlueprint.Lib.N4_1ItoCancel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Match the finite variation part of the mapped driver on every
prefix. Force collisions need only form a Lebesgue null set. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
namespace IGBlueprint.Lib.N4_1

theorem integral_on_image {s a : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn s (Icc 0 T))
    (h0 : s 0 = 0) (hs : ∀ t ∈ Ioo 0 T, HasDerivAt s (a t ^ 2) t)
    {g b : ℝ → ℝ} (he : ∀ᵐ u : ℝ, u ∈ Ioo 0 T → b u = a u ^ 2 * g (s u))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in (0 : ℝ)..t, b u) = ∫ u in (0 : ℝ)..s t, g u := by
  have hc' : ContinuousOn s (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact hc.mono (Icc_subset_Icc_right ht.2)
  have hs' : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt s (a u ^ 2) u := by
    rw [min_eq_left ht.1,max_eq_right ht.1]
    exact fun u hu => hs u ⟨hu.1,hu.2.trans_le ht.2⟩
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := g) hc' hs' (fun u _ => sq_nonneg (a u))
  simp only [smul_eq_mul,Function.comp_apply,h0] at h
  refine Eq.trans ?_ h
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he,Measure.ae_ne volume T] with u hu hn hut
  rw [uIoc_of_le ht.1] at hut
  exact hu ⟨hut.1,lt_of_le_of_ne (hut.2.trans ht.2) hn⟩

variable {ι : Type} [Fintype ι]

theorem integral_comp_image {q : ℝ} (hq : 0 < q) (b : ι → ℝ) (f : ℝ → ℂ → ℂ)
    (w W : ℝ → ℝ) (v V : ℝ → ι → ℝ) (R a s : ℝ → ℝ)
    {T : ℝ} (hc : ContinuousOn s (Icc 0 T)) (h0 : s 0 = 0)
    (hs : ∀ t ∈ Ioo 0 T, HasDerivAt s (a t ^ 2) t)
    (ha : ∀ t ∈ Ioo 0 T, deriv (f t) (w t) = a t)
    (hap : ∀ t ∈ Ioo 0 T, 0 < a t)
    (hw : ∀ t ∈ Ioo 0 T, f t (w t) = W (s t))
    (hv : ∀ t ∈ Ioo 0 T, ∀ i, f t (v t i) = V (s t) i)
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → ∀ i, w t ≠ v t i)
    (hi : ∀ t ∈ Ioo 0 T, ∀ i, w t ≠ v t i → f t (w t) ≠ f t (v t i))
    (hf : ∀ t ∈ Ioo 0 T, ∃ r > 0, DifferentiableOn ℂ (f t) (ball (w t : ℂ) r))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ u in (0 : ℝ)..t, (chartVelocity (f u) (w u) (w u)).re / Real.sqrt q +
      a u * (((∑ i, b i / (w u - v u i)) + R u) / Real.sqrt q -
        chartDrift q b (f u) (w u) (fun i => v u i) (R u)) +
      Real.sqrt q * (deriv (deriv (f u)) (w u)).re / 2) =
      ∫ u in (0 : ℝ)..s t, (∑ i, b i / (W u - V u i)) / Real.sqrt q := by
  refine integral_on_image hc h0 hs ?_ ht
  filter_upwards [hn] with u hu h
  obtain ⟨r,hr,hd⟩ := hf u h
  have hi' (i) : W (s u) ≠ V (s u) i := by
    intro he
    apply hi u h i (hu h i)
    rw [hw u h, hv u h, he]
  rw [chart_comp_cancel hq b (f u) (w u) (W (s u)) (v u) (V (s u)) (R u) (a u)
    (ha u h) (hap u h) (hw u h) (hv u h) (hu h) hi' hd hr]
  ring

end IGBlueprint.Lib.N4_1
