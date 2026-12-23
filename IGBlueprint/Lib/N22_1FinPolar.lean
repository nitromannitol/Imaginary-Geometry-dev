import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space
import QuantumZipper.GFF.Defs

/-!
# Node 22.1: radial tests near a connected set through the origin

If `K` is connected, contains the origin and a point at distance `R`, a smooth function vanishing
on `K` has a zero on every circle of radius less than `R`; hence its circle averages are bounded
by the integral of its gradient over the circle, and radial tests supported in the disc of radius
`R` pair with it at the cost `∫ (2π|z| ζ(z))² dz` (`radial_bound`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N22_1Fin

/-- A connected set through the origin meets the circles inside. -/
theorem exists_mem_circle {K : Set ℂ} (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K) {R s : ℝ}
    (hR : ∃ z ∈ K, R ≤ ‖z‖) (hs : 0 < s) (hsR : s < R) :
    ∃ t ∈ Icc (-π) π, (s : ℂ) * Complex.exp (t * Complex.I) ∈ K := by
  obtain ⟨z, hz, hzR⟩ := hR
  have h1 : s ∈ (fun z : ℂ => ‖z‖) '' K := by
    have h2 := (hK.isPreconnected.image _ continuous_norm.continuousOn).ordConnected
    exact h2.out ⟨0, h0, rfl⟩ ⟨z, hz, rfl⟩ ⟨by simpa using hs.le, by show s ≤ ‖z‖; linarith⟩
  obtain ⟨w, hw, hws⟩ := h1
  refine ⟨w.arg, ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩, ?_⟩
  have hws' : ‖w‖ = s := hws
  rw [← hws', Complex.norm_mul_exp_arg_mul_I]
  exact hw

theorem hasDerivAt_circle {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => f ((s : ℂ) * Complex.exp (t * Complex.I)))
      (fderiv ℝ f ((s : ℂ) * Complex.exp (t * Complex.I))
        ((s : ℂ) * (Complex.exp (t * Complex.I) * Complex.I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (s : ℂ) * Complex.exp (t * Complex.I))
      ((s : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) t := by
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact h2.cexp.const_mul _
  exact ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h1

/-- On a circle where `f` vanishes somewhere. -/
theorem abs_le_circle {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {s : ℝ} (hs : 0 < s)
    (h0 : ∃ t ∈ Icc (-π) π, f ((s : ℂ) * Complex.exp (t * Complex.I)) = 0) {t : ℝ}
    (ht : t ∈ Icc (-π) π) : |f ((s : ℂ) * Complex.exp (t * Complex.I))| ≤
      ∫ u in (-π)..π, s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ := by
  obtain ⟨t₀, ht₀, h0⟩ := h0
  have hc : Continuous fun u : ℝ => (s : ℂ) * Complex.exp (u * Complex.I) := by fun_prop
  have hd : Continuous fun u : ℝ => fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I)) :=
    (hf.continuous_fderiv one_ne_zero).comp hc
  have hg : Continuous fun u : ℝ => fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))
      ((s : ℂ) * (Complex.exp (u * Complex.I) * Complex.I)) := hd.clm_apply (by fun_prop)
  have hn : Continuous fun u : ℝ => s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ :=
    continuous_const.mul hd.norm
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t₀) (b := t)
    (fun u _ => hasDerivAt_circle hf s u) (hg.intervalIntegrable _ _)
  rw [h0, sub_zero] at h1
  rw [← h1, ← Real.norm_eq_abs]
  have hpi := Real.pi_pos
  calc ‖∫ u in t₀..t, _‖ ≤ ∫ u in uIoc t₀ t, ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))
          ((s : ℂ) * (Complex.exp (u * Complex.I) * Complex.I))‖ :=
        intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ u in uIoc t₀ t, s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ := by
        refine integral_mono (hg.norm.integrableOn_uIoc) (hn.integrableOn_uIoc) fun u => ?_
        refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        ring
    _ ≤ ∫ u in Ioc (-π) π, s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ := by
        refine setIntegral_mono_set (hn.integrableOn_Ioc) (Eventually.of_forall fun u => ?_)
          (Eventually.of_forall ?_)
        · exact mul_nonneg hs.le (norm_nonneg _)
        · exact Ioc_subset_Ioc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2)
    _ = _ := (intervalIntegral.integral_of_le (by linarith)).symm

theorem polar_symm (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- **The bound for radial tests.** -/
theorem radial_bound {K : Set ℂ} (hK : IsConnected K) (h0 : (0 : ℂ) ∈ K) {R : ℝ}
    (hR : ∃ z ∈ K, R ≤ ‖z‖) {w : ℝ → ℝ} (hw : Continuous fun z : ℂ => w ‖z‖)
    (hwR : ∀ z : ℂ, w ‖z‖ ≠ 0 → ‖z‖ < R) {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfK : ∀ z ∈ K, f z = 0) :
    |∫ z, w ‖z‖ * f z| ≤ ∫ z, 2 * π * |‖z‖ * w ‖z‖| * ‖fderiv ℝ f z‖ := by
  have hpi := Real.pi_pos
  have hd := hf.continuous_fderiv one_ne_zero
  set F : ℂ → ℝ := fun z => w ‖z‖ * f z with hF
  set G : ℂ → ℝ := fun z => 2 * π * |‖z‖ * w ‖z‖| * ‖fderiv ℝ f z‖ with hG
  have hFi : Integrable F := (hw.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
  have hGi : Integrable G := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ((hfc.fderiv (𝕜 := ℝ)).norm.mul_left)
    exact (continuous_const.mul (continuous_norm.mul hw).abs).mul hd.norm
  have hc : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by fun_prop
  have pint : ∀ H : ℂ → ℝ, Continuous H → HasCompactSupport H →
      IntegrableOn (fun p : ℝ × ℝ => p.1 * H ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)))
        (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) (volume.prod volume) := by
    intro H hHc hHs
    -- integrability on the target
    obtain ⟨B, hB⟩ := hHs.isCompact.isBounded.subset_closedBall (0 : ℂ)
    have hcont : Continuous fun p : ℝ × ℝ => p.1 * H ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) :=
      continuous_fst.mul (hHc.comp hc)
    have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1 * H ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)))
        (Icc 0 (max B 0) ×ˢ Icc (-π) π) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_diff_eq_zero (h1.mono_set (inter_subset_left
      (t := Ioi (0 : ℝ) ×ˢ Ioo (-π) π))) (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
    have hsB : max B 0 < s := by
      by_contra hle
      exact hn ⟨⟨⟨(le_of_lt hs), not_lt.1 hle⟩, Ioo_subset_Icc_self ht⟩, hs, ht⟩
    have : (s : ℂ) * Complex.exp (t * Complex.I) ∉ tsupport H := fun hh => by
      have := hB hh
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this
      linarith [le_max_left B 0]
    show s * H _ = 0
    rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
  have pol : ∀ H : ℂ → ℝ, Continuous H → HasCompactSupport H →
      ∫ z, H z = ∫ s in Ioi (0 : ℝ), ∫ t in Ioo (-π) π,
        s * H ((s : ℂ) * Complex.exp (t * Complex.I)) := by
    intro H hHc hHs
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    simp only [polar_symm, smul_eq_mul]
    rw [Measure.volume_eq_prod, setIntegral_prod _ (pint H hHc hHs)]
  have hFc : Continuous F := hw.mul hf.continuous
  have hGc : Continuous G := (continuous_const.mul (continuous_norm.mul hw).abs).mul hd.norm
  have hFs : HasCompactSupport F := hfc.mul_left
  have hGs : HasCompactSupport G := (hfc.fderiv (𝕜 := ℝ)).norm.mul_left
  have hGp : Integrable (fun s : ℝ => ∫ t in Ioo (-π) π,
      s * G ((s : ℂ) * Complex.exp (t * Complex.I))) (volume.restrict (Ioi 0)) := by
    have h := pint G hGc hGs
    rw [IntegrableOn, ← Measure.prod_restrict] at h
    exact h.integral_prod_left
  rw [← Real.norm_eq_abs, pol F hFc hFs, pol G hGc hGs]
  refine norm_integral_le_of_norm_le hGp ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs : 0 < s := hs
  have hnorm : ∀ t : ℝ, ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
  have hGs' : ∫ t in Ioo (-π) π, s * G ((s : ℂ) * Complex.exp (t * Complex.I)) =
      2 * π * |s * w s| * ∫ u in (-π)..π,
        s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hG, hnorm]
    ring
  rw [hGs']
  by_cases hw0 : w s = 0
  · simp only [hF, hnorm, hw0, zero_mul, mul_zero, integral_zero, norm_zero, abs_zero, le_refl]
  have hsR : s < R := by
    have := hwR ((s : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) (by rw [hnorm]; exact hw0)
    rwa [hnorm] at this
  obtain ⟨t₀, ht₀, htK⟩ := exists_mem_circle hK h0 hR hs hsR
  set I := ∫ u in (-π)..π, s * ‖fderiv ℝ f ((s : ℂ) * Complex.exp (u * Complex.I))‖ with hI
  have hb : ∀ t ∈ Ioo (-π) π, ‖s * F ((s : ℂ) * Complex.exp (t * Complex.I))‖ ≤ |s * w s| * I :=
    fun t ht => by
      simp only [hF, hnorm]
      rw [← mul_assoc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_le_circle hf hs ⟨t₀, ht₀, hfK _ htK⟩
        (Ioo_subset_Icc_self ht)) (abs_nonneg _)
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top hb).trans (le_of_eq ?_)
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

end IGBlueprint.Lib.N22_1Fin
