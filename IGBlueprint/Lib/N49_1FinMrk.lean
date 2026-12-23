import IGBlueprint.Lib.N49_1FinMob
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Node 49.1, change of the target: the marks

`mm_strict`: the lift is increasing. `mark_deriv`: a mark which solves the angle equation solves the new one. `zero_of_sign`: a primitive whose
density has the opposite sign vanishes. `ac_comp`: absolute continuity of the lift of a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

theorem cis_two_pi : cis (2 * π) = 1 := by
  unfold cis; push_cast; exact Complex.exp_two_pi_mul_I

theorem mm_add (b : ℝ) (a : ℂ) (x : ℝ) : mm b a (x + 2 * π) = mm b a x + 2 * π := by
  unfold mm
  have : cis (-(x + 2 * π)) = cis (-x) := by rw [cis_neg, cis_add, cis_two_pi, mul_one, cis_neg]
  rw [this]; ring

theorem slit {p : ℂ} (h : ‖p‖ < 1) : 1 - p ∈ Complex.slitPlane := by
  left
  have := Complex.re_le_norm p
  rw [Complex.sub_re, Complex.one_re]; linarith

theorem hasDerivAt_cis (x : ℝ) : HasDerivAt (fun x : ℝ => cis (-x)) (-Complex.I * cis (-x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((-x : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) x := (hasDerivAt_neg x).ofReal_comp
  refine ((h1.mul_const Complex.I).cexp).congr_deriv ?_
  show cis (-x) * _ = _
  push_cast; ring

/-- The argument has a derivative in each differentiable function. -/
theorem deriv_arg {S : Set ℝ} {s : ℝ} {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivWithinAt f f' S s) (h : f s ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun r => (f r).arg) (f' / f s).im S s := by
  have h1 := hf.clog_real h
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s h1
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using h2

theorem mm_deriv {a : ℂ} (ha : ‖a‖ < 1) (b x : ℝ) :
    HasDerivAt (mm b a) ((1 - Complex.normSq (a * cis (-x))) / Complex.normSq (1 - a * cis (-x))) x := by
  have hp := norm_mul_cis ha (-x)
  have h1 : HasDerivAt (fun x : ℝ => 1 - a * cis (-x)) (-(a * (-Complex.I * cis (-x)))) x := ((hasDerivAt_cis x).const_mul a).const_sub 1
  have h2 := (deriv_arg h1.hasDerivWithinAt (S := univ) (slit hp)).hasDerivAt univ_mem
  have h3 := ((hasDerivAt_id x).const_add b).add (h2.const_mul 2)
  refine h3.congr_deriv ?_
  set p := a * cis (-x)
  have h4 : (1 - p) ≠ 0 := ne_one hp
  have h5 : Complex.normSq (1 - p) ≠ 0 := fun e => h4 (Complex.normSq_eq_zero.1 e)
  rw [show -(a * (-Complex.I * cis (-x))) = Complex.I * p by ring, Complex.div_im]
  rw [eq_div_iff h5]
  field_simp
  simp only [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

theorem mm_strict {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) : StrictMono (mm b a) := by
  refine strictMono_of_hasDerivAt_pos (fun x => mm_deriv ha b x) fun x => div_pos ?_ ?_
  · rw [Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]; exact norm_mul_cis ha _
  · exact Complex.normSq_pos.2 (ne_one (norm_mul_cis ha _))

theorem mm_gap {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) {v w : ℝ} : mm b a v - mm b a w ∈ Icc 0 (2 * π) ↔ v - w ∈ Icc 0 (2 * π) := by
  have h1 := (mm_strict ha b).le_iff_le (a := w) (b := v)
  have h2 := (mm_strict ha b).le_iff_le (a := v) (b := w + 2 * π)
  rw [mm_add] at h2
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨sub_nonneg.2 (h1.1 (sub_nonneg.1 h3)), by linarith [h2.1 (by linarith)]⟩
  · rintro ⟨h3, h4⟩; exact ⟨sub_nonneg.2 (h1.2 (sub_nonneg.1 h3)), by linarith [h2.2 (by linarith)]⟩

theorem mm_gap' {a : ℂ} (ha : ‖a‖ < 1) (b : ℝ) {v w : ℝ} : mm b a v - mm b a w ∈ Ioo 0 (2 * π) ↔ v - w ∈ Ioo 0 (2 * π) := by
  have h1 := (mm_strict ha b).lt_iff_lt (a := w) (b := v)
  have h2 := (mm_strict ha b).lt_iff_lt (a := v) (b := w + 2 * π)
  rw [mm_add] at h2
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨sub_pos.2 (h1.1 (sub_pos.1 h3)), by linarith [h2.1 (by linarith)]⟩
  · rintro ⟨h3, h4⟩; exact ⟨sub_pos.2 (h1.2 (sub_pos.1 h3)), by linarith [h2.2 (by linarith)]⟩

theorem radQ_circle {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) : cis x ≠ 1 ∧ radQ (cis x) = Complex.I * (Real.cot (x / 2) : ℝ) := by
  have hs : Real.sin (x / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
  have hs' : (Real.sin (x / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  set c := cis (x / 2)
  have h1 : cis x = c * c := by rw [← cis_add]; congr 1; ring
  have hc : c ≠ 0 := cis_ne _
  have h2 : c = Real.cos (x / 2) + Real.sin (x / 2) * Complex.I := by
    show Complex.exp _ = _; rw [Complex.exp_mul_I]; push_cast; rfl
  have h3 : c⁻¹ = Real.cos (x / 2) - Real.sin (x / 2) * Complex.I := by
    rw [← cis_neg]; show Complex.exp _ = _; rw [Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have h4 : 1 - c * c = c * (-(2 * Real.sin (x / 2) * Complex.I)) := by
    have : 1 - c * c = c * (c⁻¹ - c) := by field_simp
    rw [this, h3]; nth_rw 2 [h2]; ring
  have h5 : 1 + c * c = c * (2 * Real.cos (x / 2)) := by
    have : 1 + c * c = c * (c⁻¹ + c) := by field_simp
    rw [this, h3]; nth_rw 2 [h2]; ring
  have h6 : 1 - c * c ≠ 0 := by
    rw [h4]; exact mul_ne_zero hc (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hs') Complex.I_ne_zero))
  refine ⟨fun e => h6 (by rw [← h1, e, sub_self]), ?_⟩
  unfold radQ
  rw [h1, h4, h5, Real.cot_eq_cos_div_sin]
  push_cast
  have hI := Complex.I_ne_zero
  have hs2 : Complex.sin ((x : ℂ) / 2) ≠ 0 := by have := hs'; push_cast at this; exact this
  field_simp
  rw [Complex.I_sq]; ring

/-- **A mark in the new coordinates.** -/
theorem mark_deriv {S : Set ℝ} {s w : ℝ} {y : ℝ → ℂ} {b V : ℝ → ℝ} (hu : UniqueDiffWithinAt ℝ S s)
    (hV : HasDerivWithinAt V (Real.cot ((V s - w) / 2)) S s) (hy : HasDerivWithinAt y (y s * radQ (y s * cis (-w))) S s)
    (hb : HasDerivWithinAt b (bb (y s * cis (-w))) S s) (hy1 : ‖y s‖ < 1) (hg : V s - w ∈ Ioo 0 (2 * π)) :
    HasDerivWithinAt (fun r => mm (b r) (y r) (V r))
      (rr (y s * cis (-w)) * Real.cot ((mm (b s) (y s) (V s) - mm (b s) (y s) w) / 2)) S s := by
  obtain ⟨n1, q1⟩ := radQ_circle hg
  have hc : ∀ r : ℝ, cis (V r) = Complex.exp ((V r : ℂ) * Complex.I) := fun _ => rfl
  have hx : HasDerivWithinAt (fun r => cis (V r)) (cis (V s) * radQ (cis (V s) * cis (-w))) S s := by
    refine ((hV.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    rw [← cis_add, ← sub_eq_add_neg, q1]
    show cis (V s) * _ = _
    ring
  -- some derivative
  obtain ⟨d, hd⟩ : ∃ d, HasDerivWithinAt (fun r => mm (b r) (y r) (V r)) d S s := by
    have h1 : HasDerivWithinAt (fun r => cis (-(V r))) (cis (-(V s)) * (((-Real.cot ((V s - w) / 2) : ℝ) : ℂ) * Complex.I)) S s :=
      (hV.neg.ofReal_comp.mul_const Complex.I).cexp
    have h2 := deriv_arg ((hy.mul h1).const_sub 1) (slit (norm_mul_cis hy1 _))
    exact ⟨_, (hb.add hV).add (h2.const_mul 2)⟩
  refine hd.congr_deriv ?_
  -- compare on the circle
  have h3 : HasDerivWithinAt (fun r => cis (mm (b r) (y r) (V r))) (cis (mm (b s) (y s) (V s)) * ((d : ℂ) * Complex.I)) S s :=
    (hd.ofReal_comp.mul_const Complex.I).cexp
  have h4 := mob_deriv hx hy hb hy1 (norm_cis _).le (by rw [← cis_add, ← sub_eq_add_neg]; exact n1)
  have h5 : HasDerivWithinAt (fun r => cis (mm (b r) (y r) (V r)))
      (rr (y s * cis (-w)) * Mb (b s) (y s) (cis (V s)) * radQ (Mb (b s) (y s) (cis (V s)) * cis (-(mm (b s) (y s) w)))) S s := by
    -- the two functions agree near `s`
    have hn : ∀ᶠ r in 𝓝[S] s, ‖y r‖ < 1 := hy.continuousWithinAt.norm.eventually_lt continuousWithinAt_const hy1
    exact h4.congr_of_eventuallyEq (hn.mono fun r hr => cis_mm hr _ _) (cis_mm hy1 _ _)
  have h6 := hu.eq_deriv _ h3 h5
  obtain ⟨-, q2⟩ := radQ_circle ((mm_gap' hy1 (b s)).2 hg)
  rw [← cis_mm hy1, ← cis_add, ← sub_eq_add_neg, q2] at h6
  have h7 : ((d : ℂ)) = ((rr (y s * cis (-w)) * Real.cot ((mm (b s) (y s) (V s) - mm (b s) (y s) w) / 2) : ℝ) : ℂ) := by
    have := cis_ne (mm (b s) (y s) (V s))
    have hI := Complex.I_ne_zero
    apply mul_left_cancel₀ (mul_ne_zero this hI)
    rw [Complex.ofReal_mul]
    linear_combination h6
  exact Complex.ofReal_injective h7

/-- **A primitive whose density has the opposite sign vanishes.** -/
theorem zero_of_sign {D k : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hk : IntervalIntegrable k volume 0 t)
    (hD : ∀ s ∈ Icc 0 t, D s = ∫ r in (0:ℝ)..s, k r) (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), k s * D s ≤ 0) :
    D t = 0 := by
  set F : ℝ → ℝ := fun s => ∫ r in (0:ℝ)..s, k r
  have hF : AbsolutelyContinuousOnInterval F 0 t := hk.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h1 := hF.integral_deriv_mul_eq_sub hF
  have h0 : F 0 = 0 := intervalIntegral.integral_same
  have h2 : ∀ᵐ s ∂volume.restrict (Icc 0 t), deriv F s * F s + F s * deriv F s ≤ 0 := by
    have h3 : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt F (k s) s := by
      have h4 := hk.ae_hasDerivAt_integral
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h4] with s h5 hs
      exact h5 (by rwa [uIcc_of_le ht]) 0 (by simp)
    filter_upwards [h3, hs, ae_restrict_mem measurableSet_Icc] with s h4 h5 h6
    rw [h4.deriv]
    rw [hD s h6] at h5
    show k s * F s + F s * k s ≤ 0
    have : k s * F s ≤ 0 := h5
    linarith [mul_comm (F s) (k s)]
  have h3 : ∫ s in (0:ℝ)..t, deriv F s * F s + F s * deriv F s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    exact integral_nonpos_of_ae h2
  rw [h1, h0] at h3
  have h4 : F t * F t = 0 := le_antisymm (by linarith) (mul_self_nonneg _)
  rw [hD t ⟨ht, le_rfl⟩]
  exact mul_self_eq_zero.1 h4

end IGBlueprint.Lib.N49_1Fin
