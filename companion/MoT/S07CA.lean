import InteractingSLE.Foundations.Loewner.Capacity

/-!
# 7.3, part A: one time step of the centered reverse flow (deterministic)

`fl W δ s z` is the centered reverse flow at the time `max s 0` from the point `z`, lifted to height `δ`:
a function which is continuous on all of `ℝ × ℂ` and has imaginary part at least `δ`. For the points `z` of
height at least `δ` it is `revMap W s z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper QuantumZipper.TwoPoint

namespace MoT.S07C

/-- The centered reverse flow, extended to a continuous function on `ℝ × ℂ`. -/
def fl (W : ℝ → ℝ) (δ : ℝ) (s : ℝ) (z : ℂ) : ℂ := revMap W (max s 0) (clampIm δ z)

variable {W : ℝ → ℝ} {δ : ℝ}

theorem fl_eq {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : δ ≤ z.im) : fl W δ s z = revMap W s z := by
  rw [fl, max_eq_left hs, clampIm_of_le hz]

theorem clamp_im (z : ℂ) : δ ≤ (clampIm δ z).im := by rw [clampIm_im]; exact le_max_right _ _

theorem fl_im (hW : Continuous W) (hδ : 0 < δ) (s : ℝ) (z : ℂ) : δ ≤ (fl W δ s z).im :=
  (clamp_im z).trans (im_le_im_revMap W hW _ (hδ.trans_le (clamp_im z)) (le_max_right _ _))

theorem fl_norm (hW : Continuous W) (hδ : 0 < δ) (s : ℝ) (z : ℂ) : δ ≤ ‖fl W δ s z‖ :=
  (fl_im hW hδ s z).trans (Complex.im_le_norm _)

theorem fl_ne (hW : Continuous W) (hδ : 0 < δ) (s : ℝ) (z : ℂ) : fl W δ s z ≠ 0 :=
  norm_pos_iff.1 (hδ.trans_le (fl_norm hW hδ s z))

theorem fl_inv (hW : Continuous W) (hδ : 0 < δ) (s : ℝ) (z : ℂ) : ‖(fl W δ s z)⁻¹‖ ≤ δ⁻¹ := by
  rw [norm_inv]; exact inv_anti₀ hδ (fl_norm hW hδ s z)

theorem fl_cont (hW : Continuous W) (hδ : 0 < δ) : Continuous fun p : ℝ × ℂ => fl W δ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have h1 : Tendsto (fun p : ℝ × ℂ => fl W δ p.1 p₀.2) (𝓝 p₀) (𝓝 (fl W δ p₀.1 p₀.2)) := by
    have : Continuous fun s : ℝ => fl W δ s p₀.2 :=
      (ReverseFlow.continuousOn_revMap_time W hW _ (hδ.trans_le (clamp_im p₀.2))).comp_continuous
        (continuous_id.max continuous_const) fun s => mem_Ici.2 (le_max_right _ _)
    exact (this.tendsto _).comp continuous_fst.continuousAt
  have h2 : Tendsto (fun p : ℝ × ℂ => ‖clampIm δ p.2 - clampIm δ p₀.2‖ *
      Real.exp (2 * max p.1 0 / δ ^ 2)) (𝓝 p₀) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × ℂ => ‖clampIm δ p.2 - clampIm δ p₀.2‖ *
        Real.exp (2 * max p.1 0 / δ ^ 2) := by
      have := continuous_clampIm δ
      fun_prop
    simpa using hc.tendsto p₀
  have h3 : Tendsto (fun p : ℝ × ℂ => fl W δ p.1 p.2 - fl W δ p.1 p₀.2) (𝓝 p₀) (𝓝 0) :=
    squeeze_zero_norm (fun p => ReverseFlow.norm_revMap_sub_revMap_point W hW hδ (clamp_im _)
      (clamp_im _) (le_max_right _ _)) h2
  simpa [ContinuousAt] using h3.add h1

theorem fl_cont_time (hW : Continuous W) (hδ : 0 < δ) (z : ℂ) : Continuous fun s => fl W δ s z :=
  (fl_cont hW hδ).comp (continuous_id.prodMk continuous_const)

/-- The equation, between two times. -/
theorem fl_sub (hW : Continuous W) (hδ : 0 < δ) (z : ℂ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    fl W δ s z - fl W δ a z = -((W s - W a : ℝ) : ℂ) - ∫ x in a..s, 2 * (fl W δ x z)⁻¹ := by
  have hz := hδ.trans_le (clamp_im (δ := δ) z)
  have h : ∀ t, 0 ≤ t → fl W δ t z = clampIm δ z - W t - ∫ x in (0 : ℝ)..t, 2 * (fl W δ x z)⁻¹ := by
    intro t ht
    rw [fl, max_eq_left ht, OnePointExpansion.revMap_eq_sub_drift W hW hz ht]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht] at hx
    simp only [fl, max_eq_left hx.1, div_eq_mul_inv]
  have hc : Continuous fun x => 2 * (fl W δ x z)⁻¹ :=
    continuous_const.mul ((fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z)
  rw [h s hs, h a ha, ← intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable 0 a)]
  push_cast; ring

/-! ### Taylor expansion of `log ‖·‖` on the half-plane `Im ≥ δ` -/

theorem seg_im {x d : ℂ} (hx : δ ≤ x.im) (hy : δ ≤ (x + d).im) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    δ ≤ (x + θ * d).im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero] at hy ⊢
  nlinarith [hθ.1, hθ.2, mul_nonneg hθ.1 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hx)]

theorem log_taylor (hδ : 0 < δ) {x d : ℂ} (hx : δ ≤ x.im) (hy : δ ≤ (x + d).im) :
    |Real.log ‖x + d‖ - Real.log ‖x‖ - (d * x⁻¹).re + (d ^ 2 * (x⁻¹) ^ 2).re / 2| ≤ ‖d‖ ^ 3 / δ ^ 3 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, δ ≤ ‖x + θ * d‖ := fun θ hθ =>
    (seg_im hx hy hθ).trans (Complex.im_le_norm _)
  have hne : ∀ θ ∈ Icc (0 : ℝ) 1, x + θ * d ≠ 0 := fun θ hθ =>
    norm_pos_iff.1 (hδ.trans_le (hseg θ hθ))
  let g : ℝ → ℂ := fun θ => Complex.log (x + θ * d) - θ * (d * x⁻¹) + θ ^ 2 * (d ^ 2 * (x⁻¹) ^ 2 / 2)
  have hg : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      (d * (x + θ * d)⁻¹ - d * x⁻¹ + 2 * θ * (d ^ 2 * (x⁻¹) ^ 2 / 2)) (Icc 0 1) θ := by
    intro θ hθ
    have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun θ : ℝ => x + (θ : ℂ) * d) d θ := by
      simpa using (h0.mul_const d).const_add x
    have hs : x + θ * d ∈ Complex.slitPlane :=
      Or.inr (hδ.trans_le (seg_im hx hy hθ)).ne'
    have h2 := h1.clog_real hs
    have h3 := (h2.sub (h0.mul_const (d * x⁻¹))).add ((h0.pow 2).mul_const (d ^ 2 * (x⁻¹) ^ 2 / 2))
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    rw [div_eq_mul_inv]; norm_num
  have hb : ∀ θ ∈ Ico (0 : ℝ) 1,
      ‖d * (x + θ * d)⁻¹ - d * x⁻¹ + 2 * θ * (d ^ 2 * (x⁻¹) ^ 2 / 2)‖ ≤ ‖d‖ ^ 3 / δ ^ 3 := by
    intro θ hθ
    have hθ' := Ico_subset_Icc_self hθ
    have h0 := hne θ hθ'
    have e : d * (x + θ * d)⁻¹ - d * x⁻¹ + 2 * θ * (d ^ 2 * (x⁻¹) ^ 2 / 2) =
        θ ^ 2 * (d ^ 3 * ((x⁻¹) ^ 2 * (x + θ * d)⁻¹)) := by
      obtain ⟨y, hy⟩ : ∃ y, y = x + θ * d := ⟨_, rfl⟩
      rw [← hy] at h0 ⊢
      field_simp
      rw [hy]; ring
    have h1 : ‖x⁻¹‖ ≤ δ⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hδ (hx.trans (Complex.im_le_norm _))
    have h2 : ‖(x + θ * d)⁻¹‖ ≤ δ⁻¹ := by rw [norm_inv]; exact inv_anti₀ hδ (hseg θ hθ')
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hθ.1]
    calc θ ^ 2 * (‖d‖ ^ 3 * (‖x⁻¹‖ ^ 2 * ‖(x + θ * d)⁻¹‖))
        ≤ 1 * (‖d‖ ^ 3 * (δ⁻¹ ^ 2 * δ⁻¹)) := by
          gcongr
          exact pow_le_one₀ hθ.1 hθ.2.le
      _ = ‖d‖ ^ 3 / δ ^ 3 := by field_simp
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb
  have e : g 1 - g 0 = Complex.log (x + d) - Complex.log x - d * x⁻¹ + d ^ 2 * (x⁻¹) ^ 2 / 2 := by
    simp only [g]; push_cast; simp; ring
  rw [e] at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  simp [Complex.log_re, Complex.sub_re, Complex.add_re]

theorem log_lip (hδ : 0 < δ) {x d : ℂ} (hx : δ ≤ x.im) (hy : δ ≤ (x + d).im) :
    |Real.log ‖x + d‖ - Real.log ‖x‖| ≤ ‖d‖ / δ := by
  let g : ℝ → ℂ := fun θ => Complex.log (x + θ * d)
  have hg : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (d / (x + θ * d)) (Icc 0 1) θ := by
    intro θ hθ
    have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun θ : ℝ => x + (θ : ℂ) * d) d θ := by
      simpa using (h0.mul_const d).const_add x
    exact (h1.clog_real (Or.inr (hδ.trans_le (seg_im hx hy hθ)).ne')).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hg (C := ‖d‖ / δ) fun θ hθ => by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ
      ((seg_im hx hy (Ico_subset_Icc_self hθ)).trans (Complex.im_le_norm _))
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  simp [g, Complex.log_re, Complex.sub_re]

end MoT.S07C
