import IGBlueprint.Lib.N29_4MeanRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- The rescaled inverse position converges to `-i` at the upper end. -/
theorem inverse_imaginary_read {g : ℂ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hg : ∀ r : ℝ, R ≤ r → ‖g (r*I)-r*I‖ ≤ C/r) :
    Tendsto (fun r : ℝ => (r : ℂ)/(g (r*I))) atTop (𝓝 (-I)) := by
  have hdiv : Tendsto (fun r : ℝ => g (r*I)/(r : ℂ)-I) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => C/r) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
    have h := hg r ((le_max_left _ _).trans hr)
    rw [show g (r*I)/(r : ℂ)-I = (g (r*I)-r*I)/(r : ℂ) by field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr0.ne'] <;> ring, norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    calc _ ≤ (C/r)/r := div_le_div_of_nonneg_right h hr0.le
      _ ≤ C/r := div_le_self (div_nonneg hC hr0.le) ((le_max_right _ _).trans hr)
  have hpos : Tendsto (fun r : ℝ => g (r*I)/(r : ℂ)) atTop (𝓝 I) := by
    simpa only [sub_add_cancel,zero_add] using hdiv.add_const I
  have hi := hpos.inv₀ I_ne_zero
  simpa [inv_div,inv_I] using hi

/-- The logarithm of `1+δ` has the real first order coefficient of `δ`. -/
theorem scaled_log_re {u : ℝ → ℝ} {δ : ℝ → ℂ} {v : ℂ}
    (hu : ∀ᶠ r in atTop, 0 ≤ u r)
    (hδ : Tendsto (fun r : ℝ => (u r : ℂ)*δ r) atTop (𝓝 v))
    (hsmall : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => u r*Real.log ‖1+δ r‖) atTop (𝓝 v.re) := by
  have hr : Tendsto (fun r : ℝ => u r*(δ r).re) atTop (𝓝 v.re) := by
    simpa [Function.comp_def,mul_re] using (continuous_re.tendsto _).comp hδ
  have hn : Tendsto (fun r : ℝ => ‖(u r : ℂ)*δ r‖*‖δ r‖) atTop (𝓝 0) := by
    simpa using hδ.norm.mul hsmall.norm
  have herr : Tendsto (fun r : ℝ => u r*Real.log ‖1+δ r‖-u r*(δ r).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hn
    filter_upwards [hsmall.norm.eventually (Iic_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1/2)),hu] with r hs hr0
    have he := norm_log_one_add_sub_self_le (show ‖δ r‖ < 1 from hs.trans_lt (by norm_num))
    have hinv : (1-‖δ r‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have he' : ‖log (1+δ r)-δ r‖ ≤ ‖δ r‖^2 := he.trans (by nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg ‖δ r‖)])
    have hh := abs_re_le_norm (log (1+δ r)-δ r)
    rw [sub_re,log_re] at hh
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg hr0,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hr0]
    calc u r*|Real.log ‖1+δ r‖-(δ r).re| ≤ u r*‖δ r‖^2 := mul_le_mul_of_nonneg_left (hh.trans he') hr0
      _ = _ := by ring
  simpa only [sub_add_cancel,zero_add] using herr.add hr

/-- Pointwise first sine extraction of the half-plane Green kernel, allowing
an actual hydrodynamic map at the remote argument. -/
theorem greenH_imaginary_read {g : ℂ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hg : ∀ r : ℝ, R ≤ r → ‖g (r*I)-r*I‖ ≤ C/r) (y : ℂ) :
    Tendsto (fun r : ℝ => r*QuantumZipper.greenH (g (r*I)) y) atTop (𝓝 (2*y.im)) := by
  have hi := inverse_imaginary_read hC hR hg
  have hdelta (z : ℂ) : Tendsto (fun r : ℝ => (r : ℂ)*(-z/g (r*I))) atTop (𝓝 (I*z)) := by
    have hv := hi.const_mul (-z)
    convert hv using 1 <;> try ring
    funext r
    ring
  have hsmall (z : ℂ) : Tendsto (fun r : ℝ => -z/g (r*I)) atTop (𝓝 0) := by
    have h := (continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have ht : Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)*((r : ℂ)*(-z/g (r*I)))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h.mul (hdelta z)
    apply ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    push_cast
    rw [←mul_assoc,inv_mul_cancel₀ (show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne'),one_mul]
  have h1 := scaled_log_re (u := fun r : ℝ => r) (eventually_ge_atTop 0) (hdelta (conj y)) (hsmall (conj y))
  have h2 := scaled_log_re (u := fun r : ℝ => r) (eventually_ge_atTop 0) (hdelta y) (hsmall y)
  have h := h1.sub h2
  have he : (I*conj y).re-(I*y).re = 2*y.im := by simp [mul_re]; ring
  rw [he] at h
  refine h.congr' ?_
  have hne : ∀ᶠ r : ℝ in atTop, g (r*I) ≠ 0 := by
    filter_upwards [hi.eventually (ball_mem_nhds (-I) (by norm_num : (0 : ℝ) < 1/2))] with r hr h0
    rw [h0,div_zero,dist_zero_left,norm_neg,norm_I] at hr
    norm_num at hr
  have hn (z : ℂ) : ∀ᶠ r : ℝ in atTop, (1+(-z/g (r*I))) ≠ 0 := by
    filter_upwards [(hsmall z).norm.eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1/2))] with r hr he
    have hh : -z/g (r*I) = -1 := by linear_combination he
    rw [hh,norm_neg,norm_one] at hr
    norm_num at hr
  filter_upwards [hne,hn (conj y),hn y] with r hr hc hy
  have hsplit (z : ℂ) (hz : 1+(-z/g (r*I)) ≠ 0) :
      Real.log ‖g (r*I)-z‖ = Real.log ‖g (r*I)‖+Real.log ‖1+(-z/g (r*I))‖ := by
    rw [show g (r*I)-z = g (r*I)*(1+(-z/g (r*I))) by field_simp; ring,
      norm_mul,Real.log_mul (norm_ne_zero_iff.2 hr) (norm_ne_zero_iff.2 hz)]
  unfold QuantumZipper.greenH
  rw [hsplit _ hc,hsplit _ hy]
  ring

/-- The first Green-decrement read at infinity gives twice the difference of
the original and mapped imaginary parts. -/
theorem actual_green_first {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (x : ℂ) :
    Tendsto (fun r : ℝ => r*(QuantumZipper.greenH (r*I) x-
      QuantumZipper.greenH (a.g t (r*I)) (a.g t x))) atTop
      (𝓝 (2*(x.im-(a.g t x).im))) := by
  obtain ⟨C,R,hC,hR,hg⟩ := actual_imaginary_bound ha t
  have h1 := greenH_imaginary_read (g := id) (C := 0) (R := 1) (by norm_num) (by norm_num)
    (by intro r hr; simp) x
  have h2 := greenH_imaginary_read hC hR (fun r hr => (hg r hr).2) (a.g t x)
  convert h1.sub h2 using 1 <;> try ring
  funext r
  simp [id]
  ring

/-- Extracting the first sine coefficient again gives four times the actual
half-capacity, with the Green normalization of the frozen statement. -/
theorem actual_green_second {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Tendsto (fun r : ℝ => r*(2*(((r : ℂ)*I).im-(a.g t (r*I)).im))) atTop
      (𝓝 (4*(a.cap t : ℝ))) := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  have hlim := (HPHull.tendsto_hcap ⟨_,hK⟩ hg).comp hK.tendsto_ofReal_mul_I
  have hcap : HPHull.hcap ⟨fillH (a.track t),hK⟩ = 2*(a.cap t : ℝ) :=
    (N29_3.two_mul_eq_hcap ha.1 ((n29_3 a ha).1 t) hK).symm
  rw [hcap] at hlim
  have hh := ((continuous_re.tendsto _).comp hlim).const_mul 2
  convert hh using 1
  · funext r
    simp [Function.comp_def,mul_re,mul_im,sub_im]
    ring
  · simp
    ring

end IGBlueprint.Lib.N29_4
