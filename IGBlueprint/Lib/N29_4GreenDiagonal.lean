import IGBlueprint.Lib.N29_4GreenTest
import IGBlueprint.Lib.N29_4DerivInfinity

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Sec6
open QuantumZipper.CA (cayley cayleyInv)

/-- The regular Green decrement at a point is the logarithmic conformal
radius decrement, using the actual hydrodynamic coordinate and derivative. -/
theorem actualGreenDiff_diagonal {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {z : ℂ}
    (hz : z ∈ a.exterior t) :
    actualGreenDiff a t z z = Real.log z.im-Real.log (a.g t z).im+Real.log ‖deriv (a.g t) z‖ := by
  have hK := prefix_hull ha t
  have hg := actual_mapOut ha t
  have hz' : z ∈ H \ fillH (a.track t) := by rwa [←exterior_eq_fill ha]
  have hzH : 0 < z.im := hz'.1
  have hgH : 0 < (a.g t z).im := hg.1.2.mapsTo hz'
  have hne := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hgH.le
  let v := a.g t z
  have hc := QuantumZipper.CA.one_sub_sq_norm_cayley v hne
  have hψ := actual_cayley_chart ha t
  have hψz : ‖cayley v‖ < 1 := mem_ball_zero_iff.1 (hψ.2.mapsTo hz)
  have h₁ : ‖1-cayley v*conj (cayley v)‖ = 1-‖cayley v‖^2 := by
    rw [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by nlinarith [norm_nonneg (cayley v)])]
  have hd : HasDerivAt cayley (2*I/(v+I)^2) v := by
    have hh : HasDerivAt (fun u => (u-I)/(u+I)) ((v+I-(v-I))/(v+I)^2) v := by
      simpa only [id_eq,one_mul,mul_one] using ((hasDerivAt_id v).sub_const I).fun_div ((hasDerivAt_id v).add_const I) hne
    rw [show v+I-(v-I) = 2*I by ring] at hh
    exact hh
  have hgd := (hg.1.1.differentiableAt (hK.isOpen.mem_nhds hz')).hasDerivAt
  have hder := (hd.comp z hgd).deriv
  have hderN : ‖deriv (cayley ∘ a.g t) z‖ = 2/‖v+I‖^2*‖deriv (a.g t) z‖ := by
    rw [hder,norm_mul,norm_div,norm_mul,norm_I,mul_one,norm_pow]
    norm_num
  have h0 : ‖v+I‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hgd0 : ‖deriv (a.g t) z‖ ≠ 0 := norm_ne_zero_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hK.isOpen hg.1.1 hg.1.2.injOn hz')
  have hzn : ‖z-conj z‖ = 2*z.im := by
    rw [show z-conj z = ((2*z.im : ℝ) : ℂ)*I by apply Complex.ext <;> simp <;> ring,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  unfold actualGreenDiff greenDiff
  simp only [Function.comp_apply,dslope_same]
  rw [hzn,h₁,hc,←Complex.sq_norm,hderN,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hzH.ne',
    Real.log_div (by positivity : (4*v.im) ≠ 0) (pow_ne_zero _ h0),
    Real.log_mul (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ h0)) hgd0,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ h0),
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hgH.ne',show (4 : ℝ) = 2*2 by norm_num,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  dsimp [v]
  ring

/-- The rescaled diagonal Green decrement tends to four times the half-capacity. -/
theorem actual_green_diagonal_limit {a : HalfPath} (ha : a.valid) (t : ℝ≥0) :
    Tendsto (fun r : ℝ => r^2*actualGreenDiff a t (r*I) (r*I)) atTop
      (𝓝 (4*(a.cap t : ℝ))) := by
  have hK := prefix_hull ha t
  have haxis := hK.tendsto_ofReal_mul_I
  have haxis' : Tendsto (fun r : ℝ => (r : ℂ)*I) atTop
      (cocompact ℂ ⊓ 𝓟 (a.exterior t)) := by
    rw [exterior_eq_fill ha,←Metric.cobounded_eq_cocompact]
    exact haxis
  have hD0 := (actual_deriv_tendsto ha t).comp haxis'
  have hδ : Tendsto (fun r : ℝ => deriv (a.g t) (r*I)-1) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hD0.sub_const 1
  have hD := actual_deriv_second ha t
  have hLogD := scaled_log_re (u := fun r : ℝ => r^2) (Eventually.of_forall (fun r => sq_nonneg r))
    (by simpa using hD) hδ
  have hLogD' : Tendsto (fun r : ℝ => r^2*Real.log ‖deriv (a.g t) (r*I)‖)
      atTop (𝓝 (2*(a.cap t : ℝ))) := by
    simpa [show ∀ v : ℂ, 1+(v-1) = v from fun v => by ring,mul_re] using hLogD
  obtain ⟨C,R,hC,hR,hbound⟩ := actual_imaginary_bound ha t
  let d := fun r : ℝ => (a.g t (r*I)).im-r
  have hd : Tendsto (fun r : ℝ => r*d r) atTop (𝓝 (-2*(a.cap t : ℝ))) := by
    have h := (actual_green_second ha t).const_mul (-1/2)
    convert h using 1
    · funext r
      simp [d,mul_im]
      ring
    · ring
  have hd0 : Tendsto (fun r : ℝ => d r/r) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => C/r) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (max R 1)] with r hr
    have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hh := abs_im_le_norm (a.g t (r*I)-(r : ℂ)*I)
    have hh' : |d r| ≤ C/r := by
      apply _root_.le_trans ?_ (hbound r ((le_max_left _ _).trans hr)).2
      simpa [d,sub_im,mul_im] using hh
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hr0]
    exact (div_le_self (abs_nonneg _) hr1).trans hh'
  have hdC : Tendsto (fun r : ℝ => ((d r/r : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_ofReal.tendsto (0 : ℝ)).comp hd0
  have hd2 : Tendsto (fun r : ℝ => (r : ℂ)^2*((d r/r : ℝ) : ℂ)) atTop (𝓝 (-2*(a.cap t : ℂ))) := by
    have hc := (continuous_ofReal.tendsto _).comp hd
    have hc' : Tendsto (fun r : ℝ => ((r*d r : ℝ) : ℂ)) atTop (𝓝 (-2*(a.cap t : ℂ))) := by
      simpa [Function.comp_def] using hc
    refine hc'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    push_cast
    field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']
  have hLogG := scaled_log_re (u := fun r : ℝ => r^2) (Eventually.of_forall (fun r => sq_nonneg r))
    (by simpa using hd2) hdC
  have hLogG' : Tendsto (fun r : ℝ => r^2*Real.log ((a.g t (r*I)).im/r))
      atTop (𝓝 (-2*(a.cap t : ℝ))) := by
    have h : Tendsto (fun r : ℝ => r^2*Real.log ‖1+((d r/r : ℝ) : ℂ)‖) atTop
        (𝓝 (-2*(a.cap t : ℝ))) := by simpa [mul_re] using hLogG
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    have hr0 := hR.trans_le hr
    have hg0 := (hbound r hr).1
    rw [←Complex.ofReal_one,←Complex.ofReal_add,norm_real,Real.norm_eq_abs,
      show 1+d r/r = (a.g t (r*I)).im/r by dsimp [d]; field_simp; ring,
      abs_of_pos (div_pos hg0 hr0)]
  have hsum := hLogD'.sub hLogG'
  have hval : 2*(a.cap t : ℝ)-(-2*(a.cap t : ℝ)) = 4*(a.cap t : ℝ) := by ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [haxis'.eventually (mem_inf_of_right (mem_principal_self (a.exterior t))),eventually_ge_atTop R] with r hz hr
  have hr0 := hR.trans_le hr
  have hg0 := (hbound r hr).1
  rw [actualGreenDiff_diagonal ha t hz,Real.log_div hg0.ne' hr0.ne']
  simp only [mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,zero_mul,add_zero]
  ring

end IGBlueprint.Lib.N29_4
