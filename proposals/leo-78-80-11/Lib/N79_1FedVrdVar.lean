import IGBlueprint.Lib.N31_4
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N30_2MeanAnchor

/-!
# `ValueRead` of node 79.1: flat test functions near the real line

`φ(x,y) = -a(x) B'(y)` with `B = 1` for `y ≤ δ/3` and `B = 0` for `y ≥ 2δ/3`. A test `χ` of `H` vanishes near the real line, so integration by parts gives
`∫ χ φ = ∫ ∂_y χ · a B`, and by Cauchy–Schwarz `(∫ χ φ)² ≤ 2π δ ∫ a² · ip χ χ`. By `N31_4.cov_le` the variance of the zero-boundary field of `H` at `φ` is at most `2π δ ∫ a²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Distributions

namespace IGBlueprint.Lib.N79_1FedVrd

open IGBlueprint IGBlueprint.Lib.N31_4

/-- The height profile: 1 below `δ/3`, 0 above `2δ/3`. -/
def pro (δ y : ℝ) : ℝ := Real.smoothTransition (2 - 3 * y / δ)

variable {δ : ℝ} {a : ℝ → ℝ}

theorem pro_smooth : ContDiff ℝ (⊤ : ℕ∞) (pro δ) := by
  unfold pro
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const δ))

theorem pro_abs (y : ℝ) : |pro δ y| ≤ 1 := by
  unfold pro
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem pro_one (hδ : 0 < δ) {y : ℝ} (h : y ≤ δ / 3) : pro δ y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 3 * y / δ ≤ 1 := by rw [div_le_one hδ]; linarith
  linarith

theorem pro_zero (hδ : 0 < δ) {y : ℝ} (h : 2 * δ / 3 ≤ y) : pro δ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ 3 * y / δ := by rw [le_div_iff₀ hδ]; linarith
  linarith

theorem dpro_supp (hδ : 0 < δ) {y : ℝ} (h : deriv (pro δ) y ≠ 0) : y ∈ Icc (δ / 3) (2 * δ / 3) := by
  by_contra h'
  rw [mem_Icc, not_and_or, not_le, not_le] at h'
  refine h ?_
  rcases h' with h' | h'
  · have e : pro δ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds h'] with x hx using pro_one hδ (le_of_lt hx)
    rw [e.deriv_eq, deriv_const]
  · have e : pro δ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h'] with x hx using pro_zero hδ (le_of_lt hx)
    rw [e.deriv_eq, deriv_const]

theorem dpro_smooth : ContDiff ℝ (⊤ : ℕ∞) (deriv (pro δ)) :=
  ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 pro_smooth).2

theorem dpro_int (hδ : 0 < δ) : ∫ y, deriv (pro δ) y = -1 := by
  have hc : HasCompactSupport (deriv (pro δ)) :=
    HasCompactSupport.intro isCompact_Icc fun y hy => by
      by_contra h
      exact hy (dpro_supp hδ h)
  have h := integral_of_hasDerivAt_of_tendsto (f := pro δ) (f' := deriv (pro δ)) (m := 1) (n := 0)
    (fun y => ((pro_smooth.differentiable (by simp)) y).hasDerivAt)
    (dpro_smooth.continuous.integrable_of_hasCompactSupport hc)
    (tendsto_const_nhds.congr' ((eventually_le_atBot (δ / 3)).mono fun y hy => (pro_one hδ hy).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (2 * δ / 3)).mono fun y hy => (pro_zero hδ hy).symm))
  rw [h]; norm_num

theorem int_prod (f g : ℝ → ℝ) : ∫ z : ℂ, f z.re * g z.im = (∫ x, f x) * ∫ y, g y := by
  rw [← integral_prod_mul, ← Measure.volume_eq_prod,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding]
  rfl

theorem integrable_prod {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) : Integrable fun z : ℂ => f z.re * g z.im :=
  (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).2
    (hf.mul_prod hg)

/-- The primitive in the vertical direction. -/
def prim (a : ℝ → ℝ) (δ : ℝ) (z : ℂ) : ℝ := a z.re * pro δ z.im

theorem prim_smooth (ha : ContDiff ℝ (⊤ : ℕ∞) a) : ContDiff ℝ (⊤ : ℕ∞) (prim a δ) :=
  (ha.comp Complex.reCLM.contDiff).mul (pro_smooth.comp Complex.imCLM.contDiff)

theorem prim_dy (ha : ContDiff ℝ (⊤ : ℕ∞) a) (z : ℂ) : fderiv ℝ (prim a δ) z Complex.I = a z.re * deriv (pro δ) z.im := by
  have h1 : HasDerivAt (fun t : ℝ => z + t * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add z
  have h2 : HasFDerivAt (prim a δ) (fderiv ℝ (prim a δ) z) (z + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using (((prim_smooth ha).differentiable (by simp)) z).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => a z.re * pro δ (z.im + t)) (a z.re * deriv (pro δ) z.im) 0 := by
    have := ((pro_smooth (δ := δ)).differentiable (by simp) (z.im + 0)).hasDerivAt.comp_const_add z.im 0
    simpa using this.const_mul (a z.re)
  refine h3.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  simp [prim]

/-- The dominating function. -/
def dom (a : ℝ → ℝ) (δ : ℝ) (z : ℂ) : ℝ := |a z.re| * (Ioo 0 δ).indicator (fun _ => (1 : ℝ)) z.im

theorem dom_sq (z : ℂ) : dom a δ z ^ 2 = a z.re ^ 2 * (Ioo 0 δ).indicator (fun _ => (1 : ℝ)) z.im := by
  unfold dom
  rw [mul_pow, sq_abs]
  congr 1
  by_cases h : z.im ∈ Ioo 0 δ <;> simp [h]

theorem dom_int (hδ : 0 < δ) : ∫ z, dom a δ z ^ 2 = (∫ x, a x ^ 2) * δ := by
  simp_rw [dom_sq]
  rw [int_prod (fun x => a x ^ 2), integral_indicator measurableSet_Ioo]
  simp [hδ.le]

theorem dom_memLp (ha : Continuous a) (hc : HasCompactSupport a) : MemLp (dom a δ) 2 volume := by
  have hm : Measurable (dom a δ) := by
    unfold dom
    exact (ha.measurable.comp Complex.measurable_re).norm.mul ((measurable_const.indicator measurableSet_Ioo).comp Complex.measurable_im)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [dom_sq]
  have h1 : HasCompactSupport fun x => a x * a x := hc.mul_right
  have h2 : Integrable fun x => a x ^ 2 := by
    simp_rw [sq]
    exact (ha.mul ha).integrable_of_hasCompactSupport h1
  have h3 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 δ) volume := integrableOn_const measure_Ioo_lt_top.ne
  exact integrable_prod h2 ((integrable_indicator_iff measurableSet_Ioo).2 h3)

/-- **The flat estimate.** -/
theorem flat_sq_le (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a) (hδ : 0 < δ) (χ : HTest) :
    (∫ z, χ z * (a z.re * deriv (pro δ) z.im)) ^ 2 ≤ (2 * π * ((∫ x, a x ^ 2) * δ)) * ip χ χ := by
  have hχ := χ.hasCompactSupport
  have cP := (prim_smooth (δ := δ) ha).continuous
  have cD : Continuous fun z => fderiv ℝ (prim a δ) z Complex.I :=
    ((prim_smooth (δ := δ) ha).continuous_fderiv (by simp)).clm_apply continuous_const
  have cχ : Continuous (χ : ℂ → ℝ) := (contDiff_top χ).continuous
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (f := χ) (g := prim a δ) (v := Complex.I)
    (((continuous_pd χ Complex.I).mul cP).integrable_of_hasCompactSupport (hasCompactSupport_pd χ _).mul_right)
    ((cχ.mul cD).integrable_of_hasCompactSupport hχ.mul_right)
    ((cχ.mul cP).integrable_of_hasCompactSupport hχ.mul_right)
    (fun x _ => differentiable χ x) (fun x _ => (prim_smooth ha).differentiable (by simp) x)
  simp_rw [prim_dy ha] at h1
  rw [h1, neg_sq]
  have mu : MemLp (fun z => |pd χ Complex.I z|) 2 volume :=
    ((continuous_pd χ Complex.I).memLp_of_hasCompactSupport (hasCompactSupport_pd χ _)).norm
  have mg := dom_memLp (δ := δ) ha.continuous hc
  have h2 : |∫ z, fderiv ℝ χ z Complex.I * prim a δ z| ≤ ∫ z, |pd χ Complex.I z| * dom a δ z := by
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (mu.integrable_mul mg) (Eventually.of_forall fun z => ?_))
    show |pd χ Complex.I z * prim a δ z| ≤ _
    rw [abs_mul]
    by_cases hz : z ∈ QuantumZipper.H
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hz' : 0 < z.im := hz
      unfold prim dom
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases h : z.im < δ
      · rw [indicator_of_mem (show z.im ∈ Ioo 0 δ from ⟨hz', h⟩)]
        exact pro_abs _
      · rw [pro_zero hδ (by linarith [not_lt.1 h]), abs_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [pd_eq_zero_of_notMem χ Complex.I z hz, abs_zero, zero_mul]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
  have h3 := N30_2MeanAnchor.sq_integral_mul_le mu mg
  rw [dom_int hδ] at h3
  have h4 : ∫ z, |pd χ Complex.I z| ^ 2 ≤ 2 * π * ip χ χ := by
    unfold ip
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    refine integral_mono (mu.integrable_sq) (integrable_ipd χ χ) fun z => ?_
    show |pd χ Complex.I z| ^ 2 ≤ _
    rw [sq_abs]
    nlinarith [sq_nonneg (pd χ 1 z)]
  have hA : 0 ≤ (∫ x, a x ^ 2) * δ := mul_nonneg (integral_nonneg fun _ => sq_nonneg _) hδ.le
  calc (∫ z, fderiv ℝ χ z Complex.I * prim a δ z) ^ 2 = |∫ z, fderiv ℝ χ z Complex.I * prim a δ z| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ z, |pd χ Complex.I z| * dom a δ z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ ≤ _ := h3
    _ ≤ (2 * π * ip χ χ) * ((∫ x, a x ^ 2) * δ) := mul_le_mul_of_nonneg_right h4 hA
    _ = _ := by ring

end IGBlueprint.Lib.N79_1FedVrd
