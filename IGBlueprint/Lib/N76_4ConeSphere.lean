import Mathlib

/-! Integrals over the unit sphere of `ℝ³`: polar coordinates and the exponential integral. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real RealInnerProductSpace Pointwise

namespace IGBlueprint.Lib.N76_4Cone

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The first unit vector. -/
def e : E := EuclideanSpace.single 0 1

/-- The surface measure of the unit sphere. -/
def σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere

instance : IsFiniteMeasure σ := by unfold σ; infer_instance

theorem sigma_ne_zero : σ ≠ 0 := by
  have : (volume : Measure E).toSphere ≠ 0 := Measure.toSphere_ne_zero _
  exact this

theorem norm_e : ‖e‖ = 1 := by simp [e]

theorem inner_e (y : E) : ⟪e, y⟫ = y 0 := by
  simp [e, EuclideanSpace.inner_single_left]

/-- The exponential integral over the sphere. -/
def S (a : E) : ℝ≥0∞ := ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (Real.exp ⟪a, (θ : E)⟫) ∂σ

theorem S_integrand_cont (a : E) : Continuous fun θ : sphere (0 : E) 1 => Real.exp ⟪a, (θ : E)⟫ := by
  fun_prop

theorem S_ne_top (a : E) : S a ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : sphere (0 : E) 1, ENNReal.ofReal (Real.exp ‖a‖) ∂σ) ?_ ?_
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · refine lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h := real_inner_le_norm a (θ : E)
    rwa [norm_eq_of_mem_sphere θ, mul_one] at h

theorem S_ne_zero (a : E) : S a ≠ 0 := by
  have h : ∀ θ : sphere (0 : E) 1, ENNReal.ofReal (Real.exp ⟪a, (θ : E)⟫) ≠ 0 := fun θ => by
    simp [Real.exp_pos]
  refine fun h0 => sigma_ne_zero ?_
  rw [S, lintegral_eq_zero_iff (S_integrand_cont a).measurable.ennreal_ofReal] at h0
  have : ∀ᵐ θ ∂σ, False := h0.mono fun θ hθ => h θ hθ
  exact ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 this)

/-- Polar coordinates in `ℝ³`. -/
theorem lintegral_polar {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂σ := by
  have h1 : ∫⁻ y, f y = ∫⁻ y : ({(0 : E)}ᶜ : Set E), f y ∂(volume.comap Subtype.val) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
  have hg : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : E)) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have h3 : ∫⁻ y : ({(0 : E)}ᶜ : Set E), f y ∂(volume.comap Subtype.val) =
      ∫⁻ p, f ((p.2 : ℝ) • (p.1 : E)) ∂(σ.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
    unfold σ
    rw [← h2.lintegral_comp hg]
    refine lintegral_congr fun y => ?_
    congr 1
    have := (homeomorphUnitSphereProd E).symm_apply_apply y
    exact (congrArg Subtype.val this).symm
  rw [h1, h3, lintegral_prod_symm' _ hg]
  have hd : Module.finrank ℝ E - 1 = 2 := by simp
  rw [hd, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg.lintegral_prod_left']
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) * ∫⁻ θ : sphere (0 : E) 1, f (r • (θ : E)) ∂σ)

/-- The surface measure is invariant under linear isometries. -/
theorem sigma_map (L : E ≃ₗᵢ[ℝ] E) {g : sphere (0 : E) 1 → ℝ≥0∞} (hg : Measurable g)
    (T : sphere (0 : E) 1 → sphere (0 : E) 1) (hT : ∀ θ, (T θ : E) = L θ) :
    ∫⁻ θ, g (T θ) ∂σ = ∫⁻ θ, g θ ∂σ := by
  have hTm : Measurable T := by
    have : T = fun θ => ⟨L θ, by simp [norm_eq_of_mem_sphere]⟩ := funext fun θ => Subtype.ext (hT θ)
    rw [this]
    exact Measurable.subtype_mk (L.continuous.measurable.comp measurable_subtype_coe)
  have hmap : σ.map T = σ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hTm hs]
    unfold σ
    rw [Measure.toSphere_apply' _ (hTm hs), Measure.toSphere_apply' _ hs]
    congr 1
    have himg : Ioo (0 : ℝ) 1 • ((↑) '' (T ⁻¹' s) : Set E) = L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
      constructor
      · rintro ⟨r, hr, z, ⟨θ, hθ, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨T θ, hθ, rfl⟩, by rw [hT, map_smul]⟩
      · rintro ⟨r, hr, z, ⟨θ, hθ, rfl⟩, h⟩
        have hθ' : ‖L.symm θ‖ = 1 := by simp [norm_eq_of_mem_sphere]
        refine ⟨r, hr, L.symm θ, ⟨⟨L.symm θ, by simpa using hθ'⟩, ?_, rfl⟩, ?_⟩
        · have : T ⟨L.symm θ, by simpa using hθ'⟩ = θ := Subtype.ext (by rw [hT]; simp)
          rwa [this]
        · have := congrArg L.symm h
          simpa using this
    rw [himg]
    exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _
  rw [← lintegral_map hg hTm, hmap]

/-- The exponential integral only depends on the length of the vector. -/
theorem S_norm (a : E) : S a = S (‖a‖ • e) := by
  have h1 : ‖a‖ = ‖‖a‖ • e‖ := by rw [norm_smul, norm_e]; simp
  set L : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (a - ‖a‖ • e))ᗮ.reflection
  have hL : L a = ‖a‖ • e := Submodule.reflection_sub h1
  let T : sphere (0 : E) 1 → sphere (0 : E) 1 := fun θ => ⟨L θ, by simp [norm_eq_of_mem_sphere]⟩
  have hg : Measurable fun θ : sphere (0 : E) 1 => ENNReal.ofReal (Real.exp ⟪‖a‖ • e, (θ : E)⟫) :=
    (S_integrand_cont _).measurable.ennreal_ofReal
  unfold S
  rw [← sigma_map L hg T fun _ => rfl]
  refine lintegral_congr fun θ => ?_
  show _ = ENNReal.ofReal (Real.exp ⟪‖a‖ • e, L θ⟫)
  rw [← hL, L.inner_map_map]

/-- `ℝ³` as a line times a plane. -/
theorem lintegral_cyl {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable fun p : ℝ × ℝ => g p.1 p.2) :
    ∫⁻ y : E, g (y 0) ‖y‖ = ∫⁻ z : ℝ, ∫⁻ w : ℂ, g z (Real.sqrt (z ^ 2 + ‖w‖ ^ 2)) := by
  let M : ℝ × ℂ → E := fun p => WithLp.toLp 2 ![p.1, p.2.re, p.2.im]
  have hM : MeasurePreserving M := by
    have h1 : MeasurePreserving (fun p : ℝ × ℂ => (p.1, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        (Complex.measurableEquivRealProd p.2))) :=
      (MeasurePreserving.id volume).prod (((volume_preserving_finTwoArrow ℝ).symm _).comp
        Complex.volume_preserving_equiv_real_prod)
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
    have h3 := PiLp.volume_preserving_toLp (Fin 3)
    have : M = (WithLp.toLp 2) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ∘
        fun p : ℝ × ℂ => (p.1, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
          (Complex.measurableEquivRealProd p.2)) := by
      funext p
      refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      fin_cases i <;> rfl
    rw [this]
    exact h3.comp (h2.comp h1)
  have hnorm : ∀ p : ℝ × ℂ, ‖M p‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := fun p => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    simp [M]
    ring
  have hm : Measurable fun y : E => g (y 0) ‖y‖ :=
    hg.comp (((measurable_pi_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).measurable).prodMk measurable_norm)
  rw [← hM.lintegral_comp hm, Measure.volume_eq_prod, lintegral_prod]
  · refine lintegral_congr fun z => lintegral_congr fun w => ?_
    rw [hnorm]
    simp [M]
  · exact (hm.comp hM.measurable).aemeasurable

/-- A radial integral over the plane. -/
theorem lintegral_plane {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℂ, f ‖w‖ = ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ρ) * f ρ := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    have hρ0 : (0 : ℝ) < ρ := hρ
    simp only [Complex.norm_polarCoord_symm, abs_of_pos hρ0, smul_eq_mul]
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      show π - -π = 2 * π by ring, ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
    ring
  · simp only [Complex.norm_polarCoord_symm, smul_eq_mul]
    exact (Measurable.mul (by fun_prop) (hf.comp (by fun_prop))).aemeasurable

/-- The substitution `r² = z² + ρ²`. -/
theorem lintegral_shell {f : ℝ → ℝ≥0∞} (z : ℝ) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * f (Real.sqrt (z ^ 2 + ρ ^ 2)) =
      ∫⁻ r in Ioi |z|, ENNReal.ofReal r * f r := by
  have hpos : ∀ ρ ∈ Ioi (0 : ℝ), (0 : ℝ) < z ^ 2 + ρ ^ 2 := fun ρ hρ => by
    have : (0 : ℝ) < ρ := hρ
    positivity
  have himg : (fun ρ => Real.sqrt (z ^ 2 + ρ ^ 2)) '' Ioi (0 : ℝ) = Ioi |z| := by
    ext r
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ0 : (0 : ℝ) < ρ := hρ
      show |z| < _
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    · intro hr
      have hr' : |z| < r := hr
      have h0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) hr'
      have h1 : z ^ 2 < r ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hr' (abs_nonneg _) two_ne_zero
      refine ⟨Real.sqrt (r ^ 2 - z ^ 2), Real.sqrt_pos.2 (by linarith), ?_⟩
      show Real.sqrt (z ^ 2 + Real.sqrt (r ^ 2 - z ^ 2) ^ 2) = r
      rw [Real.sq_sqrt (by linarith), add_sub_cancel, Real.sqrt_sq h0.le]
  have hd : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun ρ => Real.sqrt (z ^ 2 + ρ ^ 2))
      (ρ / Real.sqrt (z ^ 2 + ρ ^ 2)) (Ioi 0) ρ := fun ρ hρ => by
    have h : HasDerivAt (fun ρ => z ^ 2 + ρ ^ 2) (2 * ρ) ρ := by
      simpa using ((hasDerivAt_pow 2 ρ).const_add (z ^ 2))
    have h' := h.sqrt (hpos ρ hρ).ne'
    rw [mul_div_mul_left _ _ (two_ne_zero)] at h'
    exact h'.hasDerivWithinAt
  have hinj : InjOn (fun ρ => Real.sqrt (z ^ 2 + ρ ^ 2)) (Ioi 0) := fun a ha b hb h => by
    have h' := (Real.sqrt_inj (hpos a ha).le (hpos b hb).le).1 h
    have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    exact (pow_left_inj₀ ha'.le hb'.le two_ne_zero).1 (by linarith)
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hs : 0 < Real.sqrt (z ^ 2 + ρ ^ 2) := Real.sqrt_pos.2 (hpos ρ hρ)
  show ENNReal.ofReal ρ * _ = ENNReal.ofReal |ρ / Real.sqrt (z ^ 2 + ρ ^ 2)| *
    (ENNReal.ofReal (Real.sqrt (z ^ 2 + ρ ^ 2)) * f (Real.sqrt (z ^ 2 + ρ ^ 2)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (div_pos hρ0 hs), div_mul_cancel₀ _ hs.ne']

/-- The cylindrical form of the integral which computes `S`. -/
theorem lintegral_exp {f : ℝ → ℝ≥0∞} (hf : Measurable f) {κ : ℝ} (hκ : 0 < κ) :
    ∫⁻ y : E, ENNReal.ofReal (Real.exp (κ * y 0)) * f ‖y‖ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (4 * π * r * Real.sinh (κ * r) / κ) * f r := by
  rw [lintegral_cyl (g := fun z r => ENNReal.ofReal (Real.exp (κ * z)) * f r)
    (by exact Measurable.mul (by fun_prop) (hf.comp measurable_snd))]
  have h1 : ∀ z : ℝ, ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (κ * z)) * f (Real.sqrt (z ^ 2 + ‖w‖ ^ 2)) =
      ∫⁻ r in Ioi (0 : ℝ), (Ioi |z|).indicator (fun r =>
        ENNReal.ofReal (Real.exp (κ * z)) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * f r))) r := fun z => by
    have hfz : Measurable fun ρ => f (Real.sqrt (z ^ 2 + ρ ^ 2)) := hf.comp (by fun_prop)
    rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (κ * z))) (f := fun w : ℂ => f (Real.sqrt (z ^ 2 + ‖w‖ ^ 2)))
        (hfz.comp measurable_norm), lintegral_plane hfz, setLIntegral_indicator measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (abs_nonneg z)),
      lintegral_const_mul (ENNReal.ofReal (Real.exp (κ * z)))
        (show Measurable fun r : ℝ => ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * f r) by fun_prop),
      lintegral_const_mul (ENNReal.ofReal (2 * π)) (show Measurable fun r : ℝ => ENNReal.ofReal r * f r by fun_prop),
      ← lintegral_shell (f := f) z]
    congr 1
    rw [← lintegral_const_mul (ENNReal.ofReal (2 * π))
      (show Measurable fun ρ : ℝ => ENNReal.ofReal ρ * f (Real.sqrt (z ^ 2 + ρ ^ 2)) from
        Measurable.mul (by fun_prop) hfz)]
    refine lintegral_congr fun ρ => ?_
    rw [ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
    ring
  simp_rw [h1]
  have hm : Measurable fun p : ℝ × ℝ => (Ioi |p.1|).indicator (fun r =>
      ENNReal.ofReal (Real.exp (κ * p.1)) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * f r))) p.2 := by
    have hs : MeasurableSet {p : ℝ × ℝ | |p.1| < p.2} := measurableSet_lt (by fun_prop) measurable_snd
    have hF : Measurable fun p : ℝ × ℝ =>
        ENNReal.ofReal (Real.exp (κ * p.1)) * (ENNReal.ofReal (2 * π) * (ENNReal.ofReal p.2 * f p.2)) :=
      Measurable.mul (by fun_prop)
        (Measurable.mul measurable_const (Measurable.mul (by fun_prop) (hf.comp measurable_snd)))
    exact hF.indicator hs
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hswap : ∀ z : ℝ, (Ioi |z|).indicator (fun r => ENNReal.ofReal (Real.exp (κ * z)) *
      (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * f r))) r =
      (Ioo (-r) r).indicator (fun z => ENNReal.ofReal (Real.exp (κ * z))) z *
        (ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * f r)) := fun z => by
    by_cases h : |z| < r
    · rw [indicator_of_mem (show r ∈ Ioi |z| from h), indicator_of_mem (show z ∈ Ioo (-r) r from abs_lt.1 h)]
    · rw [indicator_of_notMem (show r ∉ Ioi |z| from h),
        indicator_of_notMem (fun h' : z ∈ Ioo (-r) r => h (abs_lt.2 h')), zero_mul]
  simp_rw [hswap]
  rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Ioo), lintegral_indicator measurableSet_Ioo]
  have hint : ∫ z in Ioo (-r) r, Real.exp (κ * z) = 2 * Real.sinh (κ * r) / κ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hκ.ne', integral_exp, Real.sinh_eq,
      smul_eq_mul, mul_neg]
    field_simp
  have hsinh : 0 ≤ Real.sinh (κ * r) := Real.sinh_nonneg_iff.2 (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun z => Real.exp (κ * z)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun z => (Real.exp_pos _).le), hint, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The length of `κ e`, as a function of `κ`. -/
theorem S_cont : Continuous fun κ : ℝ => (S (κ • e)).toReal := by
  have h : (fun κ : ℝ => (S (κ • e)).toReal) =
      fun κ => ∫ θ : sphere (0 : E) 1, Real.exp ⟪κ • e, (θ : E)⟫ ∂σ := by
    funext κ
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun θ => (Real.exp_pos _).le)
      (S_integrand_cont _).aestronglyMeasurable]
    rfl
  rw [h]
  have := continuous_parametric_integral_of_continuous (μ := σ) (s := univ)
    (f := fun (κ : ℝ) (θ : sphere (0 : E) 1) => Real.exp ⟪κ • e, (θ : E)⟫) (by fun_prop) isCompact_univ
  simpa using this

theorem S_toReal_pos (a : E) : 0 < (S a).toReal := ENNReal.toReal_pos (S_ne_zero a) (S_ne_top a)

/-- **The value of the exponential integral.** -/
theorem S_value {κ : ℝ} (hκ : 0 < κ) : (S (κ • e)).toReal = 4 * π * Real.sinh κ / κ := by
  set F : ℝ → ℝ := fun r => r ^ 2 * (S ((κ * r) • e)).toReal
  set G : ℝ → ℝ := fun r => 4 * π * r * Real.sinh (κ * r) / κ
  have hF : Continuous F := (continuous_pow 2).mul (S_cont.comp (continuous_const.mul continuous_id))
  have hG : Continuous G := by fun_prop
  have hGpos : ∀ r : ℝ, 0 < r → 0 ≤ G r := fun r hr => by
    have : 0 ≤ Real.sinh (κ * r) := Real.sinh_nonneg_iff.2 (by positivity)
    positivity
  have hFpos : ∀ r : ℝ, 0 ≤ F r := fun r => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hae : (fun r => ENNReal.ofReal (F r)) =ᵐ[volume.restrict (Ioi 0)] fun r => ENNReal.ofReal (G r) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hF.measurable.ennreal_ofReal
      hG.measurable.ennreal_ofReal fun A hA _ => ?_
    have hf : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hA
    have key : ∀ H : ℝ → ℝ≥0∞, ∫⁻ r in Ioi (0 : ℝ), H r * A.indicator 1 r =
        ∫⁻ r in A, H r ∂(volume.restrict (Ioi 0)) := fun H => by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun r => ?_
      by_cases h : r ∈ A <;> simp [h]
    have h1 := lintegral_exp hf hκ
    rw [lintegral_polar (f := fun y => ENNReal.ofReal (Real.exp (κ * y 0)) * A.indicator 1 ‖y‖)
      (Measurable.mul ((by fun_prop : Continuous fun y : E => Real.exp (κ * y 0)).measurable.ennreal_ofReal)
        (hf.comp measurable_norm))] at h1
    rw [← key, ← key]
    refine Eq.trans ?_ h1
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have h2 : ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (Real.exp (κ * (r • (θ : E)) 0)) *
        A.indicator 1 ‖r • (θ : E)‖ ∂σ = S ((κ * r) • e) * A.indicator 1 r := by
      unfold S
      rw [← lintegral_mul_const _ (S_integrand_cont _).measurable.ennreal_ofReal]
      refine lintegral_congr fun θ => ?_
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le, real_inner_smul_left, inner_e,
        PiLp.smul_apply, smul_eq_mul, mul_assoc]
    show _ = ENNReal.ofReal (r ^ 2) * _
    rw [h2, ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_toReal (S_ne_top _), mul_assoc]
  have hae' : F =ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hr hr0
    have := congrArg ENNReal.toReal hr
    rwa [ENNReal.toReal_ofReal (hFpos r), ENNReal.toReal_ofReal (hGpos r hr0)] at this
  have heq := Measure.eqOn_open_of_ae_eq hae' isOpen_Ioi hF.continuousOn hG.continuousOn
  have := heq (Set.mem_Ioi.2 (zero_lt_one : (0 : ℝ) < 1))
  simpa [F, G] using this

end IGBlueprint.Lib.N76_4Cone
