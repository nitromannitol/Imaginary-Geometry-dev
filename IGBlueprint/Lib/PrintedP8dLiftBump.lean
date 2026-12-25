import Mathlib

/-!
# A radial density spread over many scales

The density `h (log ‖z - z0‖) / (2 π ‖z - z0‖²)` has the mass of `h`. Its pairing with a smooth function which vanishes
somewhere on every circle it sees is small when `h` is spread out: the square is at most `2 π ∫ h² ∫ |∇ f|²`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV.LiftBump

/-- The density. -/
def ann (z0 : ℂ) (h : ℝ → ℝ) (z : ℂ) : ℝ := h (Real.log ‖z - z0‖) / (2 * π * ‖z - z0‖ ^ 2)

/-- The point of the circle of radius `r` at angle `θ`. -/
def circ (z0 : ℂ) (r θ : ℝ) : ℂ := z0 + (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)

lemma norm_circ_sub (z0 : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circ z0 r θ - z0‖ = r := by
  have e : circ z0 r θ - z0 = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [circ]
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]

lemma continuous_circ (z0 : ℂ) : Continuous fun p : ℝ × ℝ => circ z0 p.1 p.2 := by
  unfold circ; fun_prop

lemma hasDerivAt_circ (z0 : ℂ) (r θ : ℝ) :
    HasDerivAt (fun t => circ z0 r t) ((r : ℂ) * (-Real.sin θ + Real.cos θ * Complex.I)) θ := by
  have h1 : HasDerivAt (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_cos θ).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ((Real.sin t : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h := ((h1.add (h2.mul_const Complex.I)).const_mul (r : ℂ)).const_add z0
  refine h.congr_deriv ?_
  rw [Complex.ofReal_neg]

lemma norm_tangent (θ : ℝ) : ‖(-Real.sin θ + Real.cos θ * Complex.I : ℂ)‖ = 1 := by
  have e : (-Real.sin θ + Real.cos θ * Complex.I : ℂ) = Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination (-(Real.sin θ : ℂ)) * Complex.I_sq
  rw [e, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The density vanishes near its centre. -/
lemma ann_eq_zero_near {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ} (hs : Function.support h ⊆ Ioo s1 s2) {z : ℂ}
    (hz : ‖z - z0‖ < Real.exp s1) : ann z0 h z = 0 := by
  rcases eq_or_lt_of_le (norm_nonneg (z - z0)) with h0 | h0
  · simp [ann, ← h0]
  · have : h (Real.log ‖z - z0‖) = 0 := by
      by_contra hne
      have h1 := (hs (show Real.log ‖z - z0‖ ∈ Function.support h from hne)).1
      rw [Real.lt_log_iff_exp_lt h0] at h1
      linarith
    simp [ann, this]

lemma ann_eq_zero_far {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ} (hs : Function.support h ⊆ Ioo s1 s2) {z : ℂ}
    (hz : Real.exp s2 < ‖z - z0‖) : ann z0 h z = 0 := by
  have h0 : 0 < ‖z - z0‖ := (Real.exp_pos _).trans hz
  have : h (Real.log ‖z - z0‖) = 0 := by
    by_contra hne
    have h1 := (hs (show Real.log ‖z - z0‖ ∈ Function.support h from hne)).2
    rw [Real.log_lt_iff_lt_exp h0] at h1
    linarith
  simp [ann, this]

lemma ann_hasCompactSupport {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ} (hs : Function.support h ⊆ Ioo s1 s2) :
    HasCompactSupport (ann z0 h) := by
  refine HasCompactSupport.intro (isCompact_closedBall z0 (Real.exp s2)) fun z hz => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
  exact ann_eq_zero_far hs hz

lemma ann_contDiff {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hs : Function.support h ⊆ Ioo s1 s2) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ann z0 h) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ‖z - z0‖ < Real.exp s1
  · have : ann z0 h =ᶠ[𝓝 z] fun _ => 0 := by
      have ho : IsOpen {w : ℂ | ‖w - z0‖ < Real.exp s1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds hz] with w hw
      exact ann_eq_zero_near hs hw
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h0 : z - z0 ≠ 0 := by
      intro e
      rw [e, norm_zero] at hz
      exact hz (Real.exp_pos _)
    have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => ‖w - z0‖) z :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ h0
    have hn0 : ‖z - z0‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ContDiffAt.div (hh.contDiffAt.comp z (hn.log hn0))
      (contDiffAt_const.mul (hn.pow 2)) ?_
    have := Real.pi_pos
    positivity

/-- Polar coordinates about `z0`. -/
lemma integral_polar (z0 : ℂ) (g : ℂ → ℝ) :
    ∫ z, g z = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * g (circ z0 p.1 p.2) := by
  rw [← integral_add_left_eq_self g z0, ← Complex.integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
  show p.1 • g (z0 + Complex.polarCoord.symm p) = p.1 * g (circ z0 p.1 p.2)
  rw [Complex.polarCoord_symm_apply]
  rfl

/-- A function which is continuous and vanishes for large radius is integrable on the half strip. -/
lemma integrableOn_strip {G : ℝ × ℝ → ℝ} (hG : Continuous G) {R : ℝ} (hR : ∀ p : ℝ × ℝ, R < p.1 → G p = 0) :
    IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
  have h1 : IntegrableOn G (Icc 0 R ×ˢ Icc (-π) π) :=
    hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine h1.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
  obtain ⟨⟨h2, h3⟩, h4⟩ := hp
  refine hR p (lt_of_not_ge fun hle => h4 ?_)
  exact ⟨⟨le_of_lt h2, hle⟩, Ioo_subset_Icc_self h3⟩

lemma integral_strip {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G (Ioi (0 : ℝ) ×ˢ Ioo (-π) π)) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, G p = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, G (r, θ) := by
  rw [Measure.volume_eq_prod] at hG ⊢
  exact setIntegral_prod G hG

/-- The substitution `r = exp t`. -/
lemma integral_log_sq (h : ℝ → ℝ) : ∫ r in Ioi (0 : ℝ), h (Real.log r) ^ 2 / r = ∫ t, h t ^ 2 := by
  have e := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => h (Real.log r) ^ 2 / r)
  rw [image_univ, Real.range_exp, setIntegral_univ] at e
  rw [e]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, Real.log_exp, abs_of_pos (Real.exp_pos t)]
  field_simp

/-- The mass of the density. -/
lemma integral_ann {z0 : ℂ} {h : ℝ → ℝ} {s1 s2 : ℝ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hs : Function.support h ⊆ Ioo s1 s2) : ∫ z, ann z0 h z = ∫ t, h t := by
  have hπ := Real.pi_pos
  have hc : Continuous (ann z0 h) := (ann_contDiff hh hs).continuous
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * ann z0 h (circ z0 p.1 p.2)) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine integrableOn_strip (continuous_fst.mul (hc.comp (continuous_circ z0))) (R := max (Real.exp s2) 0)
      fun p hp => ?_
    have h0 : 0 ≤ p.1 := (le_max_right _ _).trans hp.le
    rw [ann_eq_zero_far hs (by rw [norm_circ_sub z0 h0]; exact (le_max_left _ _).trans_lt hp), mul_zero]
  have hin : ∀ r ∈ Ioi (0 : ℝ), (∫ θ in Ioo (-π) π, r * ann z0 h (circ z0 r θ)) = h (Real.log r) / r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have e : ∀ θ : ℝ, r * ann z0 h (circ z0 r θ) = h (Real.log r) / (2 * π * r) := by
      intro θ
      simp only [ann, norm_circ_sub z0 hr0.le]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => e θ, setIntegral_const, Real.volume_real_Ioo_of_le
      (by linarith), smul_eq_mul]
    field_simp
    ring
  rw [integral_polar z0, integral_strip hint, setIntegral_congr_fun measurableSet_Ioi hin]
  have e := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := Real.exp) (f' := Real.exp)
    MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => h (Real.log r) / r)
  rw [image_univ, Real.range_exp, setIntegral_univ] at e
  rw [e]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, Real.log_exp, abs_of_pos (Real.exp_pos t)]
  field_simp

/-- Cauchy-Schwarz for real functions. -/
lemma sq_integral_mul_le {μ : Measure ℝ} {a b : ℝ → ℝ} (ha : Integrable (fun x => a x ^ 2) μ)
    (hb : Integrable (fun x => b x ^ 2) μ) (hab : Integrable (fun x => a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have key : ∀ t : ℝ, 0 ≤ (∫ x, a x ^ 2 ∂μ) * (t * t) + (-2 * ∫ x, a x * b x ∂μ) * t + ∫ x, b x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (t * a x - b x) ^ 2) =
        fun x => (t * t * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => t * t * a x ^ 2) μ := ha.const_mul _
    have i2 : Integrable (fun x => 2 * t * (a x * b x)) μ := hab.const_mul _
    have i3 : Integrable (fun x => t * t * a x ^ 2 - 2 * t * (a x * b x)) μ := i1.sub i2
    rw [e, integral_add i3 hb, integral_sub i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith

/-- A function which vanishes somewhere on a circle is bounded on it by the integral of its gradient. -/
lemma abs_le_of_zero_on_circle (z0 : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 ≤ r) {θ0 : ℝ}
    (h0 : f (circ z0 r θ0) = 0) (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    |f (circ z0 r θ)| ≤ r * ∫ t in Ioo (-π) π, ‖fderiv ℝ f (circ z0 r t)‖ := by
  have hπ := Real.pi_pos
  have hper : Function.Periodic (fun t => circ z0 r t) (2 * π) := fun t => by
    simp only [circ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  obtain ⟨θ1, h1, e1⟩ := hper.exists_mem_Ico (by positivity : (0 : ℝ) < 2 * π) θ0 (-π)
  have h1' : θ1 ∈ Icc (-π) π := ⟨h1.1, by have := h1.2; linarith⟩
  have hz : f (circ z0 r θ1) = 0 := by rw [show circ z0 r θ1 = circ z0 r θ0 from e1.symm, h0]
  have hcont : Continuous fun t => ‖fderiv ℝ f (circ z0 r t)‖ :=
    ((hf.continuous_fderiv one_ne_zero).comp
      ((continuous_circ z0).comp (continuous_const.prodMk continuous_id))).norm
  have hd : ∀ t, HasDerivAt (fun t => f (circ z0 r t))
      (fderiv ℝ f (circ z0 r t) ((r : ℂ) * (-Real.sin t + Real.cos t * Complex.I))) t := fun t =>
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_circ z0 r t)
  have hcd : Continuous fun t =>
      fderiv ℝ f (circ z0 r t) ((r : ℂ) * (-Real.sin t + Real.cos t * Complex.I)) :=
    ((hf.continuous_fderiv one_ne_zero).comp
      ((continuous_circ z0).comp (continuous_const.prodMk continuous_id))).clm_apply (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ1) (b := θ) (fun t _ => hd t)
    (hcd.intervalIntegrable _ _)
  rw [hz, sub_zero] at hftc
  rw [← hftc, ← Real.norm_eq_abs]
  have hb : ∀ t, ‖fderiv ℝ f (circ z0 r t) ((r : ℂ) * (-Real.sin t + Real.cos t * Complex.I))‖ ≤
      r * ‖fderiv ℝ f (circ z0 r t)‖ := by
    intro t
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_of_nonneg hr, norm_tangent, mul_one, mul_comm]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hsub : uIoc θ1 θ ⊆ Icc (-π) π := uIoc_subset_uIcc.trans (uIcc_subset_Icc h1' hθ)
  refine (setIntegral_mono_on (hcd.norm.integrableOn_uIoc) ((hcont.integrableOn_uIoc).const_mul r)
    measurableSet_uIoc fun t _ => hb t).trans ?_
  rw [integral_const_mul, ← integral_Icc_eq_integral_Ioo]
  refine mul_le_mul_of_nonneg_left ?_ hr
  exact setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ => norm_nonneg _) hsub.eventuallyLE

/-- **The pairing with a function which vanishes on every circle seen by the density.** -/
theorem sq_pairing_le (z0 : ℂ) {h : ℝ → ℝ} {s1 s2 : ℝ} (hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hs : Function.support h ⊆ Ioo s1 s2) (hnn : ∀ t, 0 ≤ h t) {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f)
    (hzero : ∀ r ∈ Ioo (Real.exp s1) (Real.exp s2), ∃ θ, f (circ z0 r θ) = 0) :
    (∫ z, f z * ann z0 h z) ^ 2 ≤ 2 * π * (∫ t, h t ^ 2) * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
  have hπ := Real.pi_pos
  set D : ℂ → ℝ := fun z => ‖fderiv ℝ f z‖ with hD
  have hDc : Continuous D := (hf.continuous_fderiv one_ne_zero).norm
  have hDs : HasCompactSupport D := (hfc.fderiv (𝕜 := ℝ)).norm
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R < ‖z - z0‖ → D z = 0 ∧ f z = 0 := by
    have hk : IsCompact (tsupport D ∪ tsupport f) := hDs.isCompact.union hfc.isCompact
    obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall z0
    refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
    have hz' : z ∉ tsupport D ∪ tsupport f := fun hm => by
      have := hR hm
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      exact absurd ((le_max_left R 0).trans_lt hz) (not_lt.2 this)
    exact ⟨image_eq_zero_of_notMem_tsupport fun h => hz' (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h => hz' (Or.inr h)⟩
  set G : ℝ → ℝ := fun r => ∫ θ in Ioo (-π) π, D (circ z0 r θ) ^ 2 with hG
  have hG0 : ∀ r, 0 ≤ G r := fun r => integral_nonneg fun _ => sq_nonneg _
  have hGc : Continuous G := by
    have h1 : Continuous fun r => ∫ θ in Icc (-π) π, D (circ z0 r θ) ^ 2 :=
      continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun r θ => D (circ z0 r θ) ^ 2)
        (show Continuous (Function.uncurry fun r θ => D (circ z0 r θ) ^ 2) from
          (hDc.comp (continuous_circ z0)).pow 2) isCompact_Icc
    have e : G = fun r => ∫ θ in Icc (-π) π, D (circ z0 r θ) ^ 2 := by
      funext r
      exact integral_Icc_eq_integral_Ioo.symm
    rw [e]; exact h1
  have hGR : ∀ r, R < r → G r = 0 := by
    intro r hr
    have e : ∀ θ : ℝ, D (circ z0 r θ) ^ 2 = 0 := by
      intro θ
      rw [(hR _ (by rw [norm_circ_sub z0 (hR0.trans hr.le)]; exact hr)).1]; ring
    simp only [hG, e, integral_zero]
  -- the energy in polar coordinates
  have hDint : IntegrableOn (fun p : ℝ × ℝ => p.1 * D (circ z0 p.1 p.2) ^ 2) (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine integrableOn_strip (continuous_fst.mul ((hDc.comp (continuous_circ z0)).pow 2)) (R := R) fun p hp => ?_
    rw [(hR _ (by rw [norm_circ_sub z0 (hR0.trans hp.le)]; exact hp)).1]; ring
  have hE : ∫ z, D z ^ 2 = ∫ r in Ioi (0 : ℝ), r * G r := by
    rw [integral_polar z0, integral_strip hDint]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    exact integral_const_mul _ _
  -- the functions of the radius
  have hsupp : ∀ r, 0 < r → h (Real.log r) ≠ 0 → r ∈ Ioo (Real.exp s1) (Real.exp s2) := by
    intro r hr hne
    have h1 := hs (show Real.log r ∈ Function.support h from hne)
    exact ⟨(Real.lt_log_iff_exp_lt hr).1 h1.1, (Real.log_lt_iff_lt_exp hr).1 h1.2⟩
  have hhlog : ContinuousOn (fun r => h (Real.log r)) (Ioi (0 : ℝ)) :=
    hh.continuous.comp_continuousOn (Real.continuousOn_log.mono fun r hr => ne_of_gt hr)
  set u : ℝ → ℝ := fun r => h (Real.log r) / Real.sqrt r with hu
  set v : ℝ → ℝ := fun r => Real.sqrt (r * G r) with hv
  have huv : ∀ r ∈ Ioi (0 : ℝ), u r * v r = h (Real.log r) * Real.sqrt (G r) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
    simp only [hu, hv, Real.sqrt_mul hr0.le]
    field_simp
  have hu2 : ∀ r ∈ Ioi (0 : ℝ), u r ^ 2 = h (Real.log r) ^ 2 / r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    simp only [hu, div_pow, Real.sq_sqrt hr0.le]
  have hv2 : ∀ r ∈ Ioi (0 : ℝ), v r ^ 2 = r * G r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    simp only [hv, Real.sq_sqrt (mul_nonneg hr0.le (hG0 r))]
  have hIoi : ∀ (g : ℝ → ℝ), ContinuousOn g (Ioi (0 : ℝ)) →
      (∀ r, 0 < r → g r ≠ 0 → r ∈ Ioo (Real.exp s1) (Real.exp s2)) → IntegrableOn g (Ioi (0 : ℝ)) := by
    intro g hg hgs
    have h1 : IntegrableOn g (Icc (Real.exp s1) (Real.exp s2)) :=
      (hg.mono fun r hr => (Real.exp_pos s1).trans_le hr.1).integrableOn_compact isCompact_Icc
    refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
    by_contra hne
    exact hr.2 (Ioo_subset_Icc_self (hgs r hr.1 hne))
  have i1 : IntegrableOn (fun r => h (Real.log r) ^ 2 / r) (Ioi (0 : ℝ)) := by
    refine hIoi _ ((hhlog.pow 2).div continuousOn_id fun r hr => ne_of_gt hr) fun r hr hne => hsupp r hr ?_
    intro e; exact hne (by rw [e]; ring)
  have i3 : IntegrableOn (fun r => h (Real.log r) * Real.sqrt (G r)) (Ioi (0 : ℝ)) := by
    refine hIoi _ (hhlog.mul (Real.continuous_sqrt.comp hGc).continuousOn) fun r hr hne => hsupp r hr ?_
    intro e; exact hne (by rw [e, zero_mul])
  have i2 : IntegrableOn (fun r => r * G r) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun r => r * G r) (Icc 0 R) :=
      (continuous_id.mul hGc).continuousOn.integrableOn_compact isCompact_Icc
    refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
    have : R < r := lt_of_not_ge fun hle => hr.2 ⟨le_of_lt hr.1, hle⟩
    rw [hGR r this, mul_zero]
  have hcs := sq_integral_mul_le (μ := volume.restrict (Ioi (0 : ℝ))) (a := u) (b := v)
    (i1.congr_fun (fun r hr => (hu2 r hr).symm) measurableSet_Ioi)
    (i2.congr_fun (fun r hr => (hv2 r hr).symm) measurableSet_Ioi)
    (i3.congr_fun (fun r hr => (huv r hr).symm) measurableSet_Ioi)
  rw [setIntegral_congr_fun measurableSet_Ioi huv, setIntegral_congr_fun measurableSet_Ioi hu2,
    setIntegral_congr_fun measurableSet_Ioi hv2, integral_log_sq, ← hE] at hcs
  -- the pairing
  have hfa : Continuous fun z => f z * ann z0 h z := hf.continuous.mul (ann_contDiff hh hs).continuous
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 * (f (circ z0 p.1 p.2) * ann z0 h (circ z0 p.1 p.2)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := by
    refine integrableOn_strip (continuous_fst.mul (hfa.comp (continuous_circ z0))) (R := R) fun p hp => ?_
    rw [(hR _ (by rw [norm_circ_sub z0 (hR0.trans hp.le)]; exact hp)).2]; ring
  have hin : ∀ r ∈ Ioi (0 : ℝ),
      |∫ θ in Ioo (-π) π, r * (f (circ z0 r θ) * ann z0 h (circ z0 r θ))| ≤
        Real.sqrt (2 * π) * (h (Real.log r) * Real.sqrt (G r)) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have e : ∀ θ : ℝ, r * (f (circ z0 r θ) * ann z0 h (circ z0 r θ)) =
        h (Real.log r) / (2 * π * r) * f (circ z0 r θ) := by
      intro θ
      simp only [ann, norm_circ_sub z0 hr0.le]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => e θ, integral_const_mul]
    by_cases h0 : h (Real.log r) = 0
    · rw [h0]; simp
    obtain ⟨θ0, hθ0⟩ := hzero r (hsupp r hr0 h0)
    set J := ∫ t in Ioo (-π) π, D (circ z0 r t) with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
    have hDr : Continuous fun t => D (circ z0 r t) :=
      hDc.comp ((continuous_circ z0).comp (continuous_const.prodMk continuous_id))
    have hJG : J ≤ Real.sqrt (2 * π * G r) := by
      refine Real.le_sqrt_of_sq_le ?_
      have i4 : IntegrableOn (fun _ : ℝ => (1 : ℝ) ^ 2) (Ioo (-π) π) := integrableOn_const (by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have i5 : IntegrableOn (fun t => D (circ z0 r t) ^ 2) (Ioo (-π) π) :=
        (hDr.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have i6 : IntegrableOn (fun t => 1 * D (circ z0 r t)) (Ioo (-π) π) :=
        (continuous_const.mul hDr).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have h1 := sq_integral_mul_le (μ := volume.restrict (Ioo (-π) π)) (a := fun _ => 1)
        (b := fun t => D (circ z0 r t)) i4 i5 i6
      simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one] at h1
      rwa [Real.volume_real_Ioo_of_le (by linarith), show π - -π = 2 * π by ring] at h1
    have hF : |∫ θ in Ioo (-π) π, f (circ z0 r θ)| ≤ r * J * (2 * π) := by
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (-π) π)
        (f := fun θ => f (circ z0 r θ)) (C := r * J) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (fun θ hθ => by
          rw [Real.norm_eq_abs]
          exact abs_le_of_zero_on_circle z0 hf hr0.le hθ0 θ (Ioo_subset_Icc_self hθ))
      rwa [Real.norm_eq_abs, Real.volume_real_Ioo_of_le (by linarith), show π - -π = 2 * π by ring] at h1
    have hc0 : 0 ≤ h (Real.log r) / (2 * π * r) := div_nonneg (hnn _) (by positivity)
    rw [abs_mul, abs_of_nonneg hc0]
    refine (mul_le_mul_of_nonneg_left hF hc0).trans ?_
    have e2 : h (Real.log r) / (2 * π * r) * (r * J * (2 * π)) = h (Real.log r) * J := by
      field_simp
    rw [e2]
    calc h (Real.log r) * J ≤ h (Real.log r) * Real.sqrt (2 * π * G r) :=
          mul_le_mul_of_nonneg_left hJG (hnn _)
      _ = Real.sqrt (2 * π) * (h (Real.log r) * Real.sqrt (G r)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
  have hpair : |∫ z, f z * ann z0 h z| ≤
      Real.sqrt (2 * π) * ∫ r in Ioi (0 : ℝ), h (Real.log r) * Real.sqrt (G r) := by
    rw [integral_polar z0, integral_strip hint, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i3.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs]
    exact hin r hr
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hpair 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_left hcs (show (0 : ℝ) ≤ 2 * π by positivity)).trans_eq ?_
  simp only [hD]
  ring

/-- A smooth density on the line, spread over an interval of length `L`, with mass one and small square mass. -/
theorem exists_spread : ∃ C : ℝ, 0 < C ∧ ∀ (s L : ℝ), 0 < L → ∃ h : ℝ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ Function.support h ⊆ Ioo s (s + L) ∧ (∀ t, 0 ≤ h t) ∧
      (∫ t, h t) = 1 ∧ (∫ t, h t ^ 2) ≤ C / L := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ : ℝ → ℝ := b.normed volume with hψ
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := b.contDiff_normed
  have hψsupp : Function.support ψ = Ioo (0 : ℝ) 1 := by
    rw [hψ, b.support_normed_eq, Real.ball_eq_Ioo]
    norm_num [b]
  have hψc : HasCompactSupport (fun t => ψ t ^ 2) :=
    b.hasCompactSupport_normed.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hψ2 : Integrable (fun t => ψ t ^ 2) :=
    (hψs.continuous.pow 2).integrable_of_hasCompactSupport hψc
  refine ⟨(∫ t, ψ t ^ 2) + 1, ?_, fun s L hL => ?_⟩
  · have : 0 ≤ ∫ t, ψ t ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  refine ⟨fun t => ψ ((t - s) / L) / L, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hψs.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
  · intro t ht
    have h1 : ψ ((t - s) / L) ≠ 0 := fun e => ht (by simp [e])
    have h2 : (t - s) / L ∈ Ioo (0 : ℝ) 1 := hψsupp ▸ h1
    obtain ⟨h3, h4⟩ := h2
    rw [div_pos_iff_of_pos_right hL] at h3
    rw [div_lt_one hL] at h4
    exact ⟨by linarith, by linarith⟩
  · exact fun t => div_nonneg (b.nonneg_normed _) hL.le
  · have e : ∫ t, ψ ((t - s) / L) = L := by
      rw [integral_sub_right_eq_self (fun t => ψ (t / L)) s, Measure.integral_comp_div, abs_of_pos hL,
        hψ, b.integral_normed, smul_eq_mul, mul_one]
    rw [integral_div, e, div_self hL.ne']
  · have e : ∫ t, ψ ((t - s) / L) ^ 2 = L * ∫ t, ψ t ^ 2 := by
      rw [integral_sub_right_eq_self (fun t => ψ (t / L) ^ 2) s,
        Measure.integral_comp_div (fun t => ψ t ^ 2), abs_of_pos hL, smul_eq_mul]
    have e2 : (fun t => (ψ ((t - s) / L) / L) ^ 2) = fun t => ψ ((t - s) / L) ^ 2 / L ^ 2 := by
      funext t; rw [div_pow]
    rw [e2, integral_div, e]
    have e3 : L * (∫ t, ψ t ^ 2) / L ^ 2 = (∫ t, ψ t ^ 2) / L := by
      field_simp
    rw [e3]
    exact div_le_div_of_nonneg_right (by linarith) hL.le

end IGBlueprint.PrintedIV.LiftBump
