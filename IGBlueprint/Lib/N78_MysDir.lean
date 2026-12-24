import IGBlueprint.Lib.N78_MliVar
import IGBlueprint.Lib.N21_3Punct
import IGBlueprint.Lib.N43_5FinNea

/-!
# Node 78.1, `RepStep`, first part: two bounds for the variance of a round bump

* `gc_upper`: if the complement of the open set `V` meets every small circle around `p`, the variances in `V` of the bumps at `p` are bounded by an absolute constant.
  (On a circle which holds a zero of `f` the values of `f` are at most the integral of its gradient over the circle.)
* `gc_lower`: in the half plane the variances of the bumps at `p` tend to infinity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal Real NNReal
open QuantumZipper (isOpen_H zeroSpace)
open IGBlueprint.Lib.N42_1Fin (gc cov_nonneg)
open IGBlueprint.Lib.N29_7.Growth (bump tsupport_bump bump_apply bump_nonneg bump_zero_of exists_base_le integral_bump)
open IGBlueprint.Lib.N78_Mli (bt)
open InteractingSLE.LocalSets (energyC ofReal_zeroGFFTestCov_eq_iSup)

namespace IGBlueprint.Lib.N78_Mys

open IGBlueprint

/-! ### Values on a circle with a zero -/

/-- On a circle with a zero of `f` the values are at most the integral of the gradient. -/
theorem circ_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {p y : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hy : ‖y - p‖ = ρ) (h0 : f y = 0) (θ : ℝ) :
    |f (circleMap p ρ θ)| ≤ ∫ t in (-π)..π, ρ * ‖fderiv ℝ f (circleMap p ρ t)‖ := by
  have hpi := Real.pi_pos
  obtain ⟨t₀, ht₀⟩ : ∃ t, circleMap p ρ t = y := by
    have : y ∈ sphere p |ρ| := by rw [mem_sphere, dist_eq_norm, hy, abs_of_pos hρ]
    rwa [← range_circleMap] at this
  set g : ℝ → ℝ := fun t => ρ * ‖fderiv ℝ f (circleMap p ρ t)‖ with hg
  have hcm : Continuous (circleMap p ρ) := continuous_circleMap p ρ
  have hdc : Continuous fun t => fderiv ℝ f (circleMap p ρ t) := (hf.continuous_fderiv one_ne_zero).comp hcm
  have hgc : Continuous g := continuous_const.mul hdc.norm
  have hgn : ∀ t, 0 ≤ g t := fun t => mul_nonneg hρ.le (norm_nonneg _)
  have hgp : Periodic g (2 * π) := fun t => by simp only [hg]; rw [periodic_circleMap p ρ t]
  have hd : ∀ t, HasDerivAt (fun t => f (circleMap p ρ t)) (fderiv ℝ f (circleMap p ρ t) (circleMap 0 ρ t * Complex.I)) t := fun t =>
    ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hasDerivAt_circleMap p ρ t)
  have hb : ∀ t, ‖fderiv ℝ f (circleMap p ρ t) (circleMap 0 ρ t * Complex.I)‖ ≤ g t := fun t => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ, mul_comm]
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ : ∃ s ∈ Ico t₀ (t₀ + 2 * π), circleMap p ρ θ = circleMap p ρ s := by
    obtain ⟨s, h1, h2⟩ := (periodic_circleMap p ρ).exists_mem_Ico Real.two_pi_pos θ t₀
    exact ⟨s, h1, h2⟩
  have hdc' : Continuous fun t => fderiv ℝ f (circleMap p ρ t) (circleMap 0 ρ t * Complex.I) :=
    hdc.clm_apply ((continuous_circleMap 0 ρ).mul continuous_const)
  have h1 : f (circleMap p ρ s) = ∫ t in t₀..s, fderiv ℝ f (circleMap p ρ t) (circleMap 0 ρ t * Complex.I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hdc'.intervalIntegrable _ _), ht₀, h0, sub_zero]
  rw [hs, h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hs1 (Eventually.of_forall fun t _ => hb t) (hgc.intervalIntegrable _ _)).trans ?_
  have h2 : ∫ t in t₀..s, g t ≤ ∫ t in t₀..(t₀ + 2 * π), g t :=
    intervalIntegral.integral_mono_interval le_rfl hs1 hs2.le (Eventually.of_forall hgn) (hgc.intervalIntegrable _ _)
  refine h2.trans (le_of_eq ?_)
  have := hgp.intervalIntegral_add_eq t₀ (-π)
  rwa [show -π + 2 * π = π by ring] at this

/-- Polar coordinates in a ball. -/
theorem polar_ball {G : ℂ → ℝ≥0∞} (hG : Measurable G) (p : ℂ) (R : ℝ) :
    ∫⁻ z in ball p R, G z = ∫⁻ ρ in Ioo 0 R, ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, G (circleMap p ρ θ) := by
  have e1 : ∫⁻ z in ball p R, G z = ∫⁻ z, (ball (0 : ℂ) R).indicator (fun z => G (p + z)) z := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ p]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem hz, indicator_of_mem (by simpa using hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (by simpa using hz)]
  have hcm : Measurable fun x : ℝ × ℝ => circleMap p x.1 x.2 := by unfold circleMap; fun_prop
  have hG2 : Measurable fun x : ℝ × ℝ => G (circleMap p x.1 x.2) := hG.comp hcm
  have hT : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, hT]
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  have e2 : ∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal x.1 • (ball (0 : ℂ) R).indicator (fun z => G (p + z)) (Complex.polarCoord.symm x) =
      ∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (Ioo 0 R).indicator (fun ρ => ENNReal.ofReal ρ) x.1 * G (circleMap p x.1 x.2) := by
    refine setLIntegral_congr_fun hm fun x hx => ?_
    have hx1 : 0 < x.1 := hx.1
    have e3 : Complex.polarCoord.symm x = circleMap 0 x.1 x.2 := by
      rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have e4 : p + circleMap 0 x.1 x.2 = circleMap p x.1 x.2 := by simp [circleMap]
    have e5 : circleMap 0 x.1 x.2 ∈ ball (0 : ℂ) R ↔ x.1 ∈ Ioo 0 R := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hx1]; exact ⟨fun h => ⟨hx1, h⟩, fun h => h.2⟩
    simp only [e3, smul_eq_mul]
    by_cases h : x.1 ∈ Ioo 0 R
    · rw [indicator_of_mem (e5.2 h), indicator_of_mem h, e4]
    · rw [indicator_of_notMem (mt e5.1 h), indicator_of_notMem h, mul_zero, zero_mul]
  have hi : Measurable ((Ioo 0 R).indicator fun ρ => ENNReal.ofReal ρ) := ENNReal.measurable_ofReal.indicator measurableSet_Ioo
  rw [e2, Measure.volume_eq_prod, setLIntegral_prod _ (show AEMeasurable (fun x : ℝ × ℝ => (Ioo 0 R).indicator (fun ρ => ENNReal.ofReal ρ) x.1 * G (circleMap p x.1 x.2)) _ from
      ((hi.comp measurable_fst).mul hG2).aemeasurable)]
  have e6 : ∀ ρ : ℝ, ∫⁻ θ in Ioo (-π) π, (Ioo 0 R).indicator (fun ρ => ENNReal.ofReal ρ) ρ * G (circleMap p ρ θ) =
      (Ioo 0 R).indicator (fun ρ => ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, G (circleMap p ρ θ)) ρ := fun ρ => by
    rw [lintegral_const_mul _ (show Measurable fun θ => G (circleMap p ρ θ) from hG.comp (continuous_circleMap p ρ).measurable)]
    by_cases h : ρ ∈ Ioo 0 R
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp only [e6]
  rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self]

/-- **A function with a zero on every circle**: its mass in the ball is at most the radius times the mass of the gradient. -/
theorem ball_mass {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {p : ℂ} {R : ℝ} (h0 : ∀ ρ ∈ Ioo 0 R, ∃ y, ‖y - p‖ = ρ ∧ f y = 0) :
    ∫⁻ z in ball p R, ‖f z‖ₑ ≤ ENNReal.ofReal (2 * π * R) * ∫⁻ z in ball p R, ‖fderiv ℝ f z‖ₑ := by
  have hpi := Real.pi_pos
  have hdc : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  rw [polar_ball hf.continuous.measurable.enorm, polar_ball hdc.measurable.enorm]
  have hvol : volume (Ioo (-π) π) = ENNReal.ofReal (2 * π) := by rw [Real.volume_Ioo]; congr 1; ring
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ => ?_
  obtain ⟨y, hy, hy0⟩ := h0 ρ hρ
  have hcm : Continuous fun t => fderiv ℝ f (circleMap p ρ t) := hdc.comp (continuous_circleMap p ρ)
  have h1 : ∀ θ, ‖f (circleMap p ρ θ)‖ₑ ≤ ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, ‖fderiv ℝ f (circleMap p ρ t)‖ₑ := fun θ => by
    have h2 := circ_le hf hρ.1 hy hy0 θ
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h2
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hρ.1.le, ofReal_integral_norm_eq_lintegral_enorm]
    exact (hcm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  calc ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, ‖f (circleMap p ρ θ)‖ₑ
      ≤ ENNReal.ofReal ρ * ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, ‖fderiv ℝ f (circleMap p ρ t)‖ₑ :=
        mul_le_mul_right (lintegral_mono fun θ => h1 θ) _
    _ = ENNReal.ofReal (2 * π) * ENNReal.ofReal ρ * (ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, ‖fderiv ℝ f (circleMap p ρ t)‖ₑ) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hvol]; ring
    _ ≤ ENNReal.ofReal (2 * π * R) * (ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, ‖fderiv ℝ f (circleMap p ρ t)‖ₑ) := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρ.2.le (by positivity))

/-! ### The two bounds -/

/-- **The variance of a bump is bounded when the removed set meets every small circle around its centre.** -/
theorem gc_upper : ∃ C : ℝ, 0 < C ∧ ∀ {V : Set ℂ}, IsOpen V → V ⊆ H → ∀ {p : ℂ} {ε : ℝ} (hε : 0 < ε) (h : closedBall p ε ⊆ H),
    (∀ ρ ∈ Ioo 0 ε, ∃ y ∉ V, ‖y - p‖ = ρ) → gc V (bt ε p hε h) (bt ε p hε h) ≤ C := by
  obtain ⟨M, hM, hb⟩ := exists_base_le
  have hpi := Real.pi_pos
  refine ⟨8 * π ^ 4 * M ^ 2, by positivity, fun {V} hV hVH {p ε} hε h hc => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  show ENNReal.ofReal (QuantumZipper.zeroGFFTestCov V _ _) ≤ _
  rw [ofReal_zeroGFFTestCov_eq_iSup hV hVH]
  refine iSup₂_le fun f ⟨hf, hE⟩ => ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 ?_)
  have hf1 : ContDiff ℝ 1 f := N78_Mli.zs1 hf
  have hdc : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hds : HasCompactSupport (fderiv ℝ f) := hf.2.1.fderiv ℝ
  have hi2 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := (hdc.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hds.isCompact fun x hx => by
      show ‖fderiv ℝ f x‖ ^ 2 = 0
      rw [image_eq_zero_of_notMem_tsupport hx]; simp)
  have hi1 : Integrable fun z => ‖fderiv ℝ f z‖ := (hdc.integrable_of_hasCompactSupport hds).norm
  have hif : Integrable f := hf1.continuous.integrable_of_hasCompactSupport hf.2.1
  -- the mass of `f` in the ball
  have h1 := ball_mass hf1 (p := p) (R := ε) fun ρ hρ => by
    obtain ⟨y, hy, hy'⟩ := hc ρ hρ
    exact ⟨y, hy', image_eq_zero_of_notMem_tsupport fun h' => hy (hf.2.2 h')⟩
  have h2 : ∫ z in ball p ε, ‖f z‖ ≤ 2 * π * ε * ∫ z in ball p ε, ‖fderiv ℝ f z‖ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hif.integrableOn, ← ofReal_integral_norm_eq_lintegral_enorm
      (hdc.integrable_of_hasCompactSupport hds).integrableOn, ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))).1 h1
  have h3 : (∫ z in ball p ε, ‖fderiv ℝ f z‖) ^ 2 ≤ π * ε ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    have h4 := N43_5Fin.sq_setIntegral_le (E := ball p ε) measure_ball_lt_top.ne hi1.integrableOn hi2.integrableOn
    have h5 : volume.real (ball p ε) = π * ε ^ 2 := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hε.le]
      simp [mul_comm]
    refine h4.trans ?_
    rw [h5]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi2 (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
  -- the pairing
  have h6 : |∫ z, bump ε p z * f z| ≤ (ε ^ 2)⁻¹ * M * ∫ z in ball p ε, ‖f z‖ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball p ε) fun z hz => by
      rw [bump_zero_of hε (by rw [← dist_eq_norm]; exact not_lt.1 hz), zero_mul], ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hif.norm.integrableOn.const_mul _) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (bump_nonneg hε p z), bump_apply hε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) (by positivity)) (norm_nonneg _)
  set J := ∫ z in ball p ε, ‖fderiv ℝ f z‖ with hJ
  have h7 : |∫ z, bump ε p z * f z| ≤ (ε ^ 2)⁻¹ * M * (2 * π * ε * J) := h6.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  show (∫ z, bump ε p z * f z) ^ 2 ≤ _
  rw [← sq_abs]
  calc |∫ z, bump ε p z * f z| ^ 2 ≤ ((ε ^ 2)⁻¹ * M * (2 * π * ε * J)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h7 2
    _ = ((ε ^ 2)⁻¹ * M * (2 * π * ε)) ^ 2 * J ^ 2 := by ring
    _ ≤ ((ε ^ 2)⁻¹ * M * (2 * π * ε)) ^ 2 * (π * ε ^ 2 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = 8 * π ^ 4 * M ^ 2 * energyC f := by unfold energyC; field_simp; ring

/-- **In the half plane the variances of the bumps at a point are at least logarithmic.** -/
theorem gc_lower {p : ℂ} {R ε : ℝ} (hε : 0 < ε) (h2 : 2 * ε < R) (hR : closedBall p R ⊆ H) (h : closedBall p ε ⊆ H) :
    Real.log (R / (2 * ε)) / QuantumZipper.K3.logCutoffConst ^ 2 ≤ gc H (bt ε p hε h) (bt ε p hε h) := by
  have hpi := Real.pi_pos
  have hc0 : 0 < QuantumZipper.K3.logCutoffConst := by unfold QuantumZipper.K3.logCutoffConst; norm_num
  have hlog : 0 < Real.log (R / (2 * ε)) := Real.log_pos (by rw [one_lt_div (by positivity)]; exact h2)
  set χ := QuantumZipper.K3.logCutoff p ε R with hχ
  have hχd := N21_3.contDiff_logCutoff p hε h2
  set f : ℂ → ℝ := fun z => 1 - χ z with hf
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := contDiff_const.sub hχd
  have hts : tsupport f ⊆ closedBall p R := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    by_contra hx'
    rw [mem_closedBall, dist_eq_norm, not_le] at hx'
    exact hx (by simp only [hf, hχ]; rw [QuantumZipper.K3.bubbleCutoff_logCutoff_eq_one p hε h2 hx'.le, sub_self])
  have hfz : f ∈ zeroSpace H := ⟨hfd, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p R) ((subset_tsupport f).trans hts), hts.trans hR⟩
  have hder : ∀ z, ‖fderiv ℝ f z‖ = ‖fderiv ℝ χ z‖ := fun z => by
    simp only [hf]; rw [fderiv_const_sub, norm_neg]
  have hE : energyC f ≤ QuantumZipper.K3.logCutoffConst ^ 2 / Real.log (R / (2 * ε)) := by
    have h3 := N21_3.integral_norm_fderiv_logCutoff_sq_le p hε h2
    unfold energyC
    simp only [hder]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hE0 : 0 < energyC f := by
    have hn : 0 ≤ energyC f := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    refine lt_of_le_of_ne hn fun h0 => ?_
    have hdc : Continuous (fderiv ℝ f) := hfd.continuous_fderiv (by simp)
    have hi2 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := (hdc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hfz.2.1.fderiv ℝ).isCompact fun x hx => by
      show ‖fderiv ℝ f x‖ ^ 2 = 0
      rw [image_eq_zero_of_notMem_tsupport hx]; simp)
    have h1 : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 0 := by
      unfold energyC at h0
      exact (mul_eq_zero.1 h0.symm).resolve_left (by positivity)
    have h4 := (hdc.norm.pow 2).ae_eq_iff_eq volume continuous_zero |>.1 ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi2).1 h1)
    have h5 : ∀ z, fderiv ℝ f z = 0 := fun z => by
      have := congrFun h4 z
      simpa using this
    have h6 := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hfd.differentiable (by simp)) h5 p (p + R)
    have hR0 : 0 < R := by linarith
    simp only [hf, hχ] at h6
    rw [QuantumZipper.K3.bubbleCutoff_logCutoff_eq_zero p hε h2 (by simp; positivity),
      QuantumZipper.K3.bubbleCutoff_logCutoff_eq_one p hε h2 (by simp [abs_of_pos hR0])] at h6
    norm_num at h6
  have hpair : ∫ z, bump ε p z * f z = 1 := by
    rw [← integral_bump hε p]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show bump ε p z * f z = bump ε p z
    by_cases hz : ε ≤ ‖z - p‖
    · rw [bump_zero_of hε hz, zero_mul]
    · simp only [hf, hχ]
      rw [QuantumZipper.K3.bubbleCutoff_logCutoff_eq_zero p hε h2 (by linarith [not_le.1 hz]), sub_zero, mul_one]
  have h7 : ENNReal.ofReal ((∫ z, bump ε p z * f z) ^ 2 / energyC f) ≤ ENNReal.ofReal (gc H (bt ε p hε h) (bt ε p hε h)) := by
    refine le_of_le_of_eq ?_ (ofReal_zeroGFFTestCov_eq_iSup (φ := bt ε p hε h) isOpen_H subset_rfl).symm
    exact le_iSup₂ (f := fun f (_ : f ∈ {f | f ∈ zeroSpace H ∧ 0 < energyC f}) => ENNReal.ofReal ((∫ z, (bt ε p hε h) z * f z) ^ 2 / energyC f)) f ⟨hfz, hE0⟩
  have h0 : 0 ≤ gc H (bt ε p hε h) (bt ε p hε h) := cov_nonneg isOpen_H subset_rfl _
  rw [ENNReal.ofReal_le_ofReal_iff h0, hpair, one_pow] at h7
  refine le_trans ?_ h7
  rw [← one_div_div]
  exact one_div_le_one_div_of_le hE0 hE

end IGBlueprint.Lib.N78_Mys
