import IGBlueprint.Lib.N26_2L
import LQGMetric.Field.ZeroBoundaryVar

/-!
# Node 26.2, the variance of bumps (V)

For `f` smooth with compact support write `A(c, s) = ∫ f(c + s w) e(1 − |w|²) dw`. The fundamental
theorem of calculus along the scale, the inequality `u ≤ 1/(2k) + k u²/2` and Tonelli give
`(A(y, δ₀) − A(y, δ))² ≤ 2 M e(1) log(δ₀/δ) ∫ |∇f|²`; along a translation,
`(A(c + v, s) − A(c, s))² ≤ M e(1) |v|² s⁻² ∫ |∇f|²`. The variational formula of the variance
(`LQGMetric.ofReal_zeroGFFTestCov_self`) then gives the logarithmic bound (V) on any Greenian
domain, the scale `δ₀` term being controlled on a finite cover.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)
open LQGMetric.GM (radProf contDiff_radProf radProf_eq_zero radProf_nonneg radProf_le)
open QuantumZipper (zeroGFFTestCov zeroSpace dirichletEnergyOn)

/-! ### The unit bump -/

theorem radProf_one_eq_zero {w : ℂ} (hw : w ∉ closedBall (0 : ℂ) 1) : radProf 1 w = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hw
  exact radProf_eq_zero zero_le_one hw.le

theorem hasCompactSupport_radProf_one : HasCompactSupport (radProf 1) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun _ hw => radProf_one_eq_zero hw

theorem radProf_one_le (w : ℂ) : radProf 1 w ≤ expNegInvGlue 1 := by
  simpa using radProf_le 1 w

theorem integrable_mul_radProf {g : ℂ → ℝ} (hg : Continuous g) :
    Integrable (fun w => g w * radProf 1 w) :=
  (hg.mul (contDiff_radProf 1).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_radProf_one.mul_left (f := g))

theorem integrable_radProf_one : Integrable (radProf 1) :=
  (contDiff_radProf 1).continuous.integrable_of_hasCompactSupport hasCompactSupport_radProf_one

theorem integral_radProf_one : ∫ w, radProf 1 w = bumpMass := rfl

/-- Integrability on `(a, b] × ℂ` of a function continuous on `[a, b] × K`, vanishing off `K`. -/
theorem integrable_prod_Ioc {F : ℝ × ℂ → ℝ} {a b : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hF : ContinuousOn F (Icc a b ×ˢ K)) (hFK : ∀ t ∈ Icc a b, ∀ w ∉ K, F (t, w) = 0) :
    Integrable F ((volume.restrict (Ioc a b)).prod volume) := by
  have e : (volume.restrict (Ioc a b)).prod (volume : Measure ℂ) =
      (volume.prod volume).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  have h1 : IntegrableOn F (Icc a b ×ˢ K) (volume.prod volume) :=
    hF.integrableOn_compact (isCompact_Icc.prod hK)
  refine (h1.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)).of_forall_sdiff_eq_zero
    (measurableSet_Ioc.prod MeasurableSet.univ) fun p hp => ?_
  exact hFK p.1 (Ioc_subset_Icc_self hp.1.1) p.2 fun hw => hp.2 ⟨hp.1.1, hw⟩

/-- **Fundamental theorem of calculus for bump averages** along `t ↦ α w + t β w`. -/
theorem bump_diff {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {α β : ℂ → ℂ} (hα : Continuous α)
    (hβ : Continuous β) {a b : ℝ} (hab : a ≤ b) :
    (∫ w, f (α w + b • β w) * radProf 1 w) - ∫ w, f (α w + a • β w) * radProf 1 w =
      ∫ t in Ioc a b, ∫ w, fderiv ℝ f (α w + t • β w) (β w) * radProf 1 w := by
  have hfc : Continuous f := hf.continuous
  have hdf : Continuous fun z => fderiv ℝ f z := hf.continuous_fderiv one_ne_zero
  have hpath : ∀ s : ℝ, Continuous fun w => α w + s • β w := fun s => hα.add (hβ.const_smul s)
  have i1 : Integrable fun w => f (α w + b • β w) * radProf 1 w :=
    integrable_mul_radProf (g := fun w => f (α w + b • β w)) (hfc.comp (hpath b))
  have i2 : Integrable fun w => f (α w + a • β w) * radProf 1 w :=
    integrable_mul_radProf (g := fun w => f (α w + a • β w)) (hfc.comp (hpath a))
  refine (integral_sub i1 i2).symm.trans ?_
  have h1 : Continuous fun p : ℝ × ℂ => α p.2 + p.1 • β p.2 :=
    (hα.comp continuous_snd).add (continuous_fst.smul (hβ.comp continuous_snd))
  have hG : Continuous fun p : ℝ × ℂ =>
      fderiv ℝ f (α p.2 + p.1 • β p.2) (β p.2) * radProf 1 p.2 :=
    ((hdf.comp h1).clm_apply (hβ.comp continuous_snd)).mul
      ((contDiff_radProf 1).continuous.comp continuous_snd)
  have hint : Integrable (fun p : ℝ × ℂ =>
      fderiv ℝ f (α p.2 + p.1 • β p.2) (β p.2) * radProf 1 p.2)
      ((volume.restrict (Ioc a b)).prod volume) :=
    integrable_prod_Ioc (isCompact_closedBall (0 : ℂ) 1) hG.continuousOn fun t _ w hw => by
      simp only [radProf_one_eq_zero hw, mul_zero]
  rw [integral_integral_swap (f := fun t w => fderiv ℝ f (α w + t • β w) (β w) * radProf 1 w)
    hint]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hab, ← sub_mul]
  congr 1
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => f (α w + t • β w)) (f' := fun t => fderiv ℝ f (α w + t • β w) (β w))
    (fun t _ => ?_) ?_).symm
  · have h2 : HasDerivAt (fun t : ℝ => α w + t • β w) (β w) t := by
      simpa using ((hasDerivAt_id t).smul_const (β w)).const_add (α w)
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h2
  · exact Continuous.intervalIntegrable
      ((hdf.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const) _ _

/-- Change of variables `z = c + s w` in the plane. -/
theorem integral_comp_affine (G : ℂ → ℝ) (c : ℂ) {s : ℝ} (hs : 0 < s) :
    ∫ w, G (c + s • w) = (s ^ 2)⁻¹ * ∫ z, G z := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun v => G (c + v)) s (hR := hs.le)
  rw [Complex.finrank_real_complex, smul_eq_mul] at h
  rw [h, integral_add_left_eq_self G c]

theorem integral_mul_bumpFun (f : ℂ → ℝ) (y : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, f z * bumpFun y δ z = δ ^ 2 * ∫ w, f (y + δ • w) * radProf 1 w := by
  have h := integral_comp_affine (fun z => f z * bumpFun y δ z) y hδ
  have e : ∀ w : ℂ, bumpFun y δ (y + δ • w) = radProf 1 w := fun w => by
    simp only [bumpFun, add_sub_cancel_left, Complex.real_smul]
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hδ.ne')]
  simp only [e] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Two real inequalities -/

theorem le_inv_add_sq {k : ℝ} (hk : 0 < k) (u : ℝ) : u ≤ (2 * k)⁻¹ + k * u ^ 2 / 2 := by
  have h2 : (2 * k)⁻¹ * (2 * k) = 1 := inv_mul_cancel₀ (by positivity)
  nlinarith [sq_nonneg (k * u - 1), h2, hk]

theorem sq_le_of_forall_le {X P Q : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ lam : ℝ, 0 < lam → X ≤ P / lam + lam * Q) : X ^ 2 ≤ 4 * P * Q := by
  have h' : ∀ lam : ℝ, 0 < lam → lam * X ≤ P + lam ^ 2 * Q := by
    intro lam hlam
    have h1 := mul_le_mul_of_nonneg_left (h lam hlam) hlam.le
    have e : lam * (P / lam + lam * Q) = P + lam ^ 2 * Q := by
      rw [mul_add, mul_div_assoc', mul_comm lam P, mul_div_assoc, div_self hlam.ne', mul_one]
      ring
    linarith
  rcases hX.eq_or_lt with h0 | hXp
  · rw [← h0]; nlinarith [mul_nonneg hP hQ]
  rcases hQ.eq_or_lt with hQ0 | hQp
  · have h1 := h' ((P + 1) / X) (div_pos (by linarith) hXp)
    rw [div_mul_cancel₀ _ hXp.ne', ← hQ0, mul_zero, add_zero] at h1
    linarith
  · obtain ⟨lam, hlam, rfl⟩ : ∃ lam, 0 < lam ∧ lam * (2 * Q) = X :=
      ⟨X / (2 * Q), div_pos hXp (by linarith), div_mul_cancel₀ _ (mul_pos two_pos hQp).ne'⟩
    have h1 := h' lam hlam
    have h2 : lam ^ 2 * Q ≤ P := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hQ]

/-- The scale weight: `∫_δ^{δ₀} t⁻³ |v|² e(1 − |v/t|²) dt ≤ 2 e(1)`. -/
theorem integral_scale_weight_le (v : ℂ) {δ δ₀ : ℝ} (hδ : 0 < δ) (hδδ₀ : δ ≤ δ₀) :
    ∫ t in Ioc δ δ₀, t⁻¹ * (‖t⁻¹ • v‖ ^ 2 * radProf 1 (t⁻¹ • v)) ≤ 2 * expNegInvGlue 1 := by
  set r := ‖v‖ with hr
  set e := expNegInvGlue 1 with he
  have he0 : 0 ≤ e := expNegInvGlue.nonneg _
  have hr0 : 0 ≤ r := norm_nonneg _
  have hpos : ∀ t ∈ Icc δ δ₀, 0 < t := fun t ht => lt_of_lt_of_le hδ ht.1
  have hd : ∀ t ∈ uIcc δ δ₀, HasDerivAt (fun t : ℝ => -(2 * e * r ^ 2) * (t ^ 2 + r ^ 2)⁻¹)
      (4 * e * (r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hδδ₀] at ht
    have ht0 := hpos t ht
    have hne : t ^ 2 + r ^ 2 ≠ 0 := by positivity
    have h1 := (((hasDerivAt_pow 2 t).add_const (r ^ 2)).inv hne).const_mul (-(2 * e * r ^ 2))
    exact h1.congr_deriv (by norm_num <;> ring)
  have hcont : ContinuousOn (fun t : ℝ => 4 * e * (r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2))
      (Icc δ δ₀) := by
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
    have := hpos t ht
    positivity
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc δ δ₀) :=
    continuousOn_inv₀.mono fun t ht => mem_compl_singleton_iff.2 (hpos t ht).ne'
  have hsm : ContinuousOn (fun t : ℝ => t⁻¹ • v) (Icc δ δ₀) := hinv.smul continuousOn_const
  have hc1 : ContinuousOn (fun t : ℝ => t⁻¹ * (‖t⁻¹ • v‖ ^ 2 * radProf 1 (t⁻¹ • v)))
      (Icc δ δ₀) :=
    hinv.mul ((hsm.norm.pow 2).mul ((contDiff_radProf 1).continuous.comp_continuousOn hsm))
  have hle : ∀ t ∈ Ioc δ δ₀, t⁻¹ * (‖t⁻¹ • v‖ ^ 2 * radProf 1 (t⁻¹ • v)) ≤
      4 * e * (r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2) := by
    intro t ht
    have ht0 : 0 < t := hδ.trans ht.1
    have hn : ‖t⁻¹ • v‖ = t⁻¹ * r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    have hq : 0 ≤ r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2 := by positivity
    rcases le_or_gt t r with htr | htr
    · rw [radProf_eq_zero (y := t⁻¹ • v) zero_le_one
        (by rw [hn, ← div_eq_inv_mul, one_le_div ht0]; exact htr)]
      simp only [mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) he0) hq
    · rw [hn]
      have h2 : t⁻¹ * ((t⁻¹ * r) ^ 2 * radProf 1 (t⁻¹ • v)) ≤ t⁻¹ * ((t⁻¹ * r) ^ 2 * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (radProf_one_le _) (sq_nonneg _))
          (inv_nonneg.2 ht0.le)
      refine h2.trans ?_
      have ht3 : 0 < t ^ 3 := by positivity
      have hs : 0 < (t ^ 2 + r ^ 2) ^ 2 := by positivity
      have e1 : t⁻¹ * ((t⁻¹ * r) ^ 2 * e) = e * r ^ 2 / t ^ 3 := by ring
      rw [e1, mul_div_assoc', div_le_div_iff₀ ht3 hs]
      have hrt : r ^ 2 ≤ t ^ 2 := by nlinarith
      have hq4 : (t ^ 2 + r ^ 2) ^ 2 ≤ 4 * t ^ 4 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hrt) (by positivity : (0 : ℝ) ≤ 3 * t ^ 2 + r ^ 2)]
      have := mul_le_mul_of_nonneg_left hq4 (mul_nonneg he0 (sq_nonneg r))
      nlinarith
  have hI1 : IntegrableOn (fun t : ℝ => t⁻¹ * (‖t⁻¹ • v‖ ^ 2 * radProf 1 (t⁻¹ • v)))
      (Ioc δ δ₀) := hc1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hI2 : IntegrableOn (fun t : ℝ => 4 * e * (r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2))
      (Ioc δ δ₀) := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hA : 0 ≤ 2 * e * r ^ 2 * (δ₀ ^ 2 + r ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he0) (sq_nonneg r))
      (inv_nonneg.2 (by positivity))
  have hB : r ^ 2 * (δ ^ 2 + r ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hB' : 2 * e * (r ^ 2 * (δ ^ 2 + r ^ 2)⁻¹) ≤ 2 * e * 1 :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hE : -(2 * e * r ^ 2) * (δ₀ ^ 2 + r ^ 2)⁻¹ - -(2 * e * r ^ 2) * (δ ^ 2 + r ^ 2)⁻¹ =
      2 * e * (r ^ 2 * (δ ^ 2 + r ^ 2)⁻¹) - 2 * e * r ^ 2 * (δ₀ ^ 2 + r ^ 2)⁻¹ := by ring
  calc ∫ t in Ioc δ δ₀, t⁻¹ * (‖t⁻¹ • v‖ ^ 2 * radProf 1 (t⁻¹ • v))
      ≤ ∫ t in Ioc δ δ₀, 4 * e * (r ^ 2 * t / (t ^ 2 + r ^ 2) ^ 2) :=
        setIntegral_mono_on hI1 hI2 measurableSet_Ioc hle
    _ = -(2 * e * r ^ 2) * (δ₀ ^ 2 + r ^ 2)⁻¹ - -(2 * e * r ^ 2) * (δ ^ 2 + r ^ 2)⁻¹ := by
        rw [← intervalIntegral.integral_of_le hδδ₀]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hδδ₀]; exact hcont))
    _ ≤ 2 * e := by rw [hE]; linarith

/-! ### The two estimates for bump averages -/

theorem integrable_norm_fderiv_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
    Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 :=
  ((hf.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hfs.isCompact fun z hz => by
      show ‖fderiv ℝ f z‖ ^ 2 = 0
      rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero]; norm_num)

/-- **The scale estimate**: `(A(y, δ₀) − A(y, δ))² ≤ 2 M e(1) log(δ₀/δ) ∫ |∇f|²`. -/
theorem scale_est {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (y : ℂ)
    {δ δ₀ : ℝ} (hδ : 0 < δ) (hδδ₀ : δ ≤ δ₀) :
    ((∫ w, f (y + δ₀ • w) * radProf 1 w) - ∫ w, f (y + δ • w) * radProf 1 w) ^ 2 ≤
      4 * (bumpMass * Real.log (δ₀ / δ) / 2) *
        (expNegInvGlue 1 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
  set e := expNegInvGlue 1 with he
  have he0 : 0 ≤ e := expNegInvGlue.nonneg _
  set D := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hD
  have hdf : Continuous fun z => fderiv ℝ f z := hf.continuous_fderiv one_ne_zero
  have hDi := integrable_norm_fderiv_sq hf hfs
  have hD0 : 0 ≤ D := integral_nonneg fun z => sq_nonneg _
  have hM0 : 0 < bumpMass := bumpMass_pos
  have hL0 : 0 ≤ Real.log (δ₀ / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, one_mul]; exact hδδ₀)
  have hdiff := bump_diff hf (α := fun _ => y) (β := id) continuous_const continuous_id hδδ₀
  simp only [id] at hdiff
  rw [hdiff]
  have hpos : ∀ t ∈ Icc δ δ₀, 0 < t := fun t ht => lt_of_lt_of_le hδ ht.1
  set Φ : ℝ × ℂ → ℝ := fun p => p.1⁻¹ * (‖fderiv ℝ f p.2‖ ^ 2 *
    (‖p.1⁻¹ • (p.2 - y)‖ ^ 2 * radProf 1 (p.1⁻¹ • (p.2 - y)))) with hΦ
  have hΦi : Integrable Φ ((volume.restrict (Ioc δ δ₀)).prod volume) := by
    refine integrable_prod_Ioc (isCompact_closedBall y δ₀) ?_ fun t ht z hz => ?_
    · have hinv : ContinuousOn (fun p : ℝ × ℂ => p.1⁻¹) (Icc δ δ₀ ×ˢ closedBall y δ₀) :=
        continuous_fst.continuousOn.inv₀ fun p hp => (hpos p.1 hp.1).ne'
      have hsm : ContinuousOn (fun p : ℝ × ℂ => p.1⁻¹ • (p.2 - y))
          (Icc δ δ₀ ×ˢ closedBall y δ₀) :=
        hinv.smul (continuous_snd.sub continuous_const).continuousOn
      exact hinv.mul (((hdf.comp continuous_snd).norm.pow 2).continuousOn.mul
        ((hsm.norm.pow 2).mul ((contDiff_radProf 1).continuous.comp_continuousOn hsm)))
    · have ht0 := hpos t ht
      have hzy : t ≤ ‖z - y‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hz
        linarith [ht.2]
      simp only [hΦ]
      rw [radProf_eq_zero zero_le_one, mul_zero, mul_zero, mul_zero]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), ← div_eq_inv_mul, one_le_div ht0]
      exact hzy
  -- the Tonelli step
  have hT : ∫ t in Ioc δ δ₀, ∫ z, Φ (t, z) ≤ 2 * e * D := by
    rw [integral_integral_swap (f := fun t z => Φ (t, z)) hΦi]
    calc ∫ z, ∫ t in Ioc δ δ₀, Φ (t, z)
        = ∫ z, ‖fderiv ℝ f z‖ ^ 2 * ∫ t in Ioc δ δ₀,
            t⁻¹ * (‖t⁻¹ • (z - y)‖ ^ 2 * radProf 1 (t⁻¹ • (z - y))) := by
          congr 1; ext z
          rw [← integral_const_mul]
          congr 1; ext t
          simp only [hΦ]
          ring
      _ ≤ ∫ z, ‖fderiv ℝ f z‖ ^ 2 * (2 * e) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hDi.mul_const _)
            (Eventually.of_forall fun z => ?_)
          · refine mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioc fun t ht => ?_)
            exact mul_nonneg (inv_nonneg.2 (hδ.trans ht.1).le)
              (mul_nonneg (sq_nonneg _) (radProf_nonneg _ _))
          · exact mul_le_mul_of_nonneg_left (integral_scale_weight_le _ hδ hδδ₀) (sq_nonneg _)
      _ = 2 * e * D := by rw [integral_mul_const, hD]; ring
  have key : ∀ lam : ℝ, 0 < lam →
      ‖∫ t in Ioc δ δ₀, ∫ w, fderiv ℝ f (y + t • w) w * radProf 1 w‖ ≤
        bumpMass * Real.log (δ₀ / δ) / 2 / lam + lam * (e * D) := by
    intro lam hlam
    set g : ℝ → ℝ := fun t => (2 * lam)⁻¹ * bumpMass * t⁻¹ + lam / 2 * ∫ z, Φ (t, z) with hg
    have hinvI : IntegrableOn (fun t : ℝ => (2 * lam)⁻¹ * bumpMass * t⁻¹) (Ioc δ δ₀) :=
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun t ht =>
        mem_compl_singleton_iff.2 (hpos t ht).ne')).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
    have hΦt' : IntegrableOn (fun t : ℝ => lam / 2 * ∫ z, Φ (t, z)) (Ioc δ δ₀) :=
      hΦi.integral_prod_left.const_mul (lam / 2)
    have hgi : IntegrableOn g (Ioc δ δ₀) := hinvI.add hΦt'
    have hpt : ∀ t ∈ Ioc δ δ₀, ‖∫ w, fderiv ℝ f (y + t • w) w * radProf 1 w‖ ≤ g t := by
      intro t ht
      have ht0 : 0 < t := hδ.trans ht.1
      have hc : Continuous fun w : ℂ => ‖fderiv ℝ f (y + t • w)‖ * ‖w‖ :=
        (hdf.comp (continuous_const.add (continuous_id.const_smul t))).norm.mul continuous_norm
      have h1 : ‖∫ w, fderiv ℝ f (y + t • w) w * radProf 1 w‖ ≤
          ∫ w, (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) * radProf 1 w := by
        refine norm_integral_le_of_norm_le (integrable_mul_radProf hc)
          (Eventually.of_forall fun w => ?_)
        rw [norm_mul, Real.norm_of_nonneg (radProf_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right ((fderiv ℝ f _).le_opNorm w) (radProf_nonneg _ _)
      have h2 : ∫ w, (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) * radProf 1 w ≤
          ∫ w, ((2 * (lam * t))⁻¹ + lam * t * (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 / 2) *
            radProf 1 w :=
        integral_mono (integrable_mul_radProf hc)
          (integrable_mul_radProf (continuous_const.add
            ((continuous_const.mul (hc.pow 2)).div_const _)))
          fun w => mul_le_mul_of_nonneg_right (le_inv_add_sq (mul_pos hlam ht0) _)
            (radProf_nonneg _ _)
      have hG0 := integral_comp_affine (fun z => ‖fderiv ℝ f z‖ ^ 2 *
        (‖t⁻¹ • (z - y)‖ ^ 2 * radProf 1 (t⁻¹ • (z - y)))) y ht0
      beta_reduce at hG0
      have hG : ∫ w, (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 * radProf 1 w =
          (t ^ 2)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 *
            (‖t⁻¹ • (z - y)‖ ^ 2 * radProf 1 (t⁻¹ • (z - y))) := by
        rw [← hG0]
        congr 1; ext w
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        ring
      have h3 : ∫ w, ((2 * (lam * t))⁻¹ + lam * t * (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 / 2) *
            radProf 1 w = (2 * (lam * t))⁻¹ * bumpMass + lam * t / 2 *
              ∫ w, (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 * radProf 1 w := by
        calc ∫ w, ((2 * (lam * t))⁻¹ + lam * t * (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 / 2) *
              radProf 1 w
            = ∫ w, ((2 * (lam * t))⁻¹ * radProf 1 w + lam * t / 2 *
                ((‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2 * radProf 1 w)) := by
              congr 1; ext w; ring
          _ = _ := by
              rw [integral_add (integrable_radProf_one.const_mul _)
                ((integrable_mul_radProf (g := fun w => (‖fderiv ℝ f (y + t • w)‖ * ‖w‖) ^ 2)
                  (hc.pow 2)).const_mul _), integral_const_mul,
                integral_const_mul, integral_radProf_one]
      set I := ∫ z, ‖fderiv ℝ f z‖ ^ 2 * (‖t⁻¹ • (z - y)‖ ^ 2 * radProf 1 (t⁻¹ • (z - y)))
        with hI
      have hΦt : ∫ z, Φ (t, z) = t⁻¹ * I := by
        rw [hI, ← integral_const_mul]
      have htt : t * (t ^ 2)⁻¹ = t⁻¹ := by
        rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      refine h1.trans (h2.trans (le_of_eq ?_))
      rw [h3, hG]
      simp only [hg, hΦt]
      linear_combination (lam / 2 * I) * htt
    have hlog : ∫ t in Ioc δ δ₀, t⁻¹ = Real.log (δ₀ / δ) := by
      rw [← intervalIntegral.integral_of_le hδδ₀, integral_inv_of_pos hδ (hδ.trans_le hδδ₀)]
    calc ‖∫ t in Ioc δ δ₀, ∫ w, fderiv ℝ f (y + t • w) w * radProf 1 w‖
        ≤ ∫ t in Ioc δ δ₀, g t :=
          norm_integral_le_of_norm_le hgi ((ae_restrict_iff' measurableSet_Ioc).2
            (Eventually.of_forall hpt))
      _ = (2 * lam)⁻¹ * bumpMass * Real.log (δ₀ / δ) +
            lam / 2 * ∫ t in Ioc δ δ₀, ∫ z, Φ (t, z) := by
          simp only [hg]
          rw [integral_add hinvI hΦt', integral_const_mul, integral_const_mul, hlog]
      _ ≤ (2 * lam)⁻¹ * bumpMass * Real.log (δ₀ / δ) + lam / 2 * (2 * e * D) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hT (by linarith))
      _ = bumpMass * Real.log (δ₀ / δ) / 2 / lam + lam * (e * D) := by ring
  have := sq_le_of_forall_le (norm_nonneg _) (div_nonneg (mul_nonneg hM0.le hL0) zero_le_two)
    (mul_nonneg he0 hD0) key
  rwa [Real.norm_eq_abs, sq_abs] at this

/-- **The translation estimate**: `(A(c + v, s) − A(c, s))² ≤ M e(1) |v|² s⁻² ∫ |∇f|²`. -/
theorem shift_est {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) (c v : ℂ)
    {s : ℝ} (hs : 0 < s) :
    ((∫ w, f (c + s • w + v) * radProf 1 w) - ∫ w, f (c + s • w) * radProf 1 w) ^ 2 ≤
      4 * (bumpMass / 2) *
        (‖v‖ ^ 2 * expNegInvGlue 1 * (s ^ 2)⁻¹ * (∫ z, ‖fderiv ℝ f z‖ ^ 2) / 2) := by
  set e := expNegInvGlue 1 with he
  have he0 : 0 ≤ e := expNegInvGlue.nonneg _
  set D := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hD
  have hdf : Continuous fun z => fderiv ℝ f z := hf.continuous_fderiv one_ne_zero
  have hDi := integrable_norm_fderiv_sq hf hfs
  have hD0 : 0 ≤ D := integral_nonneg fun z => sq_nonneg _
  have hM0 : 0 < bumpMass := bumpMass_pos
  have hdiff := bump_diff hf (α := fun w => c + s • w) (β := fun _ => v)
    (continuous_const.add (continuous_id.const_smul s)) continuous_const zero_le_one
  simp only [one_smul, zero_smul, add_zero] at hdiff
  rw [hdiff]
  refine (sq_abs _).symm.le.trans (sq_le_of_forall_le (abs_nonneg _)
    (div_nonneg hM0.le zero_le_two) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (sq_nonneg _) he0) (inv_nonneg.2 (sq_nonneg s))) hD0) zero_le_two) fun lam hlam => ?_)
  rw [← Real.norm_eq_abs]
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by simp
  refine (norm_setIntegral_le_of_norm_le_const
    (C := (2 * lam)⁻¹ * bumpMass + lam / 2 * (‖v‖ ^ 2 * (e * ((s ^ 2)⁻¹ * D))))
    measure_Ioc_lt_top fun t _ => ?_).trans (le_of_eq ?_)
  · have hc : Continuous fun w : ℂ => ‖fderiv ℝ f (c + s • w + t • v)‖ * ‖v‖ :=
      (hdf.comp ((continuous_const.add (continuous_id.const_smul s)).add
        continuous_const)).norm.mul continuous_const
    have hc2 : Continuous fun w : ℂ => ‖fderiv ℝ f (c + s • w + t • v)‖ ^ 2 :=
      (hdf.comp ((continuous_const.add (continuous_id.const_smul s)).add
        continuous_const)).norm.pow 2
    have h1 : ‖∫ w, fderiv ℝ f (c + s • w + t • v) v * radProf 1 w‖ ≤
        ∫ w, (‖fderiv ℝ f (c + s • w + t • v)‖ * ‖v‖) * radProf 1 w := by
      refine norm_integral_le_of_norm_le (integrable_mul_radProf hc)
        (Eventually.of_forall fun w => ?_)
      rw [norm_mul, Real.norm_of_nonneg (radProf_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right ((fderiv ℝ f _).le_opNorm v) (radProf_nonneg _ _)
    have hmaj : Integrable fun w : ℂ => (2 * lam)⁻¹ * radProf 1 w + lam / 2 *
        (‖v‖ ^ 2 * (‖fderiv ℝ f (c + s • w + t • v)‖ ^ 2 * radProf 1 w)) :=
      (integrable_radProf_one.const_mul _).add
        (((integrable_mul_radProf hc2).const_mul (‖v‖ ^ 2)).const_mul (lam / 2))
    have h2 : ∫ w, (‖fderiv ℝ f (c + s • w + t • v)‖ * ‖v‖) * radProf 1 w ≤
        ∫ w, ((2 * lam)⁻¹ * radProf 1 w + lam / 2 *
          (‖v‖ ^ 2 * (‖fderiv ℝ f (c + s • w + t • v)‖ ^ 2 * radProf 1 w))) := by
      refine integral_mono (integrable_mul_radProf hc) hmaj fun w => ?_
      have := mul_le_mul_of_nonneg_right (le_inv_add_sq hlam
        (‖fderiv ℝ f (c + s • w + t • v)‖ * ‖v‖)) (radProf_nonneg 1 w)
      refine this.trans (le_of_eq ?_)
      ring
    have hG0 := integral_comp_affine (fun z => ‖fderiv ℝ f z‖ ^ 2 *
      radProf 1 (s⁻¹ • (z - (c + t • v)))) (c + t • v) hs
    beta_reduce at hG0
    have h3 : ∫ w, ‖fderiv ℝ f (c + s • w + t • v)‖ ^ 2 * radProf 1 w ≤
        e * ((s ^ 2)⁻¹ * D) := by
      have e2 : ∫ w, ‖fderiv ℝ f (c + s • w + t • v)‖ ^ 2 * radProf 1 w =
          (s ^ 2)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 * radProf 1 (s⁻¹ • (z - (c + t • v))) := by
        rw [← hG0]
        congr 1; ext w
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_right_comm]
      rw [e2, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg s))
      rw [hD, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => ?_) (hDi.const_mul _)
        (Eventually.of_forall fun z => ?_)
      · exact mul_nonneg (sq_nonneg _) (radProf_nonneg _ _)
      · exact (mul_le_mul_of_nonneg_left (radProf_one_le _) (sq_nonneg _)).trans_eq
          (mul_comm _ _)
    refine h1.trans (h2.trans ?_)
    rw [integral_add (integrable_radProf_one.const_mul _)
      (((integrable_mul_radProf hc2).const_mul (‖v‖ ^ 2)).const_mul (lam / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_radProf_one]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖v‖)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ lam / 2 by linarith)
    linarith
  · rw [hvol, mul_one]
    ring

/-! ### The variance bound (V) -/

/-- Upper bound for the variance through the variational formula. -/
theorem cov_le_of_forall {U : Window} (hadm : LQGMetric.ZBAdmissible U) (φ : Test U) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ f ∈ zeroSpace (U : Set ℂ), 0 < dirichletEnergyOn U f →
      (∫ x, f x * φ x) ^ 2 ≤ C * dirichletEnergyOn U f) :
    zeroGFFTestCov U φ φ ≤ C := by
  have h1 : ENNReal.ofReal (zeroGFFTestCov U φ φ) ≤ ENNReal.ofReal C := by
    rw [LQGMetric.ofReal_zeroGFFTestCov_self hadm, LQGMetric.zbVarSup]
    refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hf.2]
    exact h f hf.1 hf.2
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 h1

/-- Lower bound for the variance through the variational formula. -/
theorem sq_le_cov {U : Window} (hadm : LQGMetric.ZBAdmissible U) (φ : Test U) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (U : Set ℂ)) (hE : 0 < dirichletEnergyOn U f) :
    (∫ x, f x * φ x) ^ 2 ≤ zeroGFFTestCov U φ φ * dirichletEnergyOn U f := by
  have h1 : ENNReal.ofReal ((∫ x, f x * φ x) ^ 2 / dirichletEnergyOn U f) ≤
      ENNReal.ofReal (zeroGFFTestCov U φ φ) := by
    rw [LQGMetric.ofReal_zeroGFFTestCov_self hadm, LQGMetric.zbVarSup]
    exact le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace (U : Set ℂ) |
      0 < dirichletEnergyOn U g}) => ENNReal.ofReal ((∫ x, g x * φ x) ^ 2 /
        dirichletEnergyOn U g)) f ⟨hf, hE⟩
  rw [← div_le_iff₀ hE]
  exact (ENNReal.ofReal_le_ofReal_iff (LQGMetric.zeroGFFTestCov_self_nonneg hadm φ)).1 h1

/-- The algebra closing (V): `A_δ = A_i + (A_y − A_i) − (A_y − A_δ)`. -/
theorem var_alg {Aδ Ay Ai d δ₀ X Y Z R : ℝ} (hδ₀ : 0 < δ₀) (ha : (δ₀ ^ 2 * Ai) ^ 2 ≤ X)
    (hb : (Ay - Ai) ^ 2 ≤ Y) (hc : (Ay - Aδ) ^ 2 ≤ Z) (hR : R = 3 * (X / δ₀ ^ 4 + Y + Z)) :
    (d ^ 2 * Aδ) ^ 2 ≤ d ^ 4 * R := by
  have h3 : Aδ ^ 2 ≤ 3 * (Ai ^ 2 + (Ay - Ai) ^ 2 + (Ay - Aδ) ^ 2) := by
    nlinarith [sq_nonneg (Ai - (Ay - Ai)), sq_nonneg (Ai + (Ay - Aδ)),
      sq_nonneg ((Ay - Ai) + (Ay - Aδ))]
  have hAi : Ai ^ 2 ≤ X / δ₀ ^ 4 := by
    rw [le_div_iff₀ (pow_pos hδ₀ 4)]
    have : (δ₀ ^ 2 * Ai) ^ 2 = Ai ^ 2 * δ₀ ^ 4 := by ring
    linarith
  have h4 : Aδ ^ 2 ≤ R := by rw [hR]; linarith
  calc (d ^ 2 * Aδ) ^ 2 = d ^ 4 * Aδ ^ 2 := by ring
    _ ≤ d ^ 4 * R := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **(V)**: on a Greenian domain the normalized variance of the bump of radius `δ₀ 2⁻ⁿ`, centred
within `δ₀` of a compact `L` with `cthickening (2 δ₀) L ⊆ U`, is at most `V₀ + V₁ n`. -/
theorem var_bump (U : Window) (hU : Greenian U) {L : Set ℂ} (hL : IsCompact L) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hLU : cthickening (2 * δ₀) L ⊆ points U) : ∃ V₀ V₁ : ℝ, ∀ n : ℕ,
    ∀ y ∈ cthickening δ₀ L, ∀ (hδ : 0 < δ₀ * (1 / 2) ^ n)
    (hB : closedBall y (δ₀ * (1 / 2) ^ n) ⊆ points U),
    zeroGFFTestCov U (bumpTest y hδ hB) (bumpTest y hδ hB) /
      ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 ≤ V₀ + V₁ * n := by
  classical
  have hadm := hU.2
  have hM0 : 0 < bumpMass := bumpMass_pos
  have he0 : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
  have hball : ∀ y ∈ cthickening δ₀ L, closedBall y δ₀ ⊆ points U := fun y hy =>
    (closedBall_subset_cthickening hy δ₀).trans
      ((cthickening_cthickening_subset hδ₀.le hδ₀.le L).trans (by rw [← two_mul]; exact hLU))
  obtain ⟨T, hTQ, hcov⟩ := (hL.cthickening (r := δ₀)).elim_nhds_subcover
    (fun x => ball x δ₀) fun x _ => ball_mem_nhds x hδ₀
  obtain ⟨W, hW0, hWi⟩ : ∃ W : ℝ, 0 ≤ W ∧ ∀ i ∈ T, ∀ h : closedBall i δ₀ ⊆ points U,
      zeroGFFTestCov U (bumpTest i hδ₀ h) (bumpTest i hδ₀ h) ≤ W := by
    have hnn : ∀ j : ℂ, 0 ≤ (if h : closedBall j δ₀ ⊆ points U then
        zeroGFFTestCov U (bumpTest j hδ₀ h) (bumpTest j hδ₀ h) else 0) := fun j => by
      split_ifs
      · exact LQGMetric.zeroGFFTestCov_self_nonneg hadm _
      · exact le_rfl
    refine ⟨∑ i ∈ T, (if h : closedBall i δ₀ ⊆ points U then
      zeroGFFTestCov U (bumpTest i hδ₀ h) (bumpTest i hδ₀ h) else 0),
      Finset.sum_nonneg fun i _ => hnn i, fun i hi h => ?_⟩
    exact le_trans (le_of_eq (by simp [h])) (Finset.single_le_sum (f := fun i =>
      if h : closedBall i δ₀ ⊆ points U then
        zeroGFFTestCov U (bumpTest i hδ₀ h) (bumpTest i hδ₀ h) else 0) (fun j _ => hnn j) hi)
  obtain ⟨V₀, hV₀d⟩ : ∃ V : ℝ, V = 3 * (W / δ₀ ^ 4 + 2 * Real.pi * bumpMass *
      expNegInvGlue 1) / bumpMass ^ 2 := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁d⟩ : ∃ V : ℝ, V = 3 * (4 * Real.pi * bumpMass * expNegInvGlue 1 *
      Real.log 2) / bumpMass ^ 2 := ⟨_, rfl⟩
  have hV₀ : 0 ≤ V₀ := by
    rw [hV₀d]
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hW0 (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) hM0.le) he0))) (sq_nonneg _)
  have hV₁ : 0 ≤ V₁ := by
    rw [hV₁d]
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity) hM0.le) he0) (Real.log_nonneg (by norm_num)))) (sq_nonneg _)
  refine ⟨V₀, V₁, fun n y hy hδ hB => ?_⟩
  have hδle : δ₀ * (1 / 2) ^ n ≤ δ₀ :=
    mul_le_of_le_one_right hδ₀.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hp : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hq : δ₀ / (δ₀ * (1 / 2) ^ n) = 2 ^ n := by
    rw [div_eq_iff hδ.ne']
    linear_combination (-δ₀) * hp
  have hlog : Real.log (δ₀ / (δ₀ * (1 / 2) ^ n)) = n * Real.log 2 := by
    rw [hq, Real.log_pow]
  obtain ⟨i, hiT, hyi⟩ : ∃ i ∈ T, y ∈ ball i δ₀ := by
    have := hcov hy
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, h⟩
  have hiQ := hTQ i hiT
  have hm : 0 < ((δ₀ * (1 / 2) ^ n) ^ 2 * bumpMass) ^ 2 :=
    pow_pos (mul_pos (pow_pos hδ 2) hM0) 2
  rw [div_le_iff₀ hm]
  refine cov_le_of_forall hadm _ (mul_nonneg (add_nonneg hV₀ (mul_nonneg hV₁ n.cast_nonneg))
    hm.le) fun f hf hE => ?_
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hfs : HasCompactSupport f := hf.2.1
  have hDE : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * Real.pi * dirichletEnergyOn U f := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  have hby : ∫ x, f x * bumpTest y hδ hB x =
      (δ₀ * (1 / 2) ^ n) ^ 2 * ∫ w, f (y + (δ₀ * (1 / 2) ^ n) • w) * radProf 1 w := by
    exact integral_mul_bumpFun f y hδ
  have hbi : ∫ x, f x * bumpTest i hδ₀ (hball i hiQ) x =
      δ₀ ^ 2 * ∫ w, f (i + δ₀ • w) * radProf 1 w := by
    exact integral_mul_bumpFun f i hδ₀
  have ha := sq_le_cov hadm (bumpTest i hδ₀ (hball i hiQ)) hf hE
  rw [hbi] at ha
  have ha2 := ha.trans (mul_le_mul_of_nonneg_right (hWi i hiT _) hE.le)
  have hb := shift_est hf1 hfs i (y - i) hδ₀
  have hshift : ∀ w : ℂ, i + δ₀ • w + (y - i) = y + δ₀ • w := fun w => by abel
  simp only [hshift] at hb
  have hc := scale_est hf1 hfs y hδ hδle
  rw [hlog] at hc
  rw [hby]
  set D := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hD
  set E := dirichletEnergyOn U f with hEd
  have hv : ‖y - i‖ ^ 2 * (δ₀ ^ 2)⁻¹ ≤ 1 := by
    have h1 : ‖y - i‖ < δ₀ := by rw [← dist_eq_norm]; exact hyi
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [norm_nonneg (y - i)]
  have hMeD : 0 ≤ bumpMass * expNegInvGlue 1 * D :=
    mul_nonneg (mul_nonneg hM0.le he0) (by rw [hDE]; exact mul_nonneg (by positivity) hE.le)
  have hb2 := hb.trans (show _ ≤ bumpMass * expNegInvGlue 1 * D by
    calc 4 * (bumpMass / 2) * (‖y - i‖ ^ 2 * expNegInvGlue 1 * (δ₀ ^ 2)⁻¹ * D / 2)
        = bumpMass * expNegInvGlue 1 * D * (‖y - i‖ ^ 2 * (δ₀ ^ 2)⁻¹) := by ring
      _ ≤ bumpMass * expNegInvGlue 1 * D * 1 := mul_le_mul_of_nonneg_left hv hMeD
      _ = _ := mul_one _)
  have hR : (V₀ + V₁ * n) * bumpMass ^ 2 * E = 3 * (W * E / δ₀ ^ 4 +
      bumpMass * expNegInvGlue 1 * D +
        4 * (bumpMass * (n * Real.log 2) / 2) * (expNegInvGlue 1 * D)) := by
    rw [hV₀d, hV₁d, hDE]
    field_simp
  refine (var_alg hδ₀ ha2 hb2 hc hR).trans_eq ?_
  ring

end IGBlueprint.Lib.N26_2
