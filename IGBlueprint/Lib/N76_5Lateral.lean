import IGBlueprint.S76WeldingData
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.GaussCM

/-!
# Shifting the lateral field of the strip

The potential `∫ K(z,w) φ(w) dw` of a test function for the lateral kernel `K` is continuous, and
the lateral field shifted by this potential has a law absolutely continuous with respect to its own.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Real ComplexConjugate Convolution

namespace IGBlueprint.N765

open LQGMetric

/-- The logarithmic kernel of the strip before reflection. -/
def logKer (u : ℂ) : ℝ := -Real.log ‖1 - (Real.exp (-|u.re|) : ℂ) * cis u.im‖

theorem lateralKernel_eq (z w : ℂ) :
    lateralKernel π false z w = logKer (z - w) + logKer (z - conj w) := by
  unfold lateralKernel logKer
  simp [div_self Real.pi_ne_zero, sub_eq_add_neg]

theorem measurable_logKer : Measurable logKer := by
  unfold logKer cis
  fun_prop

theorem norm_one_sub_bounds (r y : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    1 - r ≤ ‖1 - (r : ℂ) * cis y‖ ∧ ‖1 - (r : ℂ) * cis y‖ ≤ 2 := by
  have hn : ‖(r : ℂ) * cis y‖ = r := by
    unfold cis
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_of_nonneg h0, mul_one]
  constructor
  · have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * cis y)
    rwa [norm_one, hn] at this
  · have := norm_sub_le (1 : ℂ) ((r : ℂ) * cis y)
    rw [norm_one, hn] at this
    linarith

theorem abs_logKer_le {u : ℂ} (hu : u.re ≠ 0) :
    |logKer u| ≤ Real.log 2 + |u.re| + |Real.log u.re| := by
  set x := |u.re| with hx
  have hx0 : 0 < x := abs_pos.2 hu
  have hr : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  have hr1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb := norm_one_sub_bounds _ u.im (Real.exp_nonneg (-x)) hr1
  have hlow : x / (1 + x) ≤ 1 - Real.exp (-x) := by
    have : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
    linarith
  have hq : 0 < x / (1 + x) := by positivity
  have h1 := Real.log_le_log hq (hlow.trans hb.1)
  have h2 := Real.log_le_log (hq.trans_le (hlow.trans hb.1)) hb.2
  rw [Real.log_div hx0.ne' (by positivity), hx, Real.log_abs, ← hx] at h1
  have h3 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
    linarith
  have h4 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h6 := neg_le_abs (Real.log u.re)
  have h7 := abs_nonneg (Real.log u.re)
  unfold logKer
  rw [← hx, abs_neg, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem locallyIntegrable_logKer : LocallyIntegrable logKer := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set S := Icc (-R) R with hS
  have hb : IntegrableOn (fun x : ℝ => Real.log 2 + |x| + |Real.log x|) S := by
    refine (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)).add ?_
    refine Integrable.abs ?_
    exact (intervalIntegral.intervalIntegrable_log' (a := -R - 1) (b := R + 1)).1.mono_set
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : IntegrableOn (fun p : ℝ × ℝ => Real.log 2 + |p.1| + |Real.log p.1|) (S ×ˢ S) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simp [hS]⟩
    exact hb.comp_fst _
  have h3 : IntegrableOn (fun z : ℂ => Real.log 2 + |z.re| + |Real.log z.re|)
      (Complex.measurableEquivRealProd ⁻¹' (S ×ˢ S)) :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      Complex.measurableEquivRealProd.measurableEmbedding).2 h2
  have hsub : K ⊆ Complex.measurableEquivRealProd ⁻¹' (S ×ˢ S) := fun z hz => by
    have h1 := (Complex.abs_re_le_norm z).trans (hR z hz)
    have h2 := (Complex.abs_im_le_norm z).trans (hR z hz)
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hae : ∀ᵐ z : ℂ, z.re ≠ 0 := by
    have h0 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))
    exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae h0
  refine Integrable.mono' (h3.mono_set hsub) measurable_logKer.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  rw [Real.norm_eq_abs]
  exact abs_logKer_le hz

/-- The potential of a function for the lateral kernel. -/
def pot (χ : ℂ → ℝ) (z : ℂ) : ℝ := ∫ w, lateralKernel π false z w * χ w

theorem integrable_logKer_sub {χ : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) (z : ℂ) :
    Integrable fun w => logKer (z - w) * χ w := by
  have h := hs.convolutionExists_right (L := ContinuousLinearMap.mul ℝ ℝ)
    locallyIntegrable_logKer hχ z
  unfold ConvolutionExistsAt at h
  have h2 := h.comp_sub_left z
  refine h2.congr (Eventually.of_forall fun w => ?_)
  change logKer (z - w) * χ (z - (z - w)) = _
  rw [sub_sub_cancel]

theorem measurePreserving_conj : MeasurePreserving (fun w : ℂ => conj w) :=
  Complex.conjLIE.measurePreserving

theorem integrable_logKer_conj {χ : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) (z : ℂ) :
    Integrable fun w => logKer (z - conj w) * χ w := by
  have h := integrable_logKer_sub (χ := fun w => χ (conj w)) (hχ.comp Complex.continuous_conj)
    (hs.comp_homeomorph Complex.conjLIE.toHomeomorph) z
  have h2 := (measurePreserving_conj.integrable_comp_emb
    Complex.conjLIE.toHomeomorph.measurableEmbedding).2 h
  refine h2.congr (Eventually.of_forall fun w => ?_)
  simp [Function.comp]

theorem pot_eq {χ : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) :
    pot χ = logKer ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun w => χ w + χ (conj w) := by
  funext z
  have hc : Continuous fun w => χ (conj w) := hχ.comp Complex.continuous_conj
  have hsc : HasCompactSupport fun w => χ (conj w) :=
    hs.comp_homeomorph Complex.conjLIE.toHomeomorph
  have e : (∫ w, logKer (z - conj w) * χ w) = ∫ w, logKer (z - w) * χ (conj w) := by
    have h := measurePreserving_conj.integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding (fun w => logKer (z - w) * χ (conj w))
    simpa only [Complex.conj_conj] using h
  unfold pot
  simp_rw [lateralKernel_eq, add_mul]
  rw [integral_add (integrable_logKer_sub hχ hs z) (integrable_logKer_conj hχ hs z), e,
    ← integral_add (integrable_logKer_sub hχ hs z) (integrable_logKer_sub hc hsc z),
    convolution_eq_swap]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change logKer (z - w) * χ w + logKer (z - w) * χ (conj w)
    = logKer (z - w) * (χ w + χ (conj w))
  rw [mul_add]

theorem continuous_pot {χ : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) :
    Continuous (pot χ) := by
  rw [pot_eq hχ hs]
  refine HasCompactSupport.continuous_convolution_right _ ?_ locallyIntegrable_logKer
    (hχ.add (hχ.comp Complex.continuous_conj))
  exact hs.add (hs.comp_homeomorph Complex.conjLIE.toHomeomorph)

/-! ### Symmetries of the kernel -/

theorem logKer_conj (u : ℂ) : logKer (conj u) = logKer u := by
  unfold logKer
  have e : (1 - (Real.exp (-|u.re|) : ℂ) * cis (-u.im))
      = conj (1 - (Real.exp (-|u.re|) : ℂ) * cis u.im) := by
    unfold cis
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  rw [Complex.conj_re, Complex.conj_im, e, Complex.norm_conj]

theorem logKer_neg (u : ℂ) : logKer (-u) = logKer u := by
  rw [← logKer_conj u]
  unfold logKer
  simp

theorem logKer_add_period (u : ℂ) : logKer (u + 2 * π * Complex.I) = logKer u := by
  unfold logKer
  have e : cis (u + 2 * π * Complex.I).im = cis u.im := by
    have h : (u + 2 * π * Complex.I).im = u.im + 2 * π := by simp
    unfold cis
    rw [h]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h : (u + 2 * π * Complex.I).re = u.re := by simp
  rw [e, h]

theorem lateralKernel_comm (z w : ℂ) :
    lateralKernel π false z w = lateralKernel π false w z := by
  rw [lateralKernel_eq, lateralKernel_eq]
  congr 1
  · rw [← logKer_neg, neg_sub]
  · rw [← logKer_neg, ← logKer_conj]
    congr 1
    simp [map_sub, sub_eq_add_neg, add_comm]

/-- The reflection of the strip in its middle line. -/
def flip (w : ℂ) : ℂ := conj w + π * Complex.I

theorem lateralKernel_flip (z w : ℂ) :
    lateralKernel π false (flip z) (flip w) = lateralKernel π false z w := by
  rw [lateralKernel_eq, lateralKernel_eq]
  unfold flip
  congr 1
  · rw [← logKer_conj (z - w), map_sub]
    congr 1
    ring
  · have e : conj z + π * Complex.I - conj (conj w + π * Complex.I)
        = conj (z - conj w) + 2 * π * Complex.I := by
      rw [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj]
      ring
    rw [e, logKer_add_period, logKer_conj]

theorem measurePreserving_flip : MeasurePreserving flip :=
  (measurePreserving_add_right volume (π * Complex.I)).comp measurePreserving_conj

theorem measurableEmbedding_flip : MeasurableEmbedding flip :=
  (MeasurableEquiv.addRight (π * Complex.I)).measurableEmbedding.comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding

theorem pot_flip {χ : ℂ → ℝ} (h : ∀ w, χ (flip w) = -χ w) (z : ℂ) :
    pot χ (flip z) = -pot χ z := by
  unfold pot
  rw [← measurePreserving_flip.integral_comp measurableEmbedding_flip
    (fun w => lateralKernel π false (flip z) w * χ w), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change lateralKernel π false (flip z) (flip w) * χ (flip w) = _
  rw [lateralKernel_flip, h, mul_neg]

/-! ### The bilinear form on test functions -/

theorem integrable_kernel_mul {χ : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ) (z : ℂ) :
    Integrable fun w => lateralKernel π false z w * χ w := by
  simp_rw [lateralKernel_eq, add_mul]
  exact (integrable_logKer_sub hχ hs z).add (integrable_logKer_conj hχ hs z)

/-- `∬ K χ χ'` is symmetric. -/
theorem integral_pot_comm {χ χ' : ℂ → ℝ} (hχ : Continuous χ) (hs : HasCompactSupport χ)
    (hχ' : Continuous χ') (hs' : HasCompactSupport χ') :
    ∫ z, χ z * pot χ' z = ∫ z, χ' z * pot χ z := by
  set F : ℂ → ℂ → ℝ := fun z w => χ z * (lateralKernel π false z w * χ' w) with hF
  have hmK : Measurable fun p : ℂ × ℂ => lateralKernel π false p.1 p.2 := by
    simp_rw [lateralKernel_eq]
    exact (measurable_logKer.comp (measurable_fst.sub measurable_snd)).add
      (measurable_logKer.comp (measurable_fst.sub
        (Complex.continuous_conj.measurable.comp measurable_snd)))
  have hmF : Measurable (Function.uncurry F) :=
    (hχ.measurable.comp measurable_fst).mul (hmK.mul (hχ'.measurable.comp measurable_snd))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hmF.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun z => (integrable_kernel_mul hχ' hs' z).const_mul (χ z), ?_⟩
    have habs : LocallyIntegrable fun u => |logKer u| := by
      refine locallyIntegrable_iff.2 fun K hK => ?_
      exact (locallyIntegrable_logKer.integrableOn_isCompact hK).abs
    have hc : Continuous fun z => ∫ w, |logKer (z - w)| * (|χ' w| + |χ' (conj w)|) := by
      have h1 : Continuous fun w => |χ' w| + |χ' (conj w)| :=
        hχ'.abs.add (hχ'.comp Complex.continuous_conj).abs
      have h2 : HasCompactSupport fun w => |χ' w| + |χ' (conj w)| :=
        (hs'.comp_left abs_zero).add
          ((hs'.comp_homeomorph Complex.conjLIE.toHomeomorph).comp_left abs_zero)
      have h3 := HasCompactSupport.continuous_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) h2 habs h1
      refine h3.congr fun z => ?_
      rw [convolution_eq_swap]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp [sub_sub_cancel]
    have hbound : ∀ z, ∫ w, ‖F z w‖ ≤
        |χ z| * ∫ w, |logKer (z - w)| * (|χ' w| + |χ' (conj w)|) := by
      intro z
      simp only [hF, norm_mul, Real.norm_eq_abs]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have i1 : Integrable fun w => |logKer (z - w)| * |χ' w| :=
        (integrable_logKer_sub hχ' hs' z).abs.congr
          (Eventually.of_forall fun w => abs_mul _ _)
      have i2 : Integrable fun w => |logKer (z - conj w)| * |χ' w| :=
        (integrable_logKer_conj hχ' hs' z).abs.congr
          (Eventually.of_forall fun w => abs_mul _ _)
      have i3 : Integrable fun w => |logKer (z - w)| * |χ' (conj w)| :=
        (integrable_logKer_sub (hχ'.comp Complex.continuous_conj)
          (hs'.comp_homeomorph Complex.conjLIE.toHomeomorph) z).abs.congr
          (Eventually.of_forall fun w => abs_mul _ _)
      have e : (∫ w, |logKer (z - conj w)| * |χ' w|)
          = ∫ w, |logKer (z - w)| * |χ' (conj w)| := by
        have h := measurePreserving_conj.integral_comp
          Complex.conjLIE.toHomeomorph.measurableEmbedding
          (fun w => |logKer (z - w)| * |χ' (conj w)|)
        simpa only [Complex.conj_conj] using h
      calc ∫ w, |lateralKernel π false z w| * |χ' w|
          ≤ ∫ w, (|logKer (z - w)| * |χ' w| + |logKer (z - conj w)| * |χ' w|) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun w => by positivity)
              (i1.add i2) (Eventually.of_forall fun w => ?_)
            change |lateralKernel π false z w| * |χ' w|
              ≤ |logKer (z - w)| * |χ' w| + |logKer (z - conj w)| * |χ' w|
            rw [lateralKernel_eq, ← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
        _ = ∫ w, |logKer (z - w)| * (|χ' w| + |χ' (conj w)|) := by
            rw [integral_add i1 i2, e, ← integral_add i1 i3]
            exact integral_congr_ae (Eventually.of_forall fun w => (mul_add _ _ _).symm)
    refine Integrable.mono' ((hχ.abs.mul hc).integrable_of_hasCompactSupport
      ((hs.comp_left abs_zero).mul_right)) ?_ (Eventually.of_forall fun z => ?_)
    · exact (hmF.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
      exact hbound z
  have h := integral_integral_swap hi
  have e1 : ∀ z, ∫ w, F z w = χ z * pot χ' z := fun z => integral_const_mul _ _
  have e2 : ∀ w, ∫ z, F z w = χ' w * pot χ w := by
    intro w
    unfold pot
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF]
    rw [lateralKernel_comm w z]
    ring
  simpa only [e1, e2] using h

/-! ### The lateral field is Gaussian -/

theorem measurable_pair (χ : Test quantumStrip) :
    Measurable fun h : Fld quantumStrip => h χ :=
  (measurable_pi_apply χ).comp
    (comap_measurable fun (h : Fld quantumStrip) (φ : Test quantumStrip) => h φ)

/-- The variance of `h χ`. -/
def latVar (χ : Test quantumStrip) : ℝ := ∫ z, χ z * pot χ z

theorem latVar_eq (χ : Test quantumStrip) :
    (∫ z, ∫ w, lateralKernel π false z w * χ z * χ w) = latVar χ := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold pot
  change _ = χ z * ∫ w, lateralKernel π false z w * χ w
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change lateralKernel π false z w * χ z * χ w = χ z * (lateralKernel π false z w * χ w)
  ring

theorem pot_smul (t : ℝ) (χ : ℂ → ℝ) : pot (t • χ) = t • pot χ := by
  funext z
  unfold pot
  rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change lateralKernel π false z w * (t * χ w) = t * (lateralKernel π false z w * χ w)
  ring

theorem latVar_smul (t : ℝ) (χ : Test quantumStrip) : latVar (t • χ) = t ^ 2 * latVar χ := by
  unfold latVar
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (t • (χ : ℂ → ℝ)) z * pot (t • (χ : ℂ → ℝ)) z = t ^ 2 * (χ z * pot χ z)
  rw [pot_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

section Law

open QuantumZipper.CameronMartin

variable {G : Measure (Fld quantumStrip)} (hG : LateralLaw quantumStrip π false G)
include hG

theorem law_pair (χ : Test quantumStrip) :
    0 ≤ latVar χ ∧ G.map (fun h => h χ) = gaussianReal 0 (latVar χ).toNNReal := by
  have := hG.1
  have hcis : ∀ t : ℝ, ∫ h, cis (h (t • χ)) ∂G = Complex.exp (-((t ^ 2 * latVar χ : ℝ) : ℂ) / 2) := by
    intro t
    rw [hG.2, latVar_eq, latVar_smul]
    unfold charGaussian
    congr 1
    push_cast
    ring
  have h0 : 0 ≤ latVar χ := by
    have h1 : ‖∫ h, cis (h ((1 : ℝ) • χ)) ∂G‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun h => ?_)).trans (by simp)
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [hcis, show -((1 ^ 2 * latVar χ : ℝ) : ℂ) / 2 = ((-(latVar χ) / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal, Real.exp_le_one_iff] at h1
    linarith
  refine ⟨h0, ?_⟩
  have : IsProbabilityMeasure (G.map fun h => h χ) :=
    ⟨by rw [Measure.map_apply (measurable_pair χ) .univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal,
    integral_map (measurable_pair χ).aemeasurable (by fun_prop)]
  have e : (fun h : Fld quantumStrip => Complex.exp (t * h χ * Complex.I))
      = fun h => cis (h (t • χ)) := by
    funext h
    unfold cis
    rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
  rw [e, hcis, Real.coe_toNNReal _ h0]
  congr 1
  push_cast
  ring

theorem memLp_pair (χ : Test quantumStrip) : MemLp (fun h : Fld quantumStrip => h χ) 2 G := by
  have h := (law_pair hG χ).2
  have h2 : MemLp id 2 (G.map fun h => h χ) := by
    rw [h]; exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pair χ).aemeasurable).1 h2

theorem mean_pair (χ : Test quantumStrip) : ∫ h, h χ ∂G = 0 := by
  have h := integral_map (μ := G) (measurable_pair χ).aemeasurable
    (f := id) aestronglyMeasurable_id
  rw [(law_pair hG χ).2] at h
  simp only [id_eq, integral_id_gaussianReal] at h
  exact h.symm

theorem variance_pair (χ : Test quantumStrip) : Var[fun h => h χ; G] = latVar χ := by
  have h := variance_map (μ := G) (X := id) (Y := fun h : Fld quantumStrip => h χ)
    aemeasurable_id (measurable_pair χ).aemeasurable
  rw [(law_pair hG χ).2, variance_id_gaussianReal, Real.coe_toNNReal _ (law_pair hG χ).1] at h
  exact h.symm

theorem cov_pair (χ χ' : Test quantumStrip) :
    cov[fun h => h χ, fun h => h χ'; G] = ∫ z, χ' z * pot χ z := by
  have := hG.1
  have h := variance_add (memLp_pair hG χ) (memLp_pair hG χ')
  have e : ((fun h : Fld quantumStrip => h χ) + fun h => h χ') = fun h => h (χ + χ') := by
    funext h; simp only [Pi.add_apply, map_add]
  rw [e, variance_pair hG, variance_pair hG, variance_pair hG] at h
  have hp : pot (⇑(χ + χ')) = pot χ + pot χ' := by
    funext z
    unfold pot
    rw [Pi.add_apply, ← integral_add
      (integrable_kernel_mul χ.continuous χ.hasCompactSupport z)
      (integrable_kernel_mul χ'.continuous χ'.hasCompactSupport z)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change lateralKernel π false z w * (χ w + χ' w) = _
    rw [mul_add]
  have i : ∀ a b : Test quantumStrip, Integrable fun z => a z * pot b z := fun a b =>
    (a.continuous.mul (continuous_pot b.continuous b.hasCompactSupport)).integrable_of_hasCompactSupport
      a.hasCompactSupport.mul_right
  have h2 : latVar (χ + χ') = latVar χ + (∫ z, χ z * pot χ' z) + (∫ z, χ' z * pot χ z)
      + latVar χ' := by
    unfold latVar
    rw [← integral_add (i χ χ) (i χ χ'),
      ← integral_add (by exact (i χ χ).add (i χ χ')) (i χ' χ),
      ← integral_add (by exact ((i χ χ).add (i χ χ')).add (i χ' χ)) (i χ' χ')]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (χ z + χ' z) * pot (⇑(χ + χ')) z = _
    rw [hp]
    simp only [Pi.add_apply]
    ring
  have h3 := integral_pot_comm χ.continuous χ.hasCompactSupport χ'.continuous χ'.hasCompactSupport
  linarith

theorem isGaussianProcess_pair :
    IsGaussianProcess (fun (χ : Test quantumStrip) (h : Fld quantumStrip) => h χ) G := by
  have := hG.1
  refine ⟨fun I => ?_⟩
  have hm : Measurable fun (h : Fld quantumStrip) (i : I) => h (i : Test quantumStrip) :=
    measurable_pi_iff.2 fun i => measurable_pair _
  have : IsProbabilityMeasure (G.map fun (h : Fld quantumStrip) (i : I) =>
      h (i : Test quantumStrip)) := ⟨by rw [Measure.map_apply hm .univ, preimage_univ, measure_univ]⟩
  refine ⟨hm.aemeasurable, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  classical
  set χ : Test quantumStrip := ∑ i : I, L (Pi.single i 1) • (i : Test quantumStrip) with hχ
  refine ⟨0, (latVar χ).toNNReal, ?_⟩
  have e : (L ∘ fun (h : Fld quantumStrip) (i : I) => h (i : Test quantumStrip)) = fun h => h χ := by
    funext h
    have hv : (fun i : I => h (i : Test quantumStrip))
        = ∑ i : I, h (i : Test quantumStrip) • Pi.single i (1 : ℝ) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Pi.single_eq_of_ne' hb]
      · simp
    rw [Function.comp_apply, hv, map_sum, hχ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  change Measure.map L (G.map fun (h : Fld quantumStrip) (i : I) => h (i : Test quantumStrip)) = _
  rw [Measure.map_map L.continuous.measurable hm, e]
  exact (law_pair hG χ).2

/-- **Cameron–Martin for the lateral field:** shifting by a multiple of the potential of a test
function keeps null sets null. -/
theorem measure_shift_pot_eq_zero (φ : Test quantumStrip) (s : ℝ) {S : Set (Fld quantumStrip)}
    (hS : MeasurableSet S) (h0 : G S = 0) :
    G ((fun h => h + regular quantumStrip (s • pot φ)) ⁻¹' S) = 0 := by
  have := hG.1
  set X := fun (χ : Test quantumStrip) (h : Fld quantumStrip) => h χ with hX
  have hcov : ∀ i j : Test quantumStrip, cov[QuantumZipper.CameronMartin.comb X (Finsupp.single i s), QuantumZipper.CameronMartin.comb X (Finsupp.single j s); G]
      = s * s * cov[X i, X j; G] := by
    intro i j
    have hc : ∀ i : Test quantumStrip, QuantumZipper.CameronMartin.comb X (Finsupp.single i s) = fun h => s * X i h := by
      intro i
      funext h
      unfold QuantumZipper.CameronMartin.comb
      by_cases hs : s = 0
      · simp [hs]
      · rw [Finsupp.support_single_ne_zero _ hs, Finset.sum_singleton, Finsupp.single_eq_same]
    rw [hc, hc, covariance_const_mul_left, covariance_const_mul_right, mul_assoc]
  set m : Test quantumStrip → ℝ := fun j => QuantumZipper.CameronMartin.covShift X G (Finsupp.single φ s) j with hm
  have hac := IGBlueprint.Lib.GaussCM.map_shift_ac (P := G) (X := X) (isGaussianProcess_pair hG)
    (fun χ => measurable_pair χ) (fun χ => mean_pair hG χ) (fun _ => Finsupp.single φ s)
    (cov[QuantumZipper.CameronMartin.comb X (Finsupp.single φ s), QuantumZipper.CameronMartin.comb X (Finsupp.single φ s); G]) m tendsto_const_nhds
    (fun _ => tendsto_const_nhds)
  have hmv : ∀ j : Test quantumStrip, m j = s * ∫ z, j z * pot φ z := by
    intro j
    have h1 : m j = s * cov[X j, X φ; G] := by
      simp only [hm]
      unfold QuantumZipper.CameronMartin.covShift
      by_cases hs : s = 0
      · simp [hs]
      · rw [Finsupp.support_single_ne_zero _ hs, Finset.sum_singleton, Finsupp.single_eq_same]
        rfl
    rw [h1, covariance_comm, cov_pair hG]
  have hreg : ∀ (h : Fld quantumStrip) (j : Test quantumStrip),
      (h + regular quantumStrip (s • pot φ)) j = h j + m j := by
    intro h j
    have hc : Continuous (s • pot φ) :=
      (continuous_pot φ.continuous φ.hasCompactSupport).const_smul s
    change h j + regular quantumStrip (s • pot φ) j = _
    rw [Lib.N25_2.regular_apply (hc.locallyIntegrable.locallyIntegrableOn _), hmv,
      ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change s * pot φ z * j z = s * (j z * pot φ z)
    ring
  obtain ⟨B, hB, rfl⟩ := hS
  have hΦ : Measurable fun (h : Fld quantumStrip) (j : Test quantumStrip) => X j h :=
    measurable_pi_iff.2 fun j => measurable_pair j
  have hΦm : Measurable fun (h : Fld quantumStrip) (j : Test quantumStrip) => X j h + m j :=
    measurable_pi_iff.2 fun j => (measurable_pair j).add_const _
  have h1 : G.map (fun (h : Fld quantumStrip) (j : Test quantumStrip) => X j h) B = 0 := by
    rw [Measure.map_apply hΦ hB]; exact h0
  have h2 := hac h1
  rw [Measure.map_apply hΦm hB] at h2
  refine measure_mono_null (fun h hh => ?_) h2
  have e : (fun j : Test quantumStrip => X j h + m j)
      = fun j => (h + regular quantumStrip (s • pot φ)) j := funext fun j => (hreg h j).symm
  rw [mem_preimage, e]
  exact hh

end Law

end IGBlueprint.N765
