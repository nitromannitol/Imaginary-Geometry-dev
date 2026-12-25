import Mathlib

/-!
# Fourier inversion for finite measures

A finite measure on a Euclidean space whose Fourier transform is integrable has a continuous density, the inverse Fourier transform.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal Real RealInnerProductSpace SchwartzMap

namespace MoT.Weld.StableDensity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Against Schwartz functions the measure is the inverse Fourier transform of its transform. -/
theorem integral_schwartz (μ : Measure V) [IsFiniteMeasure μ] (φ : V → ℂ) (hφ : ∀ ξ, φ ξ = ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ)
    (hi : Integrable φ) (f : 𝓢(V, ℂ)) : ∫ x, f x ∂μ = ∫ x, f x * 𝓕⁻ φ x := by
  set k : 𝓢(V, ℂ) := 𝓕⁻ f with hk
  have hL : Continuous fun p : V × V => innerₗ V p.1 p.2 := continuous_inner
  have hL' : Continuous fun p : V × V => (-innerₗ V) p.1 p.2 := (continuous_inner (𝕜 := ℝ) (E := V)).neg
  have h1 : ∀ x, f x = VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) k x := fun x => by
    have : (𝓕 k : 𝓢(V, ℂ)) = f := by rw [hk]; exact FourierTransform.fourier_fourierInv_eq f
    have h2 : (𝓕 k : 𝓢(V, ℂ)) x = f x := by rw [this]
    rw [← h2, SchwartzMap.fourier_coe]
    rfl
  have a := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := μ) (f := (k : V → ℂ)) (g := fun _ => (1 : ℂ))
    (L := innerₗ V) Real.continuous_fourierChar hL k.integrable (integrable_const _)
  have b := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (f := (f : V → ℂ)) (g := φ)
    (L := -innerₗ V) Real.continuous_fourierChar hL' f.integrable hi
  have c : ∀ ξ, VectorFourier.fourierIntegral 𝐞 μ (innerₗ V).flip (fun _ => (1 : ℂ)) ξ = φ ξ := fun ξ => by
    rw [hφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [Circle.smul_def, real_inner_comm]
  have d : ∀ ξ, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ V) (f : V → ℂ) ξ = k ξ := fun ξ => by
    rw [hk, SchwartzMap.fourierInv_coe]
    rfl
  have e : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ V).flip φ x = 𝓕⁻ φ x := fun x => by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  simp only [c, smul_eq_mul, mul_one, ← h1] at a
  simp only [d, e, smul_eq_mul] at b
  exact a.trans b

/-- For real smooth functions with compact support. -/
theorem integral_smooth (μ : Measure V) [IsFiniteMeasure μ] (φ : V → ℂ) (hφ : ∀ ξ, φ ξ = ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ)
    (hi : Integrable φ) (hc : Continuous (𝓕⁻ φ)) (f : V → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    ∫ x, f x ∂μ = ∫ x, f x * (𝓕⁻ φ x).re := by
  have h1 : HasCompactSupport fun x => (f x : ℂ) := hs.comp_left (g := Complex.ofReal) rfl
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x => (f x : ℂ) := Complex.ofRealCLM.contDiff.comp hf
  have h := integral_schwartz μ φ hφ hi (h1.toSchwartzMap h2)
  have hi2 : Integrable fun x => (f x : ℂ) * 𝓕⁻ φ x :=
    ((Complex.continuous_ofReal.comp hf.continuous).mul hc).integrable_of_hasCompactSupport h1.mul_right
  have h3 : ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) * 𝓕⁻ φ x := by
    rw [← integral_complex_ofReal]
    exact h
  have h4 := congrArg Complex.re h3
  rw [Complex.ofReal_re] at h4
  rw [h4]
  have h5 := integral_re hi2
  rw [show (∫ x, (f x : ℂ) * 𝓕⁻ φ x).re = RCLike.re (∫ x, (f x : ℂ) * 𝓕⁻ φ x) from rfl, ← h5]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

/-- **Inversion.** -/
theorem eq_withDensity (μ : Measure V) [IsFiniteMeasure μ] (φ : V → ℂ) (hφ : ∀ ξ, φ ξ = ∫ x, (𝐞 (-⟪x, ξ⟫) : ℂ) ∂μ)
    (hi : Integrable φ) (hc : Continuous (𝓕⁻ φ)) : μ = volume.withDensity fun x => ENNReal.ofReal (𝓕⁻ φ x).re := by
  set g : V → ℝ := fun x => (𝓕⁻ φ x).re with hg
  have hgc : Continuous g := Complex.continuous_re.comp hc
  have key := integral_smooth μ φ hφ hi hc
  -- the density is nonnegative
  have hpos : ∀ x, 0 ≤ g x := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨f, f1, f2, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) ((isOpen_lt hgc continuous_const).mem_nhds hx)
    have h1 : 0 ≤ ∫ y, f y ∂μ := integral_nonneg fun y => (f4 (mem_range_self y)).1
    rw [key f f3 f2] at h1
    have h2 : ∀ y, 0 ≤ -(f y * g y) := fun y => by
      by_cases hy : f y = 0
      · simp [hy]
      · have : g y < 0 := f1 (subset_tsupport _ hy)
        have := mul_nonneg (f4 (mem_range_self y)).1 (neg_nonneg.2 this.le)
        linarith
    have h3 : 0 < ∫ y, -(f y * g y) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) (f3.continuous.mul hgc).neg (f2.mul_right).neg h2 ?_
      rw [f5, one_mul]
      exact (neg_pos.2 hx).ne'
    rw [integral_neg] at h3
    linarith
  have hlf : IsLocallyFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (g x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hgc
  have hK : ∀ K : Set V, IsCompact K → μ K = (volume.withDensity fun x => ENNReal.ofReal (g x)) K := by
    intro K hK
    obtain ⟨δ, δpos, hδ⟩ : ∃ δ, 0 < δ ∧ IsCompact (Metric.cthickening δ K) := ⟨1, one_pos, hK.cthickening⟩
    obtain ⟨u, -, u_pos, u_lim⟩ : ∃ u, StrictAnti u ∧ (∀ n : ℕ, u n ∈ Ioo 0 δ) ∧ Tendsto u atTop (𝓝 0) :=
      exists_seq_strictAnti_tendsto' δpos
    have : ∀ n : ℕ, ∃ f : V → ℝ, Function.support f = Metric.thickening (u n) K ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ range f ⊆ Icc 0 1 ∧
        K = {x | f x = 1} := fun n => by
      obtain ⟨f, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) (Metric.isOpen_thickening (δ := u n) (E := K))
        hK.isClosed (Metric.self_subset_thickening (u_pos n).1 K)
      exact ⟨f, h3, h1, h2, by ext x; exact h4 x⟩
    choose f f1 f2 f3 f4 using this
    have fc : ∀ n, HasCompactSupport (f n) := fun n => by
      refine HasCompactSupport.of_support_subset_isCompact hδ ?_
      rw [f1]
      exact (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono (u_pos n).2.le _)
    have f0 : ∀ n x, 0 ≤ f n x := fun n x => (f3 n (mem_range_self x)).1
    have f01 : ∀ n x, f n x ≤ 1 := fun n x => (f3 n (mem_range_self x)).2
    have lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (K.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ K
      · have : ∀ n, f n x = 1 := fun n => by rw [f4 n] at hx; exact hx
        simp [this, hx]
      · rw [indicator_of_notMem hx]
        have h1 : ∀ᶠ n in atTop, x ∉ Metric.thickening (u n) K := by
          have h2 : 0 < Metric.infEDist x K := by
            rw [pos_iff_ne_zero, Ne, ← Metric.mem_closure_iff_infEDist_zero, hK.isClosed.closure_eq]
            exact hx
          have h3 : Tendsto (fun n => ENNReal.ofReal (u n)) atTop (𝓝 0) := by
            simpa using ENNReal.tendsto_ofReal u_lim
          filter_upwards [h3.eventually (gt_mem_nhds h2)] with n hn hx'
          exact absurd (Metric.mem_thickening_iff_infEDist_lt.1 hx') (not_lt.2 hn.le)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h1] with n hn
        rw [← f1 n] at hn
        exact (Function.notMem_support.1 hn).symm
    have l1 : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, K.indicator (fun _ => (1 : ℝ)) x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (f2 n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall lim)
      rw [Real.norm_of_nonneg (f0 n x)]
      exact f01 n x
    have l2 : Tendsto (fun n => ∫ x, f n x * g x) atTop (𝓝 (∫ x, K.indicator (fun _ => (1 : ℝ)) x * g x)) := by
      refine tendsto_integral_of_dominated_convergence ((Metric.cthickening δ K).indicator g)
        (fun n => ((f2 n).continuous.mul hgc).aestronglyMeasurable)
        ((hgc.continuousOn.integrableOn_compact hδ).integrable_indicator hδ.measurableSet)
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => (lim x).mul_const _)
      rw [Real.norm_of_nonneg (mul_nonneg (f0 n x) (hpos x))]
      by_cases hx : x ∈ Metric.cthickening δ K
      · rw [indicator_of_mem hx]
        exact mul_le_of_le_one_left (hpos x) (f01 n x)
      · rw [indicator_of_notMem hx]
        have : f n x = 0 := by
          refine Function.notMem_support.1 fun h => hx ?_
          rw [f1] at h
          exact Metric.cthickening_mono (u_pos n).2.le _ (Metric.thickening_subset_cthickening _ _ h)
        simp [this]
    have l3 := tendsto_nhds_unique l1 (l2.congr fun n => (key (f n) (f2 n) (fc n)).symm)
    rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at l3
    have l4 : ∫ x, K.indicator (fun _ => (1 : ℝ)) x * g x = ∫ x in K, g x := by
      rw [← integral_indicator hK.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K <;> simp [hx]
    rw [l4] at l3
    rw [withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal (hgc.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall hpos), ← l3, ofReal_measureReal]
  refine Measure.OuterRegular.ext_isOpen fun U hU => ?_
  rw [hU.measure_eq_iSup_isCompact, hU.measure_eq_iSup_isCompact]
  exact iSup_congr fun K => iSup_congr fun _ => iSup_congr fun h => hK K h

end MoT.Weld.StableDensity
