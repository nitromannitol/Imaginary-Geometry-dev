import IGBlueprint.ContourCells
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N42_1WordField

/-! Node 34.4, `bandNoise`, the last step of `noise_split`: if the disk field, given the
walls, is the plain Gaussian field shifted by a mean which is a function of the walls,
and if its law without the condition is already the plain one, then the mean vanishes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- A shift which vanishes on the countably many generating tests does not change a
law on the fields of the half plane. -/
theorem map_add_eq_of_gen (μ : Measure HField) (m : HField)
    (hm : ∀ j, m (LQGMetric.distGen hWin j) = 0) : μ.map (fun g => g + m) = μ := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (N25_2.measurable_add_fld m) hB]
  rw [LQGMetric.distOn_measurableSpace_eq_comap] at hB
  obtain ⟨S, _, rfl⟩ := hB
  congr 1
  ext g
  have e : (fun j => (g + m) (LQGMetric.distGen hWin j))
      = fun j => g (LQGMetric.distGen hWin j) := by
    funext j
    rw [ContinuousLinearMap.add_apply, hm j, add_zero]
  simp only [mem_preimage, e]

/-- A real number whose multiples by one and by `√2` both have cosine one is zero. -/
theorem eq_zero_of_cos_eq_one {x : ℝ} (h1 : Real.cos x = 1)
    (h2 : Real.cos (Real.sqrt 2 * x) = 1) : x = 0 := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 h2
  by_contra hx
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    exact hx (by rw [← hn, h, zero_mul])
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  have e : Real.sqrt 2 * (n : ℝ) = m := by
    apply mul_right_cancel₀ h2pi
    rw [mul_assoc, hn, hm]
  refine irrational_sqrt_two ⟨(m : ℚ) / n, ?_⟩
  push_cast
  rw [← e, mul_div_cancel_right₀ _ hn0]

/-- A random shift of a law which leaves the mixture unchanged is zero: the condition
disappears from the disintegration. -/
theorem given_of_shift {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {J : Measure Ω}
    [IsFiniteMeasure J] {G : Ω → X} {F : Ω → HField} {μ : Measure HField}
    [IsProbabilityMeasure μ] {M : X → HField} (hM : Measurable M)
    (h : Given J G F (fun q => μ.map (fun g => g + M q)))
    (hlaw : J.map F = J univ • μ)
    (hne : ∀ φ : HTest, ∫ g, cis (g φ) ∂μ ≠ 0) :
    Given J G F (fun _ => μ) := by
  obtain ⟨hG, hF, _, _, hrect⟩ := h
  set G' := hG.mk G with hG'
  have hG'm : Measurable G' := hG.measurable_mk
  have hGG : G =ᵐ[J] G' := hG.ae_eq_mk
  set T : X × HField → X × HField := fun p => (p.1, p.2 + M p.1) with hT
  have hTm : Measurable T := by
    refine measurable_fst.prodMk (LQGMetric.measurable_distOn_iff.2 fun φ => ?_)
    change Measurable fun p : X × HField => p.2 φ + M p.1 φ
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add
      ((LQGMetric.measurable_distOn_apply φ).comp (hM.comp measurable_fst))
  have hsec : ∀ (q : X) (B : Set HField), MeasurableSet B →
      μ.map (fun g => g + M q) B = μ (Prod.mk q ⁻¹' (T ⁻¹' (univ ×ˢ B))) := by
    intro q B hB
    rw [Measure.map_apply (N25_2.measurable_add_fld _) hB]
    congr 1
    ext g
    simp [hT]
  have hjoint : J.map (fun ω => (G' ω, F ω)) = ((J.map G').prod μ).map T := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply_of_aemeasurable (hG'm.aemeasurable.prodMk hF) (hA.prod hB),
      Measure.map_apply hTm (hA.prod hB), Measure.prod_apply (hTm (hA.prod hB))]
    have hsec' : ∀ q, μ (Prod.mk q ⁻¹' (T ⁻¹' (A ×ˢ B)))
        = A.indicator (fun q => μ.map (fun g => g + M q) B) q := by
      intro q
      by_cases hq : q ∈ A
      · rw [indicator_of_mem hq, Measure.map_apply (N25_2.measurable_add_fld _) hB]
        congr 1
        ext g
        simp [hT, hq]
      · rw [indicator_of_notMem hq]
        refine measure_mono_null (fun g hg => ?_) measure_empty
        exact (hq hg.1).elim
    have hmeas : Measurable fun q => μ.map (fun g => g + M q) B := by
      simp_rw [fun q => hsec q B hB]
      exact measurable_measure_prodMk_left (hTm (MeasurableSet.univ.prod hB))
    rw [lintegral_congr hsec', lintegral_indicator hA, setLIntegral_map hA hmeas hG'm]
    have h1 : (fun ω => (G' ω, F ω)) ⁻¹' (A ×ˢ B) =ᵐ[J] {ω | G ω ∈ A ∧ F ω ∈ B} := by
      filter_upwards [hGG] with ω e
      show ((G' ω, F ω) ∈ A ×ˢ B) = (G ω ∈ A ∧ F ω ∈ B)
      rw [e, mem_prod]
    have h2 : G ⁻¹' A =ᵐ[J] G' ⁻¹' A := by
      filter_upwards [hGG] with ω e
      show (G ω ∈ A) = (G' ω ∈ A)
      rw [e]
    rw [measure_congr h1, hrect A B hA hB, Measure.restrict_congr_set h2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hGG] with ω e
    rw [e]
  have hcis : ∀ φ : HTest, Measurable fun g : HField => cis (g φ) := by
    intro φ
    unfold cis
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)).mul_const _)
  have hnorm : ∀ u : ℝ, ‖cis u‖ = 1 := fun u => by
    unfold cis
    exact Complex.norm_exp_ofReal_mul_I u
  have hadd : ∀ u v : ℝ, cis (u + v) = cis u * cis v := fun u v => by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hkey : ∀ φ : HTest, ∀ᵐ ω ∂J, Real.cos (M (G' ω) φ) = 1 := by
    intro φ
    have hcm : Measurable fun q => cis (M q φ) := (hcis φ).comp hM
    have hcG : Integrable (fun ω => cis (M (G' ω) φ)) J :=
      Integrable.of_bound (hcm.comp hG'm).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (hnorm _).le)
    have ha : ∫ ω, cis (F ω φ) ∂J = (J.real univ : ℂ) * ∫ g, cis (g φ) ∂μ := by
      rw [← integral_map (f := fun g : HField => cis (g φ)) hF
        (hcis φ).aestronglyMeasurable, hlaw, integral_smul_measure, Complex.real_smul]
      rfl
    have hb : ∫ ω, cis (F ω φ) ∂J
        = (∫ g, cis (g φ) ∂μ) * ∫ ω, cis (M (G' ω) φ) ∂J := by
      have hf : Measurable fun p : X × HField => cis (p.2 φ) := (hcis φ).comp measurable_snd
      have e1 : ∫ ω, cis (F ω φ) ∂J
          = ∫ p, cis (p.2 φ) ∂(J.map (fun ω => (G' ω, F ω))) :=
        (integral_map (f := fun p : X × HField => cis (p.2 φ))
          (hG'm.aemeasurable.prodMk hF) hf.aestronglyMeasurable).symm
      have e2 : ∫ p, cis (p.2 φ) ∂(((J.map G').prod μ).map T)
          = ∫ p, cis (M p.1 φ) * cis (p.2 φ) ∂((J.map G').prod μ) := by
        rw [integral_map hTm.aemeasurable hf.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        show cis ((p.2 + M p.1) φ) = cis (M p.1 φ) * cis (p.2 φ)
        rw [ContinuousLinearMap.add_apply, add_comm, hadd]
      rw [e1, hjoint, e2, integral_prod_mul (fun q => cis (M q φ)) (fun g : HField => cis (g φ)),
        integral_map hG'm.aemeasurable hcm.aestronglyMeasurable, mul_comm]
    have e : ∫ ω, cis (M (G' ω) φ) ∂J = (J.real univ : ℂ) := by
      apply mul_left_cancel₀ (hne φ)
      rw [← hb, ha, mul_comm]
    have hcos : ∀ u : ℝ, (cis u).re = Real.cos u := fun u => by
      unfold cis
      exact Complex.exp_ofReal_mul_I_re u
    have hci : Integrable (fun ω => Real.cos (M (G' ω) φ)) J :=
      hcG.re.congr (ae_of_all _ fun ω => hcos _)
    have h0 : ∫ ω, (1 - Real.cos (M (G' ω) φ)) ∂J = 0 := by
      have h1 : ∫ ω, Real.cos (M (G' ω) φ) ∂J = J.real univ := by
        have h2 := integral_re hcG
        rw [e] at h2
        simpa [hcos] using h2
      rw [integral_sub (integrable_const _) hci, h1, integral_const, smul_eq_mul, mul_one,
        sub_self]
    have h3 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ω => sub_nonneg.2 (Real.cos_le_one _))
      ((integrable_const _).sub hci)).1 h0
    filter_upwards [h3] with ω hω
    exact (sub_eq_zero.1 hω).symm
  have hzero : ∀ᵐ ω ∂J, ∀ j, M (G' ω) (LQGMetric.distGen hWin j) = 0 := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hkey (LQGMetric.distGen hWin j),
      hkey (Real.sqrt 2 • LQGMetric.distGen hWin j)] with ω h1 h2
    rw [map_smul, smul_eq_mul] at h2
    exact eq_zero_of_cos_eq_one h1 h2
  refine ⟨hG, hF, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩
  rw [hrect A B hA hB]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hzero, hGG] with ω h1 e
  show μ.map (fun g => g + M (G ω)) B = μ B
  rw [e, map_add_eq_of_gen μ _ h1]

/-- The plain law is a probability law. -/
theorem plain_isProbability (K : ℝ) : IsProbabilityMeasure (plainHeights K).law ∧
    ∀ φ : HTest, ∫ g, cis (g φ) ∂(plainHeights K).law ≠ 0 := by
  have valid : (plainHeights K).valid := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa [plainHeights] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [Iio_mem_nhds h] with z hz
      have hz' : z < 0 := hz
      simp [plainHeights, hz', h]
    · filter_upwards [Ioi_mem_nhds h] with z hz
      have hz' : ¬ z < 0 := not_lt.2 (le_of_lt hz)
      simp [plainHeights, hz', not_lt.2 h.le]
  have hm := N42_1WordField.steps_mean_spec valid
  have hloc : LocallyIntegrableOn (plainHeights K).mean (points hWin) :=
    hm.1.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
  have hZ : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  have hp : IsProbabilityMeasure (plainHeights K).law :=
    N25_2.isProbabilityMeasure_gffLaw hZ hloc
  refine ⟨hp, fun φ => ?_⟩
  have hG := N25_2.isZeroBoundaryGFF_gffLaw hZ hloc
  set r : HField := regular hWin (plainHeights K).mean with hr
  set X : HField → ℝ := fun g => (g - r) φ with hX
  have hXm : Measurable X := hG.process.measurable φ
  have hgauss : HasGaussianLaw X (plainHeights K).law := hG.process.gaussian.hasGaussianLaw_eval φ
  haveI := hgauss.isGaussian_map
  have h1 : ∫ g, cis (X g) ∂(plainHeights K).law
      = charFun ((plainHeights K).law.map X) 1 := by
    rw [charFun_apply_real, integral_map hXm.aemeasurable
      (by fun_prop : Measurable fun x : ℝ => Complex.exp ((1:ℝ) * x * Complex.I)).aestronglyMeasurable]
    simp only [cis, Complex.ofReal_one, one_mul]
  have h2 : ∫ g, cis (g φ) ∂(plainHeights K).law
      = cis (r φ) * ∫ g, cis (X g) ∂(plainHeights K).law := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    show cis (g φ) = cis (r φ) * cis ((g - r) φ)
    unfold cis
    rw [← Complex.exp_add, ContinuousLinearMap.sub_apply]
    push_cast
    ring_nf
  rw [h2, h1, IsGaussian.charFun_eq']
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

end IGBlueprint.Lib.N34_4

end
