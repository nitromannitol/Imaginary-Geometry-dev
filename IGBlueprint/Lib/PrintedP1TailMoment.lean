import IGBlueprint.Lib.PrintedP1UpTo

/-!
# The second moment of the change of a conditional mean

Two records, the first a function of the second, and a variable whose conditional law given each record
is Gaussian. On an event read from the first record, the mean square of the change of the conditional
mean is the mean of the drop of the conditional variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint IGBlueprint.Lib

/-- The conditional law given a record, from the conditional characteristic function. -/
theorem law_of_chars {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Z} (hH : Measurable H) {X M v : Ω → ℝ} (hX : Measurable X)
    (hv : ∀ x, 0 ≤ v x)
    (hchar : ∀ q : ℚ, P[fun x => cis ((q : ℝ) * X x)|readSigma P H] =ᵐ[P]
      fun x => charGaussian ((q : ℝ) * M x) ((q : ℝ) ^ 2 * v x)) :
    ∀ᵐ x ∂P, condDistrib X H P (H x) = gaussianReal (M x) (v x).toNNReal := by
  have hcis : Continuous cis := IGBlueprint.Lib.N22_1Fin.continuous_cis
  have hlaw : ∀ q : ℚ, ∀ᵐ x ∂P, (∫ y, cis ((q : ℝ) * y) ∂condDistrib X H P (H x)) =
      charGaussian ((q : ℝ) * M x) ((q : ℝ) ^ 2 * v x) := fun q => by
    have h := IGBlueprint.Lib.N21_2.condExp_readSigma_condDistrib (P := P) hH hX.aemeasurable
      (f := fun y : ℝ => cis ((q : ℝ) * y))
      (hcis.measurable.comp (measurable_const_mul _))
      (fun y => (IGBlueprint.Lib.N22_1Fin.norm_cis _).le)
    exact h.symm.trans (hchar q)
  filter_upwards [ae_all_iff.2 hlaw] with x hx
  have h := IGBlueprint.Lib.N21_2.gaussian_of_rational_chars
    (μ := condDistrib X H P (H x)) (X := id) measurable_id (M x) (v x) (hv x) hx
  rwa [Measure.map_id] at h

theorem lintegral_sq_gaussian (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal ((y - μ) ^ 2) ∂gaussianReal μ v = v := by
  have h := (memLp_id_gaussianReal (μ := μ) (v := v) 2).ofReal_variance_eq
  rw [variance_id_gaussianReal, ENNReal.ofReal_coe_nnreal] at h
  rw [h, evariance_eq_lintegral_ofReal]
  simp only [id_eq, integral_id_gaussianReal]

/-- The mean is a function of the record, and the centred variable has the mean square `v`. -/
theorem centred_of_chars {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Z} (hH : Measurable H) {X M v : Ω → ℝ} (hX : Measurable X)
    (hv : ∀ x, 0 ≤ v x)
    (hchar : ∀ q : ℚ, P[fun x => cis ((q : ℝ) * X x)|readSigma P H] =ᵐ[P]
      fun x => charGaussian ((q : ℝ) * M x) ((q : ℝ) ^ 2 * v x)) {K : ℝ} (hK : ∀ᵐ x ∂P, v x ≤ K) :
    ∃ m : Z → ℝ, Measurable m ∧ M =ᵐ[P] (fun x => m (H x)) ∧ Integrable v P ∧
      MemLp (fun x => X x - m (H x)) 2 P ∧
      (∀ S : Set Z, MeasurableSet S →
        ∫ x in H ⁻¹' S, (X x - m (H x)) ^ 2 ∂P = ∫ x in H ⁻¹' S, v x ∂P) ∧
      ∀ g : Z → ℝ, Measurable g → Integrable (fun x => g (H x) * (X x - m (H x))) P →
        ∫ x, g (H x) * (X x - m (H x)) ∂P = 0 := by
  have hlaw := law_of_chars hH hX hv hchar
  set κ := condDistrib X H P with hκ
  set m : Z → ℝ := fun z => ∫ y, y ∂κ z with hm
  have mm : Measurable m :=
    (stronglyMeasurable_id.integral_kernel (κ := κ)).measurable
  have hMm : M =ᵐ[P] fun x => m (H x) := by
    filter_upwards [hlaw] with x hx
    simp only [hm, hx, integral_id_gaussianReal]
  -- transfer of a nonnegative integral to the conditional law
  have transfer : ∀ F : Z × ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (H x, X x) ∂P = ∫⁻ x, (∫⁻ y, F (H x, y) ∂κ (H x)) ∂P := fun F hF => by
    have e : (P.map H) ⊗ₘ κ = P.map fun x => (H x, X x) := compProd_map_condDistrib hH.aemeasurable hX.aemeasurable
    rw [← lintegral_map hF (hH.prodMk hX), ← e, Measure.lintegral_compProd hF,
      lintegral_map (hF.lintegral_kernel_prod_right') hH]
  have second : ∀ S : Set Z, MeasurableSet S →
      ∫⁻ x in H ⁻¹' S, ENNReal.ofReal ((X x - m (H x)) ^ 2) ∂P
        = ∫⁻ x in H ⁻¹' S, ENNReal.ofReal (v x) ∂P := fun S hS => by
    set F : Z × ℝ → ℝ≥0∞ := fun p => S.indicator (fun _ => 1) p.1 * ENNReal.ofReal ((p.2 - m p.1) ^ 2)
      with hF
    have mF : Measurable F :=
      ((measurable_const.indicator hS).comp measurable_fst).mul
        (((measurable_snd.sub (mm.comp measurable_fst)).pow_const 2).ennreal_ofReal)
    have ind : ∀ f : Ω → ℝ≥0∞, ∫⁻ x in H ⁻¹' S, f x ∂P
        = ∫⁻ x, S.indicator (fun _ => 1) (H x) * f x ∂P := fun f => by
      rw [← lintegral_indicator (hH hS)]
      refine lintegral_congr fun x => ?_
      by_cases h : H x ∈ S <;> simp [h]
    rw [ind, ind, show (fun x => S.indicator (fun _ => (1 : ℝ≥0∞)) (H x)
      * ENNReal.ofReal ((X x - m (H x)) ^ 2)) = fun x => F (H x, X x) from rfl, transfer F mF]
    refine lintegral_congr_ae ?_
    filter_upwards [hlaw, hMm] with x hx hx'
    have hg : ∫⁻ y, ENNReal.ofReal ((y - m (H x)) ^ 2) ∂κ (H x) = ENNReal.ofReal (v x) := by
      rw [hx, ← hx', lintegral_sq_gaussian]
      rfl
    simp only [hF]
    rw [lintegral_const_mul _ (by fun_prop), hg]
  have av : AEMeasurable v P := by
    have e : v =ᵐ[P] fun x => (∫⁻ y, ENNReal.ofReal ((y - m (H x)) ^ 2) ∂κ (H x)).toReal := by
      filter_upwards [hlaw, hMm] with x hx hx'
      rw [hx, ← hx', lintegral_sq_gaussian, ENNReal.coe_toReal, Real.coe_toNNReal _ (hv x)]
    refine AEMeasurable.congr (Measurable.aemeasurable ?_) e.symm
    have mF : Measurable fun p : Z × ℝ => ENNReal.ofReal ((p.2 - m p.1) ^ 2) :=
      ((measurable_snd.sub (mm.comp measurable_fst)).pow_const 2).ennreal_ofReal
    exact (mF.lintegral_kernel_prod_right' (κ := κ)).ennreal_toReal.comp hH
  have iv : Integrable v P := by
    refine Integrable.of_bound av.aestronglyMeasurable K ?_
    filter_upwards [hK] with x hx
    rwa [Real.norm_of_nonneg (hv x)]
  have mY : Measurable fun x => X x - m (H x) := hX.sub (mm.comp hH)
  have i2 : Integrable (fun x => (X x - m (H x)) ^ 2) P := by
    refine ⟨(mY.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    have h := second univ MeasurableSet.univ
    rw [preimage_univ, Measure.restrict_univ] at h
    rw [h]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hv)).1 iv.2
  have Y2 : MemLp (fun x => X x - m (H x)) 2 P :=
    (memLp_two_iff_integrable_sq mY.aestronglyMeasurable).2 i2
  refine ⟨m, mm, hMm, iv, Y2, fun S hS => ?_, fun g hg hi => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
        (mY.pow_const 2).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hv) iv.1.restrict, second S hS]
  · have mf : Measurable fun p : Z × ℝ => g p.1 * (p.2 - m p.1) :=
      (hg.comp measurable_fst).mul (measurable_snd.sub (mm.comp measurable_fst))
    have h := condExp_prod_ae_eq_integral_condDistrib (μ := P) (X := H) (Y := X)
      (f := fun p : Z × ℝ => g p.1 * (p.2 - m p.1)) hH hX.aemeasurable mf.stronglyMeasurable hi
    rw [← integral_condExp hH.comap_le, integral_congr_ae h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hlaw, hMm] with x hx hx'
    change (∫ y, g (H x) * (y - m (H x)) ∂κ (H x)) = 0
    have i1 : Integrable (fun y : ℝ => y) (gaussianReal (M x) (v x).toNNReal) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [integral_const_mul, hx, integral_sub i1 (integrable_const _), integral_id_gaussianReal,
      integral_const, ← hx']
    simp

/-- On an event read from the first record, the mean square of the change of the conditional mean is
at most the drop of the conditional variance. -/
theorem sq_mean_drop {Ω Z1 Z2 : Type} [MeasurableSpace Ω] [MeasurableSpace Z1] [MeasurableSpace Z2]
    {P : Measure Ω} [IsProbabilityMeasure P] {H1 : Ω → Z1} {H2 : Ω → Z2} (hH1 : Measurable H1)
    (hH2 : Measurable H2) {ψ : Z2 → Z1} (hψ : Measurable ψ) (h12 : ∀ᵐ x ∂P, H1 x = ψ (H2 x))
    {X M1 M2 v1 v2 : Ω → ℝ} (hX : Measurable X) (hv1 : ∀ x, 0 ≤ v1 x) (hv2 : ∀ x, 0 ≤ v2 x)
    (c1 : ∀ q : ℚ, P[fun x => cis ((q : ℝ) * X x)|readSigma P H1] =ᵐ[P]
      fun x => charGaussian ((q : ℝ) * M1 x) ((q : ℝ) ^ 2 * v1 x))
    (c2 : ∀ q : ℚ, P[fun x => cis ((q : ℝ) * X x)|readSigma P H2] =ᵐ[P]
      fun x => charGaussian ((q : ℝ) * M2 x) ((q : ℝ) ^ 2 * v2 x))
    {K C : ℝ} (b1 : ∀ᵐ x ∂P, v1 x ≤ K) (b2 : ∀ᵐ x ∂P, v2 x ≤ K) {S : Set Z1}
    (hS : MeasurableSet S) (hd : ∀ᵐ x ∂P, H1 x ∈ S → v1 x ≤ v2 x + C) :
    ∫⁻ x in H1 ⁻¹' S, ENNReal.ofReal ((M2 x - M1 x) ^ 2) ∂P
      ≤ ENNReal.ofReal C * P (H1 ⁻¹' S) := by
  obtain ⟨m1, mm1, e1, iv1, Y1, s1, -⟩ := centred_of_chars hH1 hX hv1 c1 b1
  obtain ⟨m2, mm2, e2, iv2, Y2, s2, o2⟩ := centred_of_chars hH2 hX hv2 c2 b2
  set S' : Set Z2 := ψ ⁻¹' S with hS'
  have mS' : MeasurableSet S' := hψ hS
  have sets : (H1 ⁻¹' S : Set Ω) =ᵐ[P] (H2 ⁻¹' S' : Set Ω) := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [h12] with x hx
    simp only [hS', mem_preimage, hx]
  set D : Ω → ℝ := fun x => m2 (H2 x) - m1 (ψ (H2 x)) with hD
  set Y : Ω → ℝ := fun x => X x - m2 (H2 x) with hY
  have mD : Measurable D := (mm2.comp hH2).sub (mm1.comp (hψ.comp hH2))
  have split : (fun x => X x - m1 (H1 x)) =ᵐ[P] fun x => Y x + D x := by
    filter_upwards [h12] with x hx
    simp only [hx, hY, hD]
    ring
  have D2 : MemLp D 2 P := by
    refine (Y1.sub Y2).ae_eq ?_
    filter_upwards [split] with x hx
    simp only [Pi.sub_apply, hx, hY]
    ring
  have iYY : Integrable (fun x => Y x ^ 2) P := Y2.integrable_sq
  have iDD : Integrable (fun x => D x ^ 2) P := D2.integrable_sq
  have iYD : Integrable (fun x => D x * Y x) P := D2.integrable_mul Y2
  have cross : ∫ x in H2 ⁻¹' S', D x * Y x ∂P = 0 := by
    set g : Z2 → ℝ := S'.indicator fun z => m2 z - m1 (ψ z) with hg
    have mg : Measurable g := (mm2.sub (mm1.comp hψ)).indicator mS'
    have e : (fun x => g (H2 x) * Y x) = (H2 ⁻¹' S').indicator fun x => D x * Y x := by
      funext x
      by_cases h : H2 x ∈ S'
      · rw [indicator_of_mem (show x ∈ H2 ⁻¹' S' from h)]
        simp only [hg, indicator_of_mem h, hD]
      · rw [indicator_of_notMem (show x ∉ H2 ⁻¹' S' from h)]
        simp only [hg, indicator_of_notMem h, zero_mul]
    have := o2 g mg (by
      change Integrable (fun x => g (H2 x) * Y x) P
      rw [e]
      exact iYD.indicator (hH2 mS'))
    change ∫ x, g (H2 x) * Y x ∂P = 0 at this
    rwa [e, integral_indicator (hH2 mS')] at this
  have key : ∫ x in H2 ⁻¹' S', D x ^ 2 ∂P
      = ∫ x in H1 ⁻¹' S, v1 x ∂P - ∫ x in H1 ⁻¹' S, v2 x ∂P := by
    have a : ∫ x in H1 ⁻¹' S, v1 x ∂P = ∫ x in H2 ⁻¹' S', (Y x + D x) ^ 2 ∂P := by
      rw [← s1 S hS, ← setIntegral_congr_set sets]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [split] with x hx
      rw [hx]
    have b : ∫ x in H1 ⁻¹' S, v2 x ∂P = ∫ x in H2 ⁻¹' S', Y x ^ 2 ∂P := by
      rw [setIntegral_congr_set sets, ← s2 S' mS']
    have e : (fun x => (Y x + D x) ^ 2) = fun x => Y x ^ 2 + 2 * (D x * Y x) + D x ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => 2 * (D x * Y x)) P := iYD.const_mul 2
    have i2 : Integrable (fun x => Y x ^ 2 + 2 * (D x * Y x)) P := iYY.add i1
    rw [a, b, e, integral_add i2.integrableOn iDD.integrableOn,
      integral_add iYY.integrableOn i1.integrableOn, integral_const_mul, cross]
    ring
  have le : ∫ x in H1 ⁻¹' S, v1 x ∂P - ∫ x in H1 ⁻¹' S, v2 x ∂P ≤ C * P.real (H1 ⁻¹' S) := by
    rw [← integral_sub iv1.integrableOn iv2.integrableOn]
    have h : ∫ x in H1 ⁻¹' S, (v1 x - v2 x) ∂P ≤ ∫ _ in H1 ⁻¹' S, C ∂P := by
      refine integral_mono_ae (iv1.sub iv2).integrableOn (integrable_const _) ?_
      refine (ae_restrict_iff' (hH1 hS)).2 ?_
      filter_upwards [hd] with x hx hxS
      have := hx hxS
      linarith
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h
  have same : ∫⁻ x in H1 ⁻¹' S, ENNReal.ofReal ((M2 x - M1 x) ^ 2) ∂P
      = ∫⁻ x in H2 ⁻¹' S', ENNReal.ofReal (D x ^ 2) ∂P := by
    rw [setLIntegral_congr sets]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [e1, e2, h12] with x h1 h2 hx
    simp only [hD, h1, h2, hx]
  rw [same, ← ofReal_integral_eq_lintegral_ofReal iDD.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _), key]
  refine (ENNReal.ofReal_le_ofReal le).trans_eq ?_
  rw [ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]

end IGBlueprint.PrintedIV.Tail
