import IGBlueprint.Lib.N51_1FinInd

/-!
# Node 51.1: the conditional law given the record and the other side

`given_off`: if `X'` is read from the record `Z` and the readings on the side `B`, then its conditional law given the record and the
readings on the side `A` is its conditional law given the record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N32_3Fin (Parts)
open IGBlueprint.Lib.N25_3Fin (wt norm_wt)

variable {Ω X Y ι : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {U : Window} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- The conditional probability from the kernel. -/
theorem given_ce {Z : Ω → X} (hZ : Measurable Z) {X' : Ω → Y} {K : X → Measure Y} (h : Given P Z X' K) {T : Set Y} (hT : MeasurableSet T)
    {E : Set Ω} (hE : MeasurableSet E) (hEe : ∀ᵐ x ∂P, x ∈ E ↔ X' x ∈ T) :
    P[wt E | observed Z] =ᵐ[P] fun x => (((K (Z x) T).toReal : ℝ) : ℂ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hG : observed Z ≤ mΩ := hZ.comap_le
  have hk : AEMeasurable (fun z => K z T) (P.map Z) := (Measure.measurable_coe hT).comp_aemeasurable h3
  obtain ⟨k, hk1, hk2⟩ := hk
  have hk3 : ∀ᵐ x ∂P, K (Z x) T = k (Z x) := ae_of_ae_map hZ.aemeasurable hk2
  have h4' : ∀ᵐ x ∂P, IsProbabilityMeasure (K (Z x)) := ae_of_ae_map hZ.aemeasurable h4
  have hle : ∀ᵐ x ∂P, k (Z x) ≤ 1 := by
    filter_upwards [hk3, h4'] with x a1 a2
    rw [← a1]; exact prob_le_one
  have hm : Measurable fun x => (k (Z x)).toReal := (hk1.comp hZ).ennreal_toReal
  have hi : Integrable (fun x => (((k (Z x)).toReal : ℝ) : ℂ)) P := by
    refine Integrable.of_bound (Complex.measurable_ofReal.comp hm).aestronglyMeasurable 1 (hle.mono fun x hx => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)
  refine EventuallyEq.trans (ae_eq_condExp_of_forall_setIntegral_eq hG (wt_int hE) (fun _ _ _ => hi.integrableOn) ?_ ?_).symm
    (hk3.mono fun x hx => by show _ = (((K (Z x) T).toReal : ℝ) : ℂ); rw [hx])
  · rintro _ ⟨S, hS, rfl⟩ -
    have hSm : MeasurableSet (Z ⁻¹' S) := hZ hS
    have e1 : ∫ x in Z ⁻¹' S, wt E x ∂P = (((P (Z ⁻¹' S ∩ E)).toReal : ℝ) : ℂ) := by
      show ∫ x in Z ⁻¹' S, ((E.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) ∂P = _
      rw [integral_complex_ofReal, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]; rfl
    have e2 : P (Z ⁻¹' S ∩ E) = ∫⁻ x in Z ⁻¹' S, k (Z x) ∂P := by
      rw [← lintegral_congr_ae (ae_restrict_of_ae hk3), ← h5 S T hS hT]
      exact measure_congr (hEe.mono fun x hx => propext (and_congr Iff.rfl hx))
    rw [e1, integral_complex_ofReal, integral_toReal (f := fun x => k (Z x)) (hk1.comp hZ).aemeasurable (ae_restrict_of_ae (hle.mono fun x hx => hx.trans_lt ENNReal.one_lt_top)), e2]
  · have h6 : Measurable[observed Z] fun x => (((k (Z x)).toReal : ℝ) : ℂ) :=
      (Complex.measurable_ofReal.comp hk1.ennreal_toReal).comp (comap_measurable Z)
    exact h6.stronglyMeasurable.aestronglyMeasurable

/-- **The other side does not change the conditional law.** -/
theorem given_off {Z : Ω → X} {H M : Ω → Fld U} {o a b : X → Window} {τ : ι → Test U} (hZ : Measurable Z) (hH : Measurable H)
    (ha : Measurable a) (hb : Measurable b)
    (hM : ∀ φ : Test U, P[fun x => cis (H x φ) | observed Z] =ᵐ[P] fun x => charGaussian (M x φ) (greenCov (points (o (Z x))) φ φ))
    (hO : ∀ᵐ x ∂P, ZBAdmissible (o (Z x)) ∧ Spl (o (Z x)) (a (Z x)) (b (Z x)))
    {X' : Ω → Y} {K : X → Measure Y} (hG : Given P Z X' K) (hR : Recovers P (fun x => (Z x, rdn τ (fun x => b (Z x)) H x)) X') :
    Given P (fun x => (Z x, rdn τ (fun x => a (Z x)) H x)) X' (fun z => K z.1) := by
  have hle : observed Z ≤ mΩ := hZ.comap_le
  have hRa : Measurable (rdn τ (fun x => a (Z x)) H) := measurable_pi_iff.2 fun i => rdn_meas hZ hH ha i
  have hRb : Measurable (rdn τ (fun x => b (Z x)) H) := measurable_pi_iff.2 fun i => rdn_meas hZ hH hb i
  have hZa := hZ.prodMk hRa
  have hZb := hZ.prodMk hRb
  obtain ⟨-, g, hg, hge⟩ := hR
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  have hmap : (P.map fun x => (Z x, rdn τ (fun x => a (Z x)) H x)).map Prod.fst = P.map Z := Measure.map_map measurable_fst hZa
  refine ⟨hZa.aemeasurable, h2, ?_, ?_, fun S T hS hT => ?_⟩
  · rw [← hmap] at h3; exact h3.comp_measurable measurable_fst
  · rw [← hmap] at h4; exact ae_of_ae_map measurable_fst.aemeasurable h4
  set D : Set Ω := (fun x => (Z x, rdn τ (fun x => a (Z x)) H x)) ⁻¹' S with hDd
  set E : Set Ω := (fun x => (Z x, rdn τ (fun x => b (Z x)) H x)) ⁻¹' (g ⁻¹' T) with hEd
  have hDm : MeasurableSet D := hZa hS
  have hEm : MeasurableSet E := hZb (hg hT)
  have hEe : ∀ᵐ x ∂P, x ∈ E ↔ X' x ∈ T := hge.mono fun x hx => by
    show g _ ∈ T ↔ _
    rw [show g (Z x, rdn τ (fun x => b (Z x)) H x) = X' x from hx]
  have hDo : MeasurableSet[observed fun x => (Z x, rdn τ (fun x => a (Z x)) H x)] D := ⟨S, hS, rfl⟩
  have hEo : MeasurableSet[observed fun x => (Z x, rdn τ (fun x => b (Z x)) H x)] E := ⟨g ⁻¹' T, hg hT, rfl⟩
  have key := ci_event hZ hH ha hb hM hO hDo hEo
  have hk := given_ce hZ ⟨h1, h2, h3, h4, h5⟩ hT hEm hEe
  rw [integral_sub (wt_int hDm).integrableOn integrable_condExp.integrableOn, set_wt hEm, set_wt hEm, sub_eq_zero] at key
  -- the known factors
  have i1 : Integrable (fun x => wt E x * (P[wt D | observed Z]) x) P := mul_int (wt_meas hEm) (norm_wt E) integrable_condExp
  have e1 : ∫ x, wt E x * (P[wt D | observed Z]) x ∂P = ∫ x, (P[wt D | observed Z]) x * (P[wt E | observed Z]) x ∂P := by
    rw [← int_pull hle stronglyMeasurable_condExp.aestronglyMeasurable (wt_int hEm) (by simp_rw [mul_comm _ (wt E _)]; exact i1)]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have i2 : Integrable (fun x => (P[wt E | observed Z]) x * wt D x) P := by
    simp_rw [mul_comm _ (wt D _)]; exact mul_int (wt_meas hDm) (norm_wt D) integrable_condExp
  have e2 : ∫ x, (P[wt D | observed Z]) x * (P[wt E | observed Z]) x ∂P = ∫ x, wt D x * (P[wt E | observed Z]) x ∂P := by
    have := int_pull hle stronglyMeasurable_condExp.aestronglyMeasurable (wt_int hDm) i2
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)) (this.symm.trans ?_)
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  have e3 : ∫ x, wt E x * wt D x ∂P = (((P (D ∩ E)).toReal : ℝ) : ℂ) := by
    have h6 : ∀ x, wt E x * wt D x = (((D ∩ E).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ) := fun x => by
      rw [mul_comm]; exact (wt_inter D E x).symm
    simp only [h6]
    rw [integral_complex_ofReal, integral_indicator (hDm.inter hEm), setIntegral_const, smul_eq_mul, mul_one]; rfl
  have h4' : ∀ᵐ x ∂P, IsProbabilityMeasure (K (Z x)) := ae_of_ae_map hZ.aemeasurable h4
  have hkm : AEMeasurable (fun x => K (Z x) T) P := (Measure.measurable_coe hT).comp_aemeasurable (h3.comp_aemeasurable hZ.aemeasurable)
  have hlt : ∀ᵐ x ∂P, K (Z x) T < ⊤ := h4'.mono fun x hx => (prob_le_one).trans_lt ENNReal.one_lt_top
  have e4 : ∫ x, wt D x * (P[wt E | observed Z]) x ∂P = (((∫⁻ x in D, K (Z x) T ∂P).toReal : ℝ) : ℂ) := by
    rw [← set_wt hDm, integral_congr_ae (ae_restrict_of_ae hk), integral_complex_ofReal,
      integral_toReal (f := fun x => K (Z x) T) hkm.restrict (ae_restrict_of_ae hlt)]
  have h7 : (P (D ∩ E)).toReal = (∫⁻ x in D, K (Z x) T ∂P).toReal := by
    exact_mod_cast e3.symm.trans (key.trans (e1.trans (e2.trans e4)))
  have h8 : ∫⁻ x in D, K (Z x) T ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top P D) ?_
    calc ∫⁻ x in D, K (Z x) T ∂P ≤ ∫⁻ _ in D, 1 ∂P := lintegral_mono_ae (ae_restrict_of_ae (h4'.mono fun x hx => prob_le_one))
      _ = P D := by simp
  rw [← (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) h8).1 h7]
  exact measure_congr (hEe.mono fun x hx => propext (and_congr Iff.rfl hx.symm))

end IGBlueprint.Lib.N51_1Fin
