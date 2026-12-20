import IGBlueprint.Lib.N21_1DiskGaussGivenAll
import IGBlueprint.Lib.N21_1DiskCovAdapted
import InteractingSLE.Spec.Coupling.WholeField9Prob

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

/-- Turn Gaussian identities on observable rectangles into the median
inequality for arbitrary measurable events of the product observation. -/
theorem disk_median_of_rectangles {Ω Ξ : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsFiniteMeasure P] {γ : Measure Ξ} [IsProbabilityMeasure γ]
    (hG : G ≤ mΩ) {L : Set Ω} (hL : MeasurableSet[G] L)
    (H : Ω × Ξ → ℝ) (hH : Measurable H) (M V : Ω → ℝ)
    (hM : Measurable[G] M) (hV : Measurable[G] V) (hpos : ∀ ω,0≤V ω)
    (hChar : ∀ (s : ℝ) (A : Set Ω),MeasurableSet[G] A →
      ∫ p in (A∩L) ×ˢ univ,cexp (I*((s*H p:ℝ):ℂ)) ∂(P.prod γ)=
        ∫ ω in A∩L,charGaussian (s*M ω) (s^2*V ω) ∂P) :
    let G' := MeasurableSpace.comap (Prod.fst : Ω × Ξ → Ω) G
    ∀ A : Set (Ω × Ξ),MeasurableSet[G'] A → A ⊆ L ×ˢ univ →
      (P.prod γ) A ≤ 2*(P.prod γ) (A∩{p | |M p.1|≤|H p|}) := by
  let G' := MeasurableSpace.comap (Prod.fst : Ω × Ξ → Ω) G
  letI : MeasurableSpace (Ω × Ξ) := @Prod.instMeasurableSpace Ω Ξ mΩ mΞ
  have hfstm : Measurable (Prod.fst : Ω × Ξ → Ω) := measurable_fst
  have hG' : G' ≤ (inferInstance : MeasurableSpace (Ω × Ξ)) :=
    (MeasurableSpace.comap_mono hG).trans hfstm.comap_le
  let Q := (P.prod γ).restrict (L ×ˢ univ)
  have hMm : Measurable[G'] (M ∘ Prod.fst) := hM.comp (Measurable.of_comap_le le_rfl)
  have hVm : Measurable[G'] (V ∘ Prod.fst) := hV.comp (Measurable.of_comap_le le_rfl)
  have hLm : MeasurableSet (L ×ˢ (univ : Set Ξ)) := (hG _ hL).prod MeasurableSet.univ
  have hcf (s : ℝ) : Q[fun p => cexp (I*((s*H p:ℝ):ℂ)) | G']=ᵐ[Q]
      fun p => charGaussian (s*M p.1) (s^2*V p.1) := by
    let f (p : Ω × Ξ) := cexp (I*((s*H p:ℝ):ℂ))
    let g (p : Ω × Ξ) := charGaussian (s*M p.1) (s^2*V p.1)
    have hfm : Measurable f := Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.mul hH)))
    have hgm : Measurable[G'] g := by
      have hc : Continuous fun u : ℝ × ℝ => charGaussian (s*u.1) (s^2*u.2) := by unfold charGaussian;fun_prop
      exact hc.measurable.comp (hMm.prodMk hVm)
    have hfI : Integrable f Q := Integrable.of_bound (C := 1) hfm.aestronglyMeasurable (ae_of_all _ fun p => by
      change ‖cexp (I*((s*H p:ℝ):ℂ))‖ ≤ 1
      rw [Complex.norm_exp_I_mul_ofReal])
    have hgI : Integrable g Q := by
      refine Integrable.of_bound (C := 1) (hgm.mono hG' le_rfl).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      unfold g charGaussian
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,← Complex.ofReal_div]
      simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_sub]
      linarith [mul_nonneg (sq_nonneg s) (hpos p.1)]
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hG' hfI (fun A _ _ => hgI.integrableOn) (fun A hA _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨U,hU,rfl⟩ := hA
    have he : (Prod.fst : Ω × Ξ → Ω) ⁻¹' U=U ×ˢ univ := by ext p; simp
    rw [he]
    change (∫ p in U ×ˢ univ,g p ∂Q)=∫ p in U ×ˢ univ,f p ∂Q
    rw [show Q=(P.prod γ).restrict (L ×ˢ univ) from rfl,Measure.restrict_restrict ((hG _ hU).prod MeasurableSet.univ),
      Set.prod_inter_prod,Set.inter_self]
    rw [hChar s U hU]
    let k (ω : Ω) := charGaussian (s*M ω) (s^2*V ω)
    change (∫ p in (U∩L) ×ˢ univ,k p.1 ∂(P.prod γ))=∫ ω in U∩L,k ω ∂P
    rw [← Measure.prod_restrict,Measure.restrict_univ,integral_fun_fst,probReal_univ,one_smul]
  have hcf' (s : ℝ) : Q[fun p => cexp (I*((s*H p:ℝ):ℂ)) | G']=ᵐ[Q]
      fun p => cexp (I*((s*M p.1:ℝ):ℂ))*((Real.exp (-(1/2)*(s^2*V p.1)):ℝ):ℂ) := by
    refine (hcf s).mono fun p hp => ?_
    change Q[fun p => cexp (I*((s*H p:ℝ):ℂ)) | G'] p = _
    rw [hp]
    change charGaussian (s*M p.1) (s^2*V p.1) = cexp (I*((s*M p.1:ℝ):ℂ))*((Real.exp (-(1/2)*(s^2*V p.1)):ℝ):ℂ)
    rw [charGaussian,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only
  intro A hA hAL
  have hh := InteractingSLE.WholeField.measure_le_two_mul_abs_le_of_condCharFun hG' hH hMm hcf' hA
  have hAi : A∩{p : Ω × Ξ | |M p.1|≤|H p|} ⊆ L ×ˢ univ := inter_subset_left.trans hAL
  have hAm := hG' A hA
  have hBm : MeasurableSet (A∩{p : Ω × Ξ | |M p.1|≤|H p|}) := hAm.inter
    (measurableSet_le (hMm.mono hG' le_rfl).abs hH.abs)
  change Q A ≤ 2*Q (A∩{p | |M p.1|≤|H p|}) at hh
  rw [show Q=(P.prod γ).restrict (L ×ˢ univ) from rfl,Measure.restrict_apply hAm,inter_eq_left.2 hAL,
    Measure.restrict_apply hBm,inter_eq_left.2 hAi] at hh
  exact hh

end IGBlueprint.Lib.N21_1Pair
