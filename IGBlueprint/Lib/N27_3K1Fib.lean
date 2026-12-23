import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 27.3, piece K1: the field law in a fibre, on any sample space

`fib_law`: the statement `N27_1Fin.cond_law` for a disintegration of the field alone, so that nothing is
asked of the sample space. `green_shift`: a mean known at the observation may be subtracted from the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N27_1Fin LQGMetric

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Ω → X} {U : Window}

/-- Conditional expectations are integrals in the fibres. -/
theorem fib_condExp {C : Type} [MeasurableSpace C] [Nonempty C] {K : X → Measure C} {G : Ω → C}
    (hK : Given P F G K) {f : C → ℂ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    P[fun x => f (G x) | readSigma P F] =ᵐ[P] fun x => ∫ y, f y ∂K (F x) := by
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have hF := hK.1
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
  have hfm : AEStronglyMeasurable (fun x => f (G x)) P := (hf.comp_aemeasurable hK.2.1).aestronglyMeasurable
  have hfi : Integrable (fun x => f (G x)) P := Integrable.of_bound hfm 1 (ae_of_all _ fun x => hb _)
  have hfs : Measurable fun z : X × C => f z.2 := hf.comp measurable_snd
  let c : X → ℂ := fun y => ∫ x', f x' ∂κ y
  have hcm : StronglyMeasurable c := hfs.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)
  have hcb : ∀ y, ‖c y‖ ≤ 1 := fun y => by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hb)).trans ?_
    simp
  have hle := N42_1Fin.readSigma_le (P := P) F
  have hcF : AEStronglyMeasurable (fun x => c (F x)) P := hcm.aestronglyMeasurable.comp_aemeasurable hF
  have hcFi : Integrable (fun x => c (F x)) P := Integrable.of_bound hcF 1 (ae_of_all _ fun x => hcb _)
  have h1 : (fun x => c (F x)) =ᵐ[P] P[fun x => f (G x) | readSigma P F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun s _ _ => hcFi.integrableOn) ?_ ?_
    · intro s hs _
      obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hs
      have h4 : s =ᵐ[P] F ⁻¹' C := h3.mono fun x hx => propext hx
      rw [setIntegral_congr_set h4, setIntegral_congr_set h4]
      have h5 : ∫ x in F ⁻¹' C, c (F x) ∂P = ∫ y in C, c y ∂P.map F := by
        rw [setIntegral_map hC hcm.aestronglyMeasurable hF]
      have h6 : ∫ x in F ⁻¹' C, f (G x) ∂P = ∫ z in C ×ˢ univ, f z.2 ∂(P.map F) ⊗ₘ κ := by
        rw [← hj, setIntegral_map (hC.prod MeasurableSet.univ) hfs.aestronglyMeasurable
          (hF.prodMk hK.2.1)]
        refine setIntegral_congr_set (Eventually.of_forall fun x => ?_)
        apply propext
        show F x ∈ C ↔ (F x, G x) ∈ C ×ˢ univ
        simp
      rw [h5, h6, Measure.setIntegral_compProd hC MeasurableSet.univ
        (Integrable.of_bound hfs.aestronglyMeasurable 1 (ae_of_all _ fun z => hb _)).integrableOn]
      simp only [Measure.restrict_univ]
      rfl
    · refine ⟨fun x => c (hF.mk F x), ?_, hF.ae_eq_mk.mono fun x hx => by show c _ = c _; rw [hx]⟩
      have h7 : readSigma P F = readSigma P (hF.mk F) := N22_1Fin.readSigma_congr hF.ae_eq_mk
      rw [h7]
      exact hcm.comp_measurable (N42_1Fin.measurable_readSigma_of (G := hF.mk F) measurable_id hF.measurable_mk
        (Eventually.of_forall fun _ => rfl))
  refine h1.symm.trans ?_
  filter_upwards [ae_of_ae_map hF hκK] with x hx
  show ∫ x', f x' ∂κ (F x) = _
  rw [hx]

theorem fib_char (hU : ZBAdmissible U) {K : X → Measure (Fld U)} {h M : Ω → Fld U} (hK : Given P F h K)
    {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U) (hG : GreenGiven P (readSigma P F) h M A) :
    ∀ᵐ x ∂P, ∀ φ : Test U, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M x φ) (greenCov (A x) φ φ) := by
  have : Nonempty (Fld U) := ⟨0⟩
  have hm : ∀ φ : Test U, Measurable fun T : Fld U => cis (T φ) := fun φ =>
    cis_cont.measurable.comp (measurable_distOn_apply φ)
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, ∫ T, cis (T (distGen U j)) ∂K (F x) =
      charGaussian (M x (distGen U j)) (greenCov (A x) (distGen U j) (distGen U j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [fib_condExp hK (hm (distGen U j)) fun x => (norm_cis_one _).le, hG.2.2 (distGen U j)]
      with x h2 h3
    rw [← h2, h3]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hA, hp] with x h2 h3 h4 φ
  obtain ⟨j, hj⟩ := exists_seq_test φ
  let W : Window := ⟨A x, h3.1⟩
  have hW : W ≤ U := h3.2
  have h5 := tendsto_cov (A := W) hU hW hj
  have h6 : Tendsto (fun i => M x (distGen U (j i))) atTop (𝓝 (M x φ)) := ((M x).continuous.tendsto φ).comp hj
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ T, cis (T (distGen U (j i))) ∂K (F x)) atTop
      (𝓝 (∫ T, cis (T φ) ∂K (F x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (hm _).aestronglyMeasurable
    · exact (cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj)
  refine tendsto_nhds_unique h8 (h7.congr fun i => ?_)
  exact (h2 (j i)).symm

/-- **The field law in a fibre.** -/
theorem fib_law (hU : ZBAdmissible U) {K : X → Measure (Fld U)} {h M : Ω → Fld U} (hK : Given P F h K)
    {A : Ω → Set ℂ} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U) (hG : GreenGiven P (readSigma P F) h M A) :
    ∀ᵐ x ∂P, ∀ (W : Window) (m : ℂ → ℝ), points W = A x → LocallyIntegrableOn m (points W) →
      (∀ φ : Test U, tsupport φ ⊆ points W → M x φ = ∫ z, m z * φ z) →
      (K (F x)).map (restrictField W) = gffLaw W m := by
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [fib_char hU hK hA hG, hA, hp] with x h1 h2 h3 W m hW hm hM
  have hWU : W ≤ U := by
    show points W ⊆ points U
    rw [hW]; exact h2.2
  refine map_eq_gff (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hm
    (gff_of_char (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hm (N2_3R.measurable_restrictField hWU) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
  have h4 := h1 (asTest U φ)
  rw [hM _ (by rw [e]; exact φ.tsupport_subset), e, ← hW] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  show cis (restrictField W T φ) = _
  rw [N2_3R.restrictField_apply hWU]

theorem charG_eq (m v : ℝ) : charGaussian m v = charGaussian 0 v * cis m := by
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem measurable_sub_fld2 {Ω : Type} [MeasurableSpace Ω] {U : Window} {f g : Ω → Fld U} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => f x - g x :=
  N25_2.measurable_fld_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hf).sub ((measurable_distOn_apply φ).comp hg)

/-- **A mean known at the observation may be subtracted from the field.** -/
theorem green_shift {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} (hG : G ≤ mΩ) {h M N : Ω → Fld U} {A : Ω → Set ℂ}
    (hh : AEMeasurable h P) {N' : Ω → Fld U} (hN : Measurable[G] N') (hNe : N =ᵐ[P] N')
    {M' : Ω → Fld U} (hM : Measurable[G] M') (hMe : M =ᵐ[P] M')
    (hg : GreenGiven P G h M A) : GreenGiven P G (fun x => h x - N x) (fun x => M x - N x) A := by
  have hsm : Measurable[G] fun x => M' x - N' x := @measurable_sub_fld2 Ω G U M' N' hM hN
  have hse : (fun x => M x - N x) =ᵐ[P] fun x => M' x - N' x := by
    filter_upwards [hNe, hMe] with x h1 h2; rw [h1, h2]
  refine ⟨((hsm.mono hG le_rfl).aemeasurable).congr hse.symm, fun B hB => ⟨_, hsm hB, ?_⟩, fun φ => ?_⟩
  · filter_upwards [hse] with x hx
    simp only [mem_preimage, hx]
  · have hq : StronglyMeasurable[G] fun x => cis (-(N' x φ)) :=
      ((cis_cont.measurable.comp measurable_neg).comp ((measurable_distOn_apply φ).comp hN)).stronglyMeasurable
    have hk : Integrable (fun x => cis (h x φ)) P :=
      Integrable.of_bound ((cis_cont.measurable.comp (measurable_distOn_apply φ)).comp_aemeasurable hh).aestronglyMeasurable
        1 (ae_of_all _ fun x => (norm_cis_one _).le)
    have e1 : (fun x => cis ((h x - N x) φ)) =ᵐ[P] (fun x => cis (-(N' x φ))) * fun x => cis (h x φ) := by
      filter_upwards [hNe] with x hx
      show cis ((h x - N x) φ) = cis (-(N' x φ)) * cis (h x φ)
      rw [hx]
      show cis (h x φ - N' x φ) = _
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hkq : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (cis (-(N' x φ))) (cis (h x φ))) P := by
      refine Integrable.of_bound ((hq.mono hG).aestronglyMeasurable.mul hk.1) 1 (ae_of_all _ fun x => ?_)
      rw [ContinuousLinearMap.mul_apply', norm_mul, norm_cis_one, norm_cis_one, mul_one]
    refine (condExp_congr_ae e1).trans ?_
    filter_upwards [condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hq.aestronglyMeasurable hkq hk, hg.2.2 φ, hNe] with x h1 h2 h3
    refine h1.trans ?_
    rw [ContinuousLinearMap.mul_apply', h2]
    show _ = charGaussian ((M x - N x) φ) _
    rw [h3]
    show _ = charGaussian (M x φ - N' x φ) _
    rw [charG_eq (M x φ), charG_eq (M x φ - N' x φ)]
    unfold cis
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

end IGBlueprint.Lib.N27_3K1
