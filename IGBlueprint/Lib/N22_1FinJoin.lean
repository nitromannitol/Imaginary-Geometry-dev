import IGBlueprint.Lib.N22_1FinRelift

/-!
# Node 22.1: a Green conditional law from countably many pieces

The pieces are the values of a countable label read from the record. On each piece the conditional
law is given by integrals against indicators (`glue_green`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U : Window} {Ω H ι : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {P : Measure Ω}

theorem norm_charG {m v : ℝ} (hv : 0 ≤ v) : ‖charGaussian m v‖ ≤ 1 := by
  unfold charGaussian
  rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp; linarith

theorem measurable_charG : Measurable fun y : ℝ × ℝ => charGaussian y.1 y.2 := by
  have : Continuous fun y : ℝ × ℝ => charGaussian y.1 y.2 := by
    unfold charGaussian; fun_prop
  exact this.measurable

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem aesm_factor {R : Ω → H} (hR : AEMeasurable R P) {k : H → ℂ} (hk : Measurable k) :
    AEStronglyMeasurable[readSigma P R] (fun x => k (R x)) P := by
  refine ⟨fun y => k (hR.mk R y), ?_, hR.ae_eq_mk.mono fun y hy => by simp only [hy]⟩
  refine Measurable.stronglyMeasurable fun B hB => ?_
  refine mem_readSigma.2 ⟨(hk.comp hR.measurable_mk) hB, k ⁻¹' B, hk hB, ?_⟩
  filter_upwards [hR.ae_eq_mk] with y hy
  show k (hR.mk R y) ∈ B ↔ k (R y) ∈ B
  rw [hy]

/-- **A Green conditional law from countably many pieces.** -/
theorem glue_green [IsProbabilityMeasure P] {h : Ω → Fld U} (hh : Measurable h) {R : Ω → H}
    (hR : AEMeasurable R P) {idx : H → ι} (hidx : Measurable idx) {A : Ω → Set ℂ}
    {Γ : ι → H → Fld U} (hΓ : ∀ i, Measurable (Γ i))
    (hpiece : ∀ (i : ι) (φ : Test U), ∃ v : H → ℝ, Measurable v ∧ (∀ y, 0 ≤ v y) ∧
      (∀ᵐ x ∂P, idx (R x) = i → greenCov (A x) φ φ = v (R x)) ∧
      ∀ C, MeasurableSet C →
        ∫ x, cis (h x φ) * ({y | idx y = i} ∩ C).indicator 1 (R x) ∂P =
          ∫ x, charGaussian (Γ i (R x) φ) (v (R x)) * ({y | idx y = i} ∩ C).indicator 1 (R x) ∂P) :
    GreenGiven P (readSigma P R) h (fun x => Γ (idx (R x)) (R x)) A := by
  have hΓm : Measurable fun y : H => Γ (idx y) y :=
    (measurable_from_prod_countable_right (f := fun z : ι × H => Γ z.1 z.2) hΓ).comp
      (hidx.prodMk measurable_id)
  refine ⟨hΓm.comp_aemeasurable hR,
    fun B hB => known_of_factor hR hΓm (Eventually.of_forall fun _ => rfl) hB, fun φ => ?_⟩
  choose v hv hv0 hvA hvC using fun i => hpiece i φ
  let k : H → ℂ := fun y => charGaussian (Γ (idx y) y φ) (v (idx y) y)
  have hvm : Measurable fun y : H => v (idx y) y :=
    (measurable_from_prod_countable_right (f := fun z : ι × H => v z.1 z.2) hv).comp
      (hidx.prodMk measurable_id)
  have hk : Measurable k :=
    measurable_charG.comp (((LQGMetric.measurable_distOn_apply φ).comp hΓm).prodMk hvm)
  have hk1 : ∀ y, ‖k y‖ ≤ 1 := fun y => norm_charG (hv0 _ _)
  have hm : readSigma P R ≤ mΩ := readSigma_le P R
  have hkR : AEStronglyMeasurable (fun x => k (R x)) P := (hk.comp_aemeasurable hR).aestronglyMeasurable
  have hkint : Integrable (fun x => k (R x)) P := Integrable.of_bound hkR 1 (ae_of_all _ fun _ => hk1 _)
  have key : (fun x => k (R x)) =ᵐ[P] P[fun x => cis (h x φ)|readSigma P R] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_test hh φ)
      (fun s _ _ => hkint.integrableOn) (fun s hs _ => ?_) ?_
    · obtain ⟨hsm, C, hC, hsC⟩ := mem_readSigma.1 hs
      let s' : ι → Set Ω := fun i => s ∩ {x | idx (hR.mk R x) = i}
      have hs'm : ∀ i, MeasurableSet (s' i) := fun i =>
        hsm.inter ((hidx.comp hR.measurable_mk) (measurableSet_singleton i))
      have hU : ⋃ i, s' i = s := by
        ext x; simp only [mem_iUnion, s']
        exact ⟨fun ⟨_, h1, _⟩ => h1, fun h1 => ⟨_, h1, rfl⟩⟩
      have hd : Pairwise (Function.onFun Disjoint s') := fun i j hij =>
        Set.disjoint_left.2 fun x h1 h2 => hij (h1.2.symm.trans h2.2)
      have hind : ∀ (f : Ω → ℂ) i, ∫ x in s' i, f x ∂P =
          ∫ x, f x * ({y | idx y = i} ∩ C).indicator 1 (R x) ∂P := fun f i => by
        rw [← integral_indicator (hs'm i)]
        refine integral_congr_ae ?_
        filter_upwards [hsC, hR.ae_eq_mk] with x h1 h2
        by_cases hx : x ∈ s' i
        · have h3 : R x ∈ {y | idx y = i} ∩ C := ⟨by rw [h2]; exact hx.2, h1.1 hx.1⟩
          rw [indicator_of_mem hx, indicator_of_mem h3]; simp
        · have h3 : R x ∉ {y | idx y = i} ∩ C := fun h4 =>
            hx ⟨h1.2 h4.2, by rw [mem_ofPred_eq, ← h2]; exact h4.1⟩
          rw [indicator_of_notMem hx, indicator_of_notMem h3]; simp
      have e1 := hasSum_integral_iUnion (f := fun x => k (R x)) (μ := P) hs'm hd hkint.integrableOn
      have e2 := hasSum_integral_iUnion (f := fun x => cis (h x φ)) (μ := P) hs'm hd
        (integrable_test hh φ).integrableOn
      rw [hU] at e1 e2
      refine e1.unique ?_
      convert e2 using 1
      funext i
      rw [hind, hind, hvC i C hC]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show k (R x) * ({y | idx y = i} ∩ C).indicator 1 (R x) =
        charGaussian (Γ i (R x) φ) (v i (R x)) * ({y | idx y = i} ∩ C).indicator 1 (R x)
      by_cases h3 : R x ∈ {y | idx y = i} ∩ C
      · rw [indicator_of_mem h3]
        have h4 : idx (R x) = i := h3.1
        show charGaussian (Γ (idx (R x)) _ φ) (v (idx (R x)) _) * _ = _
        rw [h4]
      · rw [indicator_of_notMem h3, mul_zero, mul_zero]
    · exact aesm_factor hR hk
  refine key.symm.trans ?_
  filter_upwards [ae_all_iff.2 hvA] with x hx
  show charGaussian _ _ = _
  rw [← hx _ rfl]

end IGBlueprint.Lib.N22_1Fin
