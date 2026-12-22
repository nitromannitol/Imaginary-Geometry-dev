import IGBlueprint.Lib.N19_1RepFut
import IGBlueprint.Lib.N7_3FinGiven

/-!
# Node 19.1, repaired: the joint law of the arc, the past and the future

`joint_law`: given the arc, the past and the future are independent, with the laws `PastLaw` and `FutLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_1Rep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N17_1Fin (Front tn mob_tn parts measurable_tn measurable_ex)
open IGBlueprint.Lib.N16_1Fin (stopAt)
open IGBlueprint.Lib.N7_3Fin (CL cl_of_given exists_kernel_of_given)

attribute [-instance] curveTopology

local notation "cl" => closure (half : Set Sph)

variable {K : ℝ} {w : Word}

/-! ### An independent coordinate -/

/-- If the second kernel is a function of the arc only, it is an independent coordinate given the arc. -/
theorem split_kernel {A Y Z : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] {m : Measure A}
    [IsProbabilityMeasure m] (θ : Kernel A Y) [IsMarkovKernel θ] (κ : Kernel Y Z) [IsMarkovKernel κ]
    (h : ∀ᵐ a ∂m, ∀ᵐ p ∂θ a, κ p = (κ ∘ₖ θ) a) :
    (m ⊗ₘ (θ ×ₖ (κ ∘ₖ θ))).map Prod.snd = ((m ⊗ₘ θ).map Prod.snd) ⊗ₘ κ := by
  have : IsProbabilityMeasure ((m ⊗ₘ θ).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ((m ⊗ₘ (θ ×ₖ (κ ∘ₖ θ))).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  refine Measure.ext_prod fun {S T} hS hT => ?_
  have hf : Measurable fun p => κ p T := Kernel.measurable_coe _ hT
  rw [Measure.map_apply measurable_snd (hS.prod hT), Measure.compProd_apply (measurable_snd (hS.prod hT)),
    Measure.compProd_apply_prod hS hT, ← lintegral_indicator hS,
    lintegral_map (hf.indicator hS) measurable_snd]
  refine Eq.trans ?_ (Measure.lintegral_compProd ((hf.indicator hS).comp measurable_snd)).symm
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  have e : Prod.mk a ⁻¹' (Prod.snd ⁻¹' S ×ˢ T) = S ×ˢ T := rfl
  have e2 : ∫⁻ p, S.indicator (fun p => κ p T) p ∂θ a = ∫⁻ p, S.indicator (fun _ => (κ ∘ₖ θ) a T) p ∂θ a := by
    refine lintegral_congr_ae ?_
    filter_upwards [ha] with p hp
    by_cases hpS : p ∈ S
    · rw [indicator_of_mem hpS, indicator_of_mem hpS, hp]
    · rw [indicator_of_notMem hpS, indicator_of_notMem hpS]
  show ((θ ×ₖ (κ ∘ₖ θ)) a) (Prod.mk a ⁻¹' (Prod.snd ⁻¹' S ×ˢ T)) = ∫⁻ p, S.indicator (fun p => κ p T) p ∂θ a
  rw [e, e2, Kernel.prod_apply, Measure.prod_prod, lintegral_indicator hS, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]

/-- The comparison of a kernel with its mean. -/
theorem mean_kernel {A Y Z : Type} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    (θ : Kernel A Y) [IsMarkovKernel θ] (κ : Kernel Y Z) {a : A} {N : Measure Z}
    (h : ∀ᵐ p ∂θ a, κ p = N) : (κ ∘ₖ θ) a = N := by
  ext S hS
  rw [Kernel.comp_apply' _ _ _ hS, lintegral_congr_ae (h.mono fun p hp => by rw [hp]), lintegral_const, measure_univ,
    mul_one]

/-! ### The law of the future is a function of the arc -/

theorem FutLaw.unique (hK : 0 < K) {a : Curve} (ha : landed a) {μ ν : Measure Curve} (h : FutLaw K w a μ)
    (h' : FutLaw K w a ν) : μ = ν := by
  obtain ⟨v, h1, rfl⟩ := h
  obtain ⟨v', h1', rfl⟩ := h'
  rw [chordIn, chordIn, h1.law_eq hK h1' (gg_strip ha) (dom_half ha) dense_Dq]

/-! ### Paths in the domain of the arc -/

/-- A path that visits all real points. -/
def Full : Set Curve := {d | halfChord d ∧ ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∈ d.trace}

theorem measurableSet_Full : MeasurableSet Full := by
  have h1 : MeasurableSet {d : Curve | ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∈ d.trace} := by
    have e : {d : Curve | ∀ q : ℚ, (q : ℝ) ≠ 0 → realPt q ∈ d.trace} =
        ⋂ q : ℚ, {d | (q : ℝ) ≠ 0 → realPt q ∈ d.trace} := by ext d; simp
    rw [e]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : (q : ℝ) = 0
    · simp [hq]
    · simpa [hq] using (N17_2Ends.isClosed_mem_trace (realPt q)).measurableSet
  exact N16_1Fin.measurableSet_halfChord.inter h1

theorem ae_Full (hK : 4 < K) {v : Word} (hv : v.filling K) : ∀ᵐ d ∂chordal K v, d ∈ Full :=
  (fill_facts hK hv).mono fun _ h => ⟨h.half, fun q _ => h.real q⟩

/-- **The future is the image of a path that visits all real points.** -/
theorem fut_image (hK : 4 < K) {m : Measure Curve} [IsProbabilityMeasure m] {N : Kernel Curve Curve}
    [IsMarkovKernel N] (h : ∀ᵐ a ∂m, landed a ∧ FutLaw K w a (N a)) :
    ∀ᵐ z ∂m ⊗ₘ N, ∃ d ∈ Full, z.2 = d.map (gg z.1) := by
  have hK0 : 0 < K := by linarith
  set B := toMeasurable m {a | ¬ landed a} with hB
  have hB0 : m B = 0 := by rw [hB, measure_toMeasurable]; exact ae_iff.1 (h.mono fun _ h => h.1)
  have hBl : ∀ a ∉ B, landed a := fun a ha => by
    by_contra hn; exact ha (subset_toMeasurable _ _ hn)
  let Ψ : Curve × Curve → Curve × Curve := fun z => (z.1, N17_1Fin.glue (z.1, z.2.map exchange))
  have hΨ : Measurable Ψ := measurable_fst.prodMk
    (N17_1Fin.measurable_glue.comp (measurable_fst.prodMk (measurable_ex.comp measurable_snd)))
  have hS : MeasurableSet (Bᶜ ×ˢ Full) := (measurableSet_toMeasurable _ _).compl.prod measurableSet_Full
  have hval : ∀ z ∈ Bᶜ ×ˢ Full, Ψ z = (z.1, z.2.map (gg z.1)) := fun z hz =>
    Prod.ext rfl (gg_glue (hBl _ hz.1) hz.2.1.2.2)
  have hinj : InjOn Ψ (Bᶜ ×ˢ Full) := by
    rintro ⟨a, d⟩ hz ⟨a', d'⟩ hz' he
    rw [hval _ hz, hval _ hz'] at he
    obtain rfl : a = a' := congrArg Prod.fst he
    have hg := gg_strip (hBl _ hz.1)
    exact Prod.ext rfl (N15_8Fin.map_inj hg.1.1.2 hg.2 hz.2.1.2.2 hz'.2.1.2.2 (congrArg Prod.snd he))
  have hI : MeasurableSet (Ψ '' (Bᶜ ×ˢ Full)) := hS.image_of_measurable_injOn hΨ hinj
  have h1 : ∀ᵐ z ∂m ⊗ₘ N, z ∈ Ψ '' (Bᶜ ×ˢ Full) := by
    refine Measure.ae_compProd_of_ae_ae hI ?_
    filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 hB0] with a ⟨ha, v, hv, hN⟩ haB
    rw [hN]
    refine (ae_map_iff (N14_1.aemeasurable_map_chordal hK0 hv.fill.1.1 (gg_strip ha).1.1.2)
      (measurable_prodMk_left hI)).2 ?_
    filter_upwards [ae_Full hK hv.fill] with d hd
    exact ⟨(a, d), ⟨haB, hd⟩, hval (a, d) ⟨haB, hd⟩⟩
  filter_upwards [h1] with z ⟨y, hy, he⟩
  rw [hval y hy] at he
  exact ⟨y.2, hy.2, by rw [← he]⟩

/-! ### The joint law -/

/-- The facts of the past and its arc. -/
def Good3 (w : Word) (a p : Curve) : Prop := ArcOK w a ∧ Edge 1 p ∧ Front (escaping a) (alongRay .right) p

/-- **The joint law of the arc, the past and the future.** -/
theorem joint_law (hK : 8 ≤ K) (hw : w.filling K) : AEMeasurable parts (chordal K w) ∧
    ∃ (m : Measure Curve) (_ : IsProbabilityMeasure m) (κ : Kernel Curve (Curve × Curve)), IsMarkovKernel κ ∧
      (m ⊗ₘ κ).map Prod.snd = (chordal K w).map parts ∧
      (∀ᵐ a ∂m, ∃ μ ν : Measure Curve, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ κ a = μ.prod ν ∧
        PastLaw K w a μ ∧ FutLaw K w a ν) ∧
      ∀ᵐ z ∂m ⊗ₘ κ, Good3 w z.1 z.2.1 ∧ ∃ d ∈ Full, z.2.2 = d.map (gg z.1) := by
  have hK0 : 0 < K := by linarith
  have hprob := StageLaw.isProbabilityMeasure_chordal hK0 hw.1.1
  set μ := chordal K w with hμ
  obtain ⟨m, hm, θ, hθ, h1, h2, h3⟩ := past_law (by linarith) hw
  obtain ⟨κ₀, hG, h4⟩ := fut_law hK hw
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨κ₁, hκ₁, h5⟩ := exists_kernel_of_given hG
  have hX : Measurable (stopAt 1).cut := N17_1Fin.measurable_cut
  have h5' : ∀ᵐ c ∂μ, κ₀ ((stopAt 1).cut c) = κ₁ ((stopAt 1).cut c) := ae_of_ae_map hG.1 h5
  have hcl := cl_of_given hG h5'
  -- the kernel of the second part given the first
  let ut : SphereMap := mob_tn.homeo.symm
  have hut : Measurable fun c : Curve => c.map ut := N61_1.measurable_cmap mob_tn.homeo.symm.continuous
  have hback : ∀ c : Curve, (c.map tn).map ut = c := fun c => by
    rw [N15_8Fin.map_comp mob_tn.cont mob_tn.homeo.symm.continuous]
    exact N15_8Fin.map_ident c fun z => mob_tn.homeo.symm_apply_apply z
  let κ₂ : Kernel Curve Curve := (κ₁.comap _ hut).map fun c => c.map tn
  have hκ₂ : IsMarkovKernel κ₂ := Kernel.IsMarkovKernel.map _ measurable_tn
  have hval : ∀ c, κ₂ (((stopAt 1).cut c).map tn) = (κ₁ ((stopAt 1).cut c)).map fun d => d.map tn := fun c => by
    show ((κ₁.comap _ hut).map fun c => c.map tn) _ = _
    rw [Kernel.map_apply _ measurable_tn, Kernel.comap_apply, hback]
  have hpm : Measurable fun c : Curve => ((stopAt 1).cut c).map tn := measurable_tn.comp hX
  have hparts : AEMeasurable parts μ := hpm.aemeasurable.prodMk (measurable_tn.comp_aemeasurable hG.2.1)
  have hlaw : μ.map parts = (μ.map fun c => ((stopAt 1).cut c).map tn) ⊗ₘ κ₂ := by
    have : IsProbabilityMeasure (μ.map fun c => ((stopAt 1).cut c).map tn) :=
      (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 hprob
    ext S hS
    have hf : Measurable fun z : Curve × Curve => S.indicator (1 : Curve × Curve → ℝ≥0∞) (z.1.map tn, z.2.map tn) :=
      (measurable_one.indicator hS).comp ((measurable_tn.comp measurable_fst).prodMk (measurable_tn.comp measurable_snd))
    have t1 := hcl.test _ hf
    rw [Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hpm,
      ← lintegral_indicator_one hS, lintegral_map' (measurable_one.indicator hS).aemeasurable hparts]
    refine Eq.trans t1 (lintegral_congr fun c => ?_)
    rw [hval, Measure.map_apply measurable_tn (measurable_prodMk_left hS),
      ← lintegral_indicator_one (measurable_tn (measurable_prodMk_left hS))]
    rfl
  -- the future only depends on the arc
  have h6 : ∀ᵐ p ∂μ.map (fun c => ((stopAt 1).cut c).map tn), ∀ a, Good3 w a p → FutLaw K w a (κ₂ p) := by
    refine AeFactor.ae_map_of_ae hpm ?_
    filter_upwards [h4, h5'] with c h7 h8 a ⟨g1, g2, g3⟩
    rw [hval, ← h8]
    exact h7 a g1 g2 g3
  have h7 : ∀ᵐ z ∂m ⊗ₘ θ, Good3 w z.1 z.2 ∧ FutLaw K w z.1 (κ₂ z.2) := by
    rw [← h1] at h6
    filter_upwards [h3, ae_of_ae_map measurable_snd.aemeasurable h6] with z hz hz'
    exact ⟨hz, hz' _ hz⟩
  have h8 : ∀ᵐ a ∂m, landed a ∧ FutLaw K w a ((κ₂ ∘ₖ θ) a) ∧ ∀ᵐ p ∂θ a, κ₂ p = (κ₂ ∘ₖ θ) a := by
    filter_upwards [Measure.ae_ae_of_ae_compProd h7] with a ha
    obtain ⟨p₀, hp₀, hq₀⟩ := ha.exists
    have h9 : ∀ᵐ p ∂θ a, κ₂ p = κ₂ p₀ := ha.mono fun p hp => hp.2.unique hK0 hp₀.1.land hq₀
    rw [mean_kernel θ κ₂ h9]
    exact ⟨hp₀.1.land, hq₀, h9⟩
  have h9 : (m ⊗ₘ (θ ×ₖ (κ₂ ∘ₖ θ))).map Prod.snd = μ.map parts := by
    rw [split_kernel θ κ₂ (h8.mono fun _ h => h.2.2), h1, hlaw]
  have hN : IsMarkovKernel (κ₂ ∘ₖ θ) := inferInstance
  have hm1 : Measurable fun z : Curve × (Curve × Curve) => (z.1, z.2.1) := by fun_prop
  have hm2 : Measurable fun z : Curve × (Curve × Curve) => (z.1, z.2.2) := by fun_prop
  have e1 : (m ⊗ₘ (θ ×ₖ (κ₂ ∘ₖ θ))).map (fun z => (z.1, z.2.1)) = m ⊗ₘ θ := by
    ext S hS
    rw [Measure.map_apply hm1 hS, Measure.compProd_apply (hm1 hS), Measure.compProd_apply hS]
    refine lintegral_congr fun a => ?_
    have hSa : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
    have e : Prod.mk a ⁻¹' ((fun z : Curve × (Curve × Curve) => (z.1, z.2.1)) ⁻¹' S) =
        (Prod.mk a ⁻¹' S) ×ˢ (univ : Set Curve) := by ext z; simp
    rw [e, Kernel.prod_apply, Measure.prod_prod, measure_univ, mul_one]
  have e2 : (m ⊗ₘ (θ ×ₖ (κ₂ ∘ₖ θ))).map (fun z => (z.1, z.2.2)) = m ⊗ₘ (κ₂ ∘ₖ θ) := by
    ext S hS
    rw [Measure.map_apply hm2 hS, Measure.compProd_apply (hm2 hS), Measure.compProd_apply hS]
    refine lintegral_congr fun a => ?_
    have e : Prod.mk a ⁻¹' ((fun z : Curve × (Curve × Curve) => (z.1, z.2.2)) ⁻¹' S) =
        (univ : Set Curve) ×ˢ (Prod.mk a ⁻¹' S) := by ext z; simp
    rw [e, Kernel.prod_apply, Measure.prod_prod, measure_univ, one_mul]
  refine ⟨hparts, m, hm, θ ×ₖ (κ₂ ∘ₖ θ), inferInstance, h9, ?_, ?_⟩
  · filter_upwards [h2, h8] with a g1 g2
    exact ⟨θ a, (κ₂ ∘ₖ θ) a, inferInstance, inferInstance, Kernel.prod_apply _ _ _, g1, g2.2.1⟩
  · have g1 := fut_image (by linarith) (h8.mono fun _ h => ⟨h.1, h.2.1⟩)
    rw [← e2] at g1
    rw [← e1] at h3
    filter_upwards [ae_of_ae_map hm1.aemeasurable h3, ae_of_ae_map hm2.aemeasurable g1] with z k1 k2
    exact ⟨k1, k2⟩

end IGBlueprint.Lib.N19_1Rep
