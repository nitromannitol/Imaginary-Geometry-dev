import IGBlueprint.Lib.N1_1Cond

/-!
# Node 27.3: one measurable reading function for all fibres

`exists_joint`: if in almost every fibre of a record `y` a value `E` is a function of a reading `R`,
then `E` is almost surely one measurable function of the pair `(y, R)`. The functions in the fibres
are not assumed to depend measurably on the fibre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- A bounded measurable coding of a standard Borel space. -/
theorem exists_code (C : Type) [MeasurableSpace C] [StandardBorelSpace C] :
    ∃ φ : C → ℝ≥0∞, MeasurableEmbedding φ ∧ ∀ c, φ c ≤ 4 := by
  have he := measurableEmbedding_embeddingReal C
  have hm : Measurable fun c : C => ENNReal.ofReal (Real.arctan (embeddingReal C c) + 2) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_arctan.measurable.comp he.measurable).add_const 2)
  have hpos : ∀ c : C, 0 ≤ Real.arctan (embeddingReal C c) + 2 := fun c => by
    have := Real.neg_pi_div_two_lt_arctan (embeddingReal C c)
    linarith [Real.pi_le_four]
  refine ⟨_, hm.measurableEmbedding fun a b hab => ?_, fun c => ?_⟩
  · have h1 := (ENNReal.ofReal_eq_ofReal_iff (hpos a) (hpos b)).1 hab
    exact he.injective (Real.arctan_injective (by linarith))
  · rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Real.arctan_lt_pi_div_two (embeddingReal C c), Real.pi_le_four]

/-- Two finite densities with the same integrals over the rational intervals of a coordinate. -/
theorem ae_eq_of_rat {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {κ : Measure Z}
    [IsFiniteMeasure κ] {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfi : ∫⁻ z, f z ∂κ ≠ ∞)
    (h : ∀ a b : ℚ, ∫⁻ z in embeddingReal Z ⁻¹' Ioo (a : ℝ) b, f z ∂κ =
      ∫⁻ z in embeddingReal Z ⁻¹' Ioo (a : ℝ) b, g z ∂κ) : f =ᵐ[κ] g := by
  have he := measurableEmbedding_embeddingReal Z
  have h1 : (κ.withDensity f).map (embeddingReal Z) = (κ.withDensity g).map (embeddingReal Z) := by
    have : IsFiniteMeasure (κ.withDensity f) := isFiniteMeasure_withDensity hfi
    refine Real.measure_ext_Ioo_rat fun a b => ?_
    rw [Measure.map_apply he.measurable measurableSet_Ioo, Measure.map_apply he.measurable measurableSet_Ioo,
      withDensity_apply _ (he.measurable measurableSet_Ioo), withDensity_apply _ (he.measurable measurableSet_Ioo)]
    exact h a b
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg fun S hS _ => ?_
  rw [← withDensity_apply _ hS, ← withDensity_apply _ hS]
  have h2 := congrArg (fun m : Measure ℝ => m (embeddingReal Z '' S)) h1
  simpa only [Measure.map_apply he.measurable (he.measurableSet_image' hS), he.injective.preimage_image] using h2

section Joint

variable {Ω Y Z C : Type} [MeasurableSpace Ω] [Nonempty Ω] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {P : Measure Ω}
  [IsProbabilityMeasure P] {y : Ω → Y} {R : Ω → Z} {E : Ω → C} {K : Y → Measure Ω}

/-- **One reading function for all fibres.** -/
theorem exists_joint (hy : Measurable y) (hR : Measurable R) (hE : Measurable E) (hK : Given P y id K)
    {A : Y → Prop} (h : ∀ᵐ x ∂P.map y, A x → ∃ g : Z → C, Measurable g ∧ ∀ᵐ ω ∂K x, E ω = g (R ω)) :
    ∃ g : Y × Z → C, Measurable g ∧ ∀ᵐ ω ∂P, A (y ω) → E ω = g (y ω, R ω) := by
  obtain ⟨φ, hφ, hφ4⟩ := exists_code C
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hK
  set W : Ω → Y × Z := fun ω => (y ω, R ω)
  have hW : Measurable W := hy.prodMk hR
  set D := condDistrib E W P
  set f : Y × Z → ℝ≥0∞ := fun p => ∫⁻ c, φ c ∂D p
  have hf : Measurable f := hφ.measurable.lintegral_kernel
  have hXm : Measurable fun ω => φ (E ω) := hφ.measurable.comp hE
  -- the integrals over rectangles
  have hrect : ∀ S : Set (Y × Z), MeasurableSet S →
      ∫⁻ ω in W ⁻¹' S, φ (E ω) ∂P = ∫⁻ ω in W ⁻¹' S, f (W ω) ∂P := fun S hS => by
    have h1 := compProd_map_condDistrib (μ := P) hW.aemeasurable hE.aemeasurable
    have hφ2 : Measurable fun q : (Y × Z) × C => φ q.2 := hφ.measurable.comp measurable_snd
    have h2 : ∫⁻ ω in W ⁻¹' S, φ (E ω) ∂P = ∫⁻ q in S ×ˢ univ, φ q.2 ∂P.map (fun ω => (W ω, E ω)) := by
      rw [setLIntegral_map (hS.prod MeasurableSet.univ) hφ2 (hW.prodMk hE)]
      congr 2; ext ω; simp
    rw [h2, ← h1, Measure.setLIntegral_compProd hφ2 hS MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    exact setLIntegral_map hS hf hW
  -- the fibre integrals of a jointly measurable function
  have hfib : ∀ Ψ : Y × Ω → ℝ≥0∞, Measurable Ψ → ∀ S : Set Y, MeasurableSet S →
      ∫⁻ x in S, ∫⁻ ω, Ψ (x, ω) ∂κ x ∂P.map y = ∫⁻ ω in y ⁻¹' S, Ψ (y ω, ω) ∂P := fun Ψ hΨ S hS => by
    have h1 : ∫⁻ ω in y ⁻¹' S, Ψ (y ω, ω) ∂P = ∫⁻ q in S ×ˢ univ, Ψ q ∂P.map (fun ω => (y ω, id ω)) := by
      rw [setLIntegral_map (hS.prod MeasurableSet.univ) hΨ (hy.prodMk measurable_id)]
      congr 2; ext ω; simp
    rw [h1, hlaw, Measure.setLIntegral_compProd hΨ hS MeasurableSet.univ]
    simp only [Measure.restrict_univ]
  have hcount : ∀ᵐ x ∂P.map y, ∀ a b : ℚ,
      ∫⁻ ω in R ⁻¹' (embeddingReal Z ⁻¹' Ioo (a : ℝ) b), φ (E ω) ∂κ x =
        ∫⁻ ω in R ⁻¹' (embeddingReal Z ⁻¹' Ioo (a : ℝ) b), f (x, R ω) ∂κ x := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    set T : Set Z := embeddingReal Z ⁻¹' Ioo (a : ℝ) b
    have hT : MeasurableSet T := (measurableEmbedding_embeddingReal Z).measurable measurableSet_Ioo
    have hRT : MeasurableSet (R ⁻¹' T) := hR hT
    set Ψ₁ : Y × Ω → ℝ≥0∞ := fun q => (R ⁻¹' T).indicator (fun ω => φ (E ω)) q.2
    set Ψ₂ : Y × Ω → ℝ≥0∞ := (Prod.snd ⁻¹' (R ⁻¹' T)).indicator fun q => f (q.1, R q.2)
    have hΨ₁ : Measurable Ψ₁ := (hXm.indicator hRT).comp measurable_snd
    have hΨ₂ : Measurable Ψ₂ :=
      (hf.comp (measurable_fst.prodMk (hR.comp measurable_snd))).indicator (measurable_snd hRT)
    have e1 : ∀ x, ∫⁻ ω in R ⁻¹' T, φ (E ω) ∂κ x = ∫⁻ ω, Ψ₁ (x, ω) ∂κ x := fun x =>
      (lintegral_indicator hRT _).symm
    have e2 : ∀ x, ∫⁻ ω in R ⁻¹' T, f (x, R ω) ∂κ x = ∫⁻ ω, Ψ₂ (x, ω) ∂κ x := fun x => by
      rw [← lintegral_indicator hRT]; rfl
    simp only [e1, e2]
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hΨ₁.lintegral_kernel_prod_right'
      hΨ₂.lintegral_kernel_prod_right' fun S hS _ => ?_
    rw [hfib Ψ₁ hΨ₁ S hS, hfib Ψ₂ hΨ₂ S hS]
    have h3 := hrect (S ×ˢ T) (hS.prod hT)
    have h4 : W ⁻¹' (S ×ˢ T) = y ⁻¹' S ∩ R ⁻¹' T := rfl
    rw [h4, inter_comm, ← setLIntegral_indicator hRT, ← setLIntegral_indicator hRT] at h3
    exact h3
  -- in the fibres the coded value is `f`
  have hgood : ∀ᵐ x ∂P.map y, A x → ∀ᵐ ω ∂κ x, φ (E ω) = f (x, R ω) := by
    filter_upwards [hcount, h, hκK] with x h1 h2 h3 hA
    obtain ⟨g, hg, hgE⟩ := h2 hA
    rw [← h3] at hgE
    have hfx : Measurable fun z => f (x, z) := hf.comp measurable_prodMk_left
    have hφg : Measurable fun z => φ (g z) := hφ.measurable.comp hg
    have h4 : (fun z => φ (g z)) =ᵐ[(κ x).map R] fun z => f (x, z) := by
      have : IsFiniteMeasure ((κ x).map R) := Measure.isFiniteMeasure_map _ _
      refine ae_eq_of_rat hφg hfx ?_ fun a b => ?_
      · refine ne_top_of_le_ne_top ?_ (lintegral_mono fun z => hφ4 (g z))
        rw [lintegral_const]
        exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
      · have hT : MeasurableSet (embeddingReal Z ⁻¹' Ioo (a : ℝ) b) :=
          (measurableEmbedding_embeddingReal Z).measurable measurableSet_Ioo
        rw [setLIntegral_map hT hφg hR, setLIntegral_map hT hfx hR, ← h1 a b]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hgE] with ω hω
        show φ (g (R ω)) = _
        rw [hω]
    have h5 := ae_of_ae_map hR.aemeasurable h4
    filter_upwards [h5, hgE] with ω h6 h7
    rw [h7]; exact h6
  -- back to the whole space
  obtain ⟨inv, hinv, hinvφ⟩ := hφ.exists_measurable_extend (measurable_id : Measurable (id : C → C))
    fun _ => inferInstance
  refine ⟨fun p => inv (f p), hinv.comp hf, ?_⟩
  set B : Set (Y × Ω) := {q | φ (E q.2) ≠ f (q.1, R q.2)}
  have hB : MeasurableSet B := (measurableSet_eq_fun (hXm.comp measurable_snd)
    (hf.comp (measurable_fst.prodMk (hR.comp measurable_snd)))).compl
  set S : Set Y := {x | κ x (Prod.mk x ⁻¹' B) = 0}
  have hS : MeasurableSet S := (Kernel.measurable_kernel_prodMk_left hB) (measurableSet_singleton 0)
  have h1 : ∀ᵐ ω ∂P, A (y ω) → y ω ∈ S := ae_of_ae_map hy.aemeasurable (hgood.mono fun x hx hA => ae_iff.1 (hx hA))
  have h2 : ∀ᵐ ω ∂P, y ω ∈ S → (y ω, id ω) ∉ B := by
    have h3 : ∀ᵐ q ∂(P.map y) ⊗ₘ κ, q.1 ∈ S → q ∉ B := by
      rw [Measure.ae_compProd_iff (by
        exact ((measurable_fst hS).compl.union hB.compl).congr (by ext q; simp [imp_iff_not_or]))]
      refine .of_forall fun x => ?_
      by_cases hx : x ∈ S
      · have : ∀ᵐ ω ∂κ x, (x, ω) ∉ B := measure_eq_zero_iff_ae_notMem.1 hx
        exact this.mono fun ω h _ => h
      · exact .of_forall fun ω h => absurd h hx
    rw [← hlaw] at h3
    exact ae_of_ae_map (hy.prodMk measurable_id).aemeasurable h3
  filter_upwards [h1, h2] with ω h3 h4 hA
  have h5 : φ (E ω) = f (y ω, R ω) := not_not.1 (h4 (h3 hA))
  rw [← h5]
  exact (congrFun hinvφ (E ω)).symm

end Joint

end IGBlueprint.Lib.N27_3Fin
