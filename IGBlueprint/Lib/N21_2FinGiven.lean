import IGBlueprint.Laws
import IGBlueprint.Lib.N20_0Given

/-! # Node 21.2: conditional laws tested against functions

`GivenL P F G K` is the disintegration `Given P F G K` for a Markov kernel `K`, tested against all
measurable functions of the pair. In this form it is stable under a change of the output that may
depend on the observation (`GivenL.output`), under a coarser observation (`GivenL.coarsen`) and under
averaging over a parameter (`givenL_of_fibers`). -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N21_2Fin

variable {Ω X Y Z C C' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace C']

structure GivenL (P : Measure Ω) (F : Ω → X) (G : Ω → C) (K : Kernel X C) : Prop where
  mF : AEMeasurable F P
  mG : AEMeasurable G P
  test : ∀ f : X × C → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, ∫⁻ c, f (F ω, c) ∂K (F ω) ∂P

theorem GivenL.map_eq {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C} {K : Kernel X C}
    [IsMarkovKernel K] (h : GivenL P F G K) :
    P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ K := by
  ext S hS
  have : IsFiniteMeasure (P.map F) := inferInstance
  rw [Measure.map_apply_of_aemeasurable (h.mF.prodMk h.mG) hS, Measure.compProd_apply hS,
    lintegral_map' (Kernel.measurable_kernel_prodMk_left hS).aemeasurable h.mF]
  have h1 := h.test (S.indicator 1) (measurable_one.indicator hS)
  have h2 : ∫⁻ ω, S.indicator 1 (F ω, G ω) ∂P = P ((fun ω => (F ω, G ω)) ⁻¹' S) := by
    rw [← lintegral_indicator_one₀ ((h.mF.prodMk h.mG).nullMeasurableSet_preimage hS)]
    rfl
  rw [← h2, h1]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
  rfl

theorem givenL_of_map_eq {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C}
    {K : Kernel X C} [IsMarkovKernel K] (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (h : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ K) : GivenL P F G K := by
  refine ⟨hF, hG, fun f hf => ?_⟩
  rw [← lintegral_map' (f := f) hf.aemeasurable (hF.prodMk hG), h, Measure.lintegral_compProd hf]
  exact lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable hF

theorem GivenL.given {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C} {K : Kernel X C}
    [IsMarkovKernel K] (h : GivenL P F G K) : Given P F G K := by
  refine ⟨h.mF, h.mG, K.measurable.aemeasurable, Eventually.of_forall fun x => inferInstance,
    fun A B hA hB => ?_⟩
  have h1 := h.test ((A ×ˢ B).indicator 1) (measurable_one.indicator (hA.prod hB))
  have h2 : ∫⁻ ω, (A ×ˢ B).indicator 1 (F ω, G ω) ∂P = P {ω | F ω ∈ A ∧ G ω ∈ B} := by
    exact lintegral_indicator_one₀ (s := F ⁻¹' A ∩ G ⁻¹' B)
      ((h.mF.nullMeasurableSet_preimage hA).inter (h.mG.nullMeasurableSet_preimage hB))
  rw [← h2, h1, ← lintegral_indicator₀ (h.mF.nullMeasurableSet_preimage hA)]
  refine lintegral_congr fun ω => ?_
  by_cases hω : F ω ∈ A
  · rw [indicator_of_mem (show ω ∈ F ⁻¹' A from hω), ← lintegral_indicator_one hB]
    refine lintegral_congr fun c => ?_
    by_cases hc : c ∈ B
    · rw [indicator_of_mem (show (F ω, c) ∈ A ×ˢ B from ⟨hω, hc⟩), indicator_of_mem hc]; rfl
    · rw [indicator_of_notMem (show (F ω, c) ∉ A ×ˢ B from fun h => hc h.2), indicator_of_notMem hc]
  · rw [indicator_of_notMem (show ω ∉ F ⁻¹' A from hω)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun c => ?_)
    exact indicator_of_notMem (show (F ω, c) ∉ A ×ˢ B from fun h => hω h.1) _

theorem givenL_of_given {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C}
    {K₀ : X → Measure C} {K : Kernel X C} [IsMarkovKernel K] (h : Given P F G K₀)
    (he : ∀ᵐ ω ∂P, K₀ (F ω) = K (F ω)) : GivenL P F G K := by
  refine givenL_of_map_eq h.1 h.2.1 ?_
  have : IsFiniteMeasure (P.map F) := inferInstance
  have : IsFiniteMeasure (P.map fun ω => (F ω, G ω)) := inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) (hA.prod hB),
    Measure.compProd_apply_prod hA hB]
  have h1 := h.2.2.2.2 A B hA hB
  have h2 : (fun ω => (F ω, G ω)) ⁻¹' (A ×ˢ B) = {ω | F ω ∈ A ∧ G ω ∈ B} := rfl
  rw [h2, h1, Measure.restrict_map_of_aemeasurable h.1 hA,
    lintegral_map' (K.measurable_coe hB).aemeasurable h.1.restrict]
  exact lintegral_congr_ae (ae_restrict_of_ae (he.mono fun ω hω => congrArg (fun μ : Measure C => μ B) hω))

theorem GivenL.congr {P : Measure Ω} {F F' : Ω → X} {G G' : Ω → C} {K : Kernel X C}
    (h : GivenL P F G K) (hF : F =ᵐ[P] F') (hG : G =ᵐ[P] G') : GivenL P F' G' K := by
  refine ⟨h.mF.congr hF, h.mG.congr hG, fun f hf => ?_⟩
  have h1 : ∫⁻ ω, f (F ω, G ω) ∂P = ∫⁻ ω, f (F' ω, G' ω) ∂P :=
    lintegral_congr_ae ((hF.and hG).mono fun ω hω => by
      show f (F ω, G ω) = f (F' ω, G' ω)
      rw [hω.1, hω.2])
  have h2 : ∫⁻ ω, ∫⁻ c, f (F ω, c) ∂K (F ω) ∂P = ∫⁻ ω, ∫⁻ c, f (F' ω, c) ∂K (F' ω) ∂P :=
    lintegral_congr_ae (hF.mono fun ω hω => by
      show ∫⁻ c, f (F ω, c) ∂K (F ω) = ∫⁻ c, f (F' ω, c) ∂K (F' ω)
      rw [hω])
  rw [← h1, ← h2, h.test f hf]

/-- The output may be changed by a map that depends on the observation. -/
theorem GivenL.output {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C} {K' : Kernel X C'}
    (h : GivenL P F G K) {T : X × C → C'} (hT : Measurable T)
    (hK : ∀ᵐ ω ∂P, (K (F ω)).map (fun c => T (F ω, c)) = K' (F ω)) :
    GivenL P F (fun ω => T (F ω, G ω)) K' := by
  refine ⟨h.mF, hT.comp_aemeasurable (h.mF.prodMk h.mG), fun f hf => ?_⟩
  rw [h.test (fun x => f (x.1, T x)) (hf.comp (measurable_fst.prodMk hT))]
  refine lintegral_congr_ae (hK.mono fun ω hω => ?_)
  show ∫⁻ c, f (F ω, T (F ω, c)) ∂K (F ω) = ∫⁻ c, f (F ω, c) ∂K' (F ω)
  rw [← hω]
  exact (lintegral_map (f := fun c => f (F ω, c)) (hf.comp measurable_prodMk_left)
    (hT.comp measurable_prodMk_left)).symm

/-- A coarser observation, when the kernel depends on it only. -/
theorem GivenL.coarsen {P : Measure Ω} {F : Ω → X} {G : Ω → C} {K : Kernel X C} {K' : Kernel Z C}
    (h : GivenL P F G K) {g : X → Z} (hg : Measurable g) (hK : ∀ᵐ ω ∂P, K (F ω) = K' (g (F ω))) :
    GivenL P (fun ω => g (F ω)) G K' := by
  refine ⟨hg.comp_aemeasurable h.mF, h.mG, fun f hf => ?_⟩
  rw [h.test (fun x => f (g x.1, x.2)) (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))]
  exact lintegral_congr_ae (hK.mono fun ω hω => by
    show ∫⁻ c, f (g (F ω), c) ∂K (F ω) = _
    rw [hω])

/-- Disintegrations on almost every fiber give a disintegration of the average. -/
theorem givenL_of_fibers {ν : Measure Z} [SFinite ν] {κ : Kernel Z Y} [IsSFiniteKernel κ]
    {F : Z × Y → X} {G : Z × Y → C} {K : Kernel X C} [IsSFiniteKernel K] (hF : Measurable F)
    (hG : Measurable G)
    (h : ∀ᵐ z ∂ν, GivenL (κ z) (fun y => F (z, y)) (fun y => G (z, y)) K) :
    GivenL (ν ⊗ₘ κ) F G K := by
  refine ⟨hF.aemeasurable, hG.aemeasurable, fun f hf => ?_⟩
  rw [Measure.lintegral_compProd (f := fun x => f (F x, G x)) (hf.comp (hF.prodMk hG)),
    Measure.lintegral_compProd (f := fun x => ∫⁻ c, f (F x, c) ∂K (F x))
      (hf.lintegral_kernel_prod_right'.comp hF)]
  exact lintegral_congr_ae (h.mono fun z hz => hz.test f hf)

/-- Transfer along a map. -/
theorem GivenL.of_map {P : Measure Ω} {R : Ω → Y} (hR : AEMeasurable R P) {F : Y → X} {G : Y → C}
    {K : Kernel X C} [IsSFiniteKernel K] (h : GivenL (P.map R) F G K) :
    GivenL P (F ∘ R) (G ∘ R) K := by
  refine ⟨h.mF.comp_aemeasurable hR, h.mG.comp_aemeasurable hR, fun f hf => ?_⟩
  have h1 := h.test f hf
  rwa [lintegral_map' (f := fun x => f (F x, G x)) (hf.comp_aemeasurable (h.mF.prodMk h.mG)) hR,
    lintegral_map' (f := fun x => ∫⁻ c, f (F x, c) ∂K (F x))
      (hf.lintegral_kernel_prod_right'.comp_aemeasurable h.mF) hR] at h1

/-- Part of the output. -/
theorem GivenL.setIntegral {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → C}
    {K : Kernel X C} [IsMarkovKernel K] (h : GivenL P F G K) {f : X × C → ℂ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) {A : Set X} (hA : MeasurableSet A) :
    ∫ ω in F ⁻¹' A, f (F ω, G ω) ∂P = ∫ ω in F ⁻¹' A, ∫ c, f (F ω, c) ∂K (F ω) ∂P := by
  have hm := h.map_eq
  have : IsFiniteMeasure (P.map F) := inferInstance
  have hA' : MeasurableSet (A ×ˢ (univ : Set C)) := hA.prod MeasurableSet.univ
  have h1 : ∫ x in A ×ˢ univ, f x ∂P.map (fun ω => (F ω, G ω)) = ∫ ω in F ⁻¹' A, f (F ω, G ω) ∂P := by
    rw [setIntegral_map hA' hf.aestronglyMeasurable (h.mF.prodMk h.mG)]
    congr 2
    ext ω; simp
  have hi : IntegrableOn f (A ×ˢ univ) ((P.map F) ⊗ₘ K) :=
    ((integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)).integrableOn
  rw [← h1, hm, Measure.setIntegral_compProd hA MeasurableSet.univ hi]
  simp only [Measure.restrict_univ]
  rw [setIntegral_map hA ((hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).aestronglyMeasurable) h.mF]

end IGBlueprint.Lib.N21_2Fin
