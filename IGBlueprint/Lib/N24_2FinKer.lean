import IGBlueprint.Lib.N21_2FinGiven
import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N22_1FinMeas

/-!
# Node 24.2: conditional kernels and their fibres

* `exists_givenL`, `exists_givenL_code`: regular conditional laws.
* `fibers_of_givenL`: a conditional law over `ν ⊗ₘ κ` holds on almost every fibre.
* `ae_map_of_joint`: two kernels with the same joint law of an image have the same fibre images.
* `ae_int_eq`: equal integrals over all events give equal conditional integrals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_2Fin

variable {Ω X Y Z C S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace C] [MeasurableSpace S]

theorem exists_givenL {P : Measure Ω} [IsFiniteMeasure P] [StandardBorelSpace C] [Nonempty C]
    {F : Ω → X} {G : Ω → C} (hF : Measurable F) (hG : Measurable G) :
    ∃ κ : Kernel X C, IsMarkovKernel κ ∧ GivenL P F G κ :=
  ⟨condDistrib G F P, inferInstance, givenL_of_map_eq hF.aemeasurable hG.aemeasurable
    (compProd_map_condDistrib hF.aemeasurable hG.aemeasurable).symm⟩

/-- Regular conditional laws in a space coded almost surely by a standard Borel space. -/
theorem exists_givenL_code {P : Measure Ω} [IsFiniteMeasure P] [StandardBorelSpace S] [Nonempty S]
    {F : Ω → X} {G : Ω → C} (hF : Measurable F) (hG : Measurable G) {c : C → S} {d : S → C}
    (hc : Measurable c) (hd : Measurable d) (hdc : ∀ᵐ ω ∂P, d (c (G ω)) = G ω) :
    ∃ κ : Kernel X C, IsMarkovKernel κ ∧ GivenL P F G κ := by
  obtain ⟨κ, hκ, h⟩ := exists_givenL (P := P) hF (hc.comp hG)
  refine ⟨κ.map d, Kernel.IsMarkovKernel.map κ hd, ?_⟩
  have h1 := h.output (K' := κ.map d) (T := fun x => d x.2) (hd.comp measurable_snd)
    (ae_of_all _ fun ω => by rw [Kernel.map_apply _ hd])
  exact h1.congr (ae_eq_refl _) hdc

/-- **Conditional laws restrict to fibres.** -/
theorem fibers_of_givenL {ν : Measure Z} [IsFiniteMeasure ν] {κ : Kernel Z Y} [IsMarkovKernel κ]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.CountablyGenerated C]
    {F : Y → X} {G : Y → C} (hF : Measurable F) (hG : Measurable G) {K : Kernel (Z × X) C}
    [IsMarkovKernel K] (h : GivenL (ν ⊗ₘ κ) (fun q => (q.1, F q.2)) (fun q => G q.2) K) :
    ∀ᵐ z ∂ν, GivenL (κ z) F G (Kernel.sectR K z) := by
  have hFG : Measurable fun y => (F y, G y) := hF.prodMk hG
  have := Kernel.IsMarkovKernel.map κ hF
  have := Kernel.IsMarkovKernel.map κ hFG
  have key : ν ⊗ₘ (κ.map fun y => (F y, G y)) = ν ⊗ₘ ((κ.map F) ⊗ₖ K) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h1 := h.test (fun x => f (x.1.1, (x.1.2, x.2)))
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    have hf1 : Measurable fun q : Z × Y => f (q.1, (F q.2, G q.2)) :=
      hf.comp (measurable_fst.prodMk (hFG.comp measurable_snd))
    have hf2 : Measurable fun q : (Z × X) × C => f (q.1.1, (q.1.2, q.2)) :=
      hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hf3 : Measurable fun q : Z × X => ∫⁻ c, f (q.1, (q.2, c)) ∂K q :=
      hf2.lintegral_kernel_prod_right'
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
    rw [Measure.lintegral_compProd (f := fun q : Z × Y => f (q.1, (F q.2, G q.2))) hf1,
      Measure.lintegral_compProd (f := fun q : Z × Y => ∫⁻ c, f (q.1, (F q.2, c)) ∂K (q.1, F q.2))
        (hf3.comp (measurable_fst.prodMk (hF.comp measurable_snd)))] at h1
    refine Eq.trans (lintegral_congr fun z => ?_) (h1.trans (lintegral_congr fun z => ?_))
    · rw [Kernel.map_apply _ hFG,
        lintegral_map (f := fun b => f (z, b)) (hf.comp measurable_prodMk_left) hFG]
    · rw [Kernel.lintegral_compProd _ _ _ (f := fun b => f (z, b)) (hf.comp measurable_prodMk_left),
        Kernel.map_apply _ hF, lintegral_map (f := fun x => ∫⁻ c, f (z, (x, c)) ∂K (z, x))
          (hf3.comp measurable_prodMk_left) hF]
  filter_upwards [Kernel.ae_eq_of_compProd_eq key] with z hz
  refine givenL_of_map_eq hF.aemeasurable hG.aemeasurable ?_
  rw [Kernel.map_apply _ hFG, Kernel.compProd_apply_eq_compProd_sectR, Kernel.map_apply _ hF] at hz
  exact hz

/-- Two kernels with the same joint law of the base and an image have the same fibre images. -/
theorem ae_map_of_joint {ν : Measure Z} [IsFiniteMeasure ν] {κ κ' : Kernel Z Y} [IsMarkovKernel κ]
    [IsMarkovKernel κ'] [MeasurableSpace.CountablyGenerated X] {F : Y → X} (hF : Measurable F)
    (h : (ν ⊗ₘ κ).map (fun q => (q.1, F q.2)) = (ν ⊗ₘ κ').map fun q => (q.1, F q.2)) :
    ∀ᵐ z ∂ν, (κ z).map F = (κ' z).map F := by
  have := Kernel.IsMarkovKernel.map κ hF
  have := Kernel.IsMarkovKernel.map κ' hF
  have hm : Measurable fun q : Z × Y => (q.1, F q.2) := measurable_fst.prodMk (hF.comp measurable_snd)
  have e : ∀ (η : Kernel Z Y) [IsMarkovKernel η],
      (ν ⊗ₘ η).map (fun q => (q.1, F q.2)) = ν ⊗ₘ (η.map F) := by
    intro η _
    have := Kernel.IsMarkovKernel.map η hF
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hm, Measure.lintegral_compProd (f := fun q : Z × Y => f (q.1, F q.2)) (hf.comp hm),
      Measure.lintegral_compProd hf]
    refine lintegral_congr fun z => ?_
    rw [Kernel.map_apply _ hF, lintegral_map (f := fun b => f (z, b)) (hf.comp measurable_prodMk_left) hF]
  rw [e κ, e κ'] at h
  filter_upwards [Kernel.ae_eq_of_compProd_eq h] with z hz
  rwa [Kernel.map_apply _ hF, Kernel.map_apply _ hF] at hz

theorem measurable_int (μ : Kernel X C) [IsMarkovKernel μ] {f : C → ℂ} (hf : Measurable f) :
    Measurable fun x => ∫ c, f c ∂μ x :=
  (hf.stronglyMeasurable.integral_kernel (κ := μ)).measurable

theorem norm_int_le (μ : Kernel X C) [IsMarkovKernel μ] {f : C → ℂ} (hb : ∀ c, ‖f c‖ ≤ 1) (x : X) :
    ‖∫ c, f c ∂μ x‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ x) (ae_of_all _ hb)
  simpa using this

/-- **Equal integrals over the events in `E` give equal conditional integrals on `E`.** -/
theorem ae_int_eq {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Ω → X}
    {G : Ω → C} (hF : Measurable F) (hm : P.map F = Q.map F) {μ μ' : Kernel X C} [IsMarkovKernel μ]
    [IsMarkovKernel μ'] (h : GivenL P F G μ) (h' : GivenL Q F G μ') {f f' : C → ℂ}
    (hf : Measurable f) (hf' : Measurable f') (hb : ∀ c, ‖f c‖ ≤ 1) (hb' : ∀ c, ‖f' c‖ ≤ 1) {k : ℂ}
    {E : Set X} (hE : MeasurableSet E)
    (he : ∀ B, MeasurableSet B → B ⊆ E →
      ∫ ω in F ⁻¹' B, f (G ω) ∂P = k * ∫ ω in F ⁻¹' B, f' (G ω) ∂Q) :
    ∀ᵐ x ∂P.map F, x ∈ E → ∫ c, f c ∂μ x = k * ∫ c, f' c ∂μ' x := by
  have hp : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  set u : X → ℂ := fun x => ∫ c, f c ∂μ x with hu
  set v : X → ℂ := fun x => ∫ c, f' c ∂μ' x with hv
  have hum : Measurable u := measurable_int μ hf
  have hvm : Measurable v := measurable_int μ' hf'
  have hui : Integrable u (P.map F) := Integrable.of_bound hum.aestronglyMeasurable 1
    (ae_of_all _ fun x => norm_int_le μ hb x)
  have hvi : Integrable v (P.map F) := Integrable.of_bound hvm.aestronglyMeasurable 1
    (ae_of_all _ fun x => norm_int_le μ' hb' x)
  have key : E.indicator u =ᵐ[P.map F] E.indicator fun x => k * v x := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hui.indicator hE)
      ((hvi.const_mul k).indicator hE) fun s hs _ => ?_
    rw [setIntegral_indicator hE, setIntegral_indicator hE, integral_const_mul]
    have hB := hs.inter hE
    have e1 := h.setIntegral (f := fun x => f x.2) (hf.comp measurable_snd) (fun x => hb _) hB
    have e2 := h'.setIntegral (f := fun x => f' x.2) (hf'.comp measurable_snd) (fun x => hb' _) hB
    have e3 := he _ hB inter_subset_right
    rw [setIntegral_map hB hum.aestronglyMeasurable hF.aemeasurable]
    rw [hm, setIntegral_map hB hvm.aestronglyMeasurable hF.aemeasurable]
    exact e1.symm.trans (e3.trans (congrArg _ e2))
  filter_upwards [key] with x hx hxE
  rwa [indicator_of_mem hxE, indicator_of_mem hxE] at hx

end IGBlueprint.Lib.N24_2Fin
