import IGBlueprint.Lib.N75_1FinGir
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Node 75.1: weights and conditional laws

`given_joint`: the joint law of a conditional law. `weight_fst`, `weight_snd`: a weight which depends on the first, resp. the second, observation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A measurable family of laws as a kernel. -/
def ker {k : X → Measure Y} (hk : Measurable k) : Kernel X Y := ⟨k, hk⟩

theorem ker_markov {k : X → Measure Y} {hk : Measurable k} (h : ∀ x, IsProbabilityMeasure (k x)) : IsMarkovKernel (ker hk) := ⟨h⟩

theorem given_joint {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {k : X → Measure Y} (h : Given P F G k)
    (hk : Measurable k) (hp : ∀ x, IsProbabilityMeasure (k x)) : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ ker hk := by
  haveI := ker_markov (hk := hk) hp
  haveI : IsFiniteMeasure (P.map F) := inferInstance
  haveI : IsFiniteMeasure (P.map fun ω => (F ω, G ω)) := inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hm := h.1.prodMk h.2.1
  rw [Measure.map_apply_of_aemeasurable hm (hA.prod hB), Measure.compProd_apply_prod hA hB]
  refine (h.2.2.2.2 A B hA hB).trans ?_
  rw [Measure.restrict_map_of_aemeasurable h.1 hA, lintegral_map' _ h.1.restrict]
  · rfl
  · exact ((Measure.measurable_coe hB).comp hk).aemeasurable

/-- A weight of the second observation. -/
theorem weight_snd {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {k : X → Measure Y} {hk : Measurable k} (hp : ∀ x, IsProbabilityMeasure (k x)) (hj : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ ker hk)
    {w : Y → ℝ} (hw : Measurable w) {g : Y → Z} (hg : Measurable g) {k' : X → Measure Z} (hk' : Measurable k') (hp' : ∀ x, IsProbabilityMeasure (k' x))
    (hkk : ∀ᵐ x ∂P.map F, (weight (k x) w).map g = k' x) :
    (weight P (w ∘ G)).map (fun ω => (F ω, g (G ω))) = (P.map F) ⊗ₘ ker hk' := by
  haveI := ker_markov (hk := hk) hp
  haveI := ker_markov (hk := hk') hp'
  have hac : weight P (w ∘ G) ≪ P := withDensity_absolutelyContinuous _ _
  have hwm : Measurable fun y => ENNReal.ofReal (w y) := hw.ennreal_ofReal
  have key {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
      (weight P (w ∘ G)).map (fun ω => (F ω, g (G ω))) (A ×ˢ B) = ∫⁻ x in A, k' x B ∂P.map F := by
    have hm : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hG
    have hm2 : AEMeasurable (fun ω => (F ω, g (G ω))) P := hF.prodMk (hg.comp_aemeasurable hG)
    have hS : MeasurableSet (A ×ˢ (g ⁻¹' B)) := hA.prod (hg hB)
    have hf : Measurable fun y : X × Y => (A ×ˢ (g ⁻¹' B)).indicator (fun y => ENNReal.ofReal (w y.2)) y :=
      (hwm.comp measurable_snd).indicator hS
    have h1 : (weight P (w ∘ G)).map (fun ω => (F ω, g (G ω))) (A ×ˢ B) =
        ∫⁻ y, (A ×ˢ (g ⁻¹' B)).indicator (fun y => ENNReal.ofReal (w y.2)) y ∂P.map (fun ω => (F ω, G ω)) := by
      rw [lintegral_map' hf.aemeasurable hm, Measure.map_apply_of_aemeasurable (hm2.mono_ac hac) (hA.prod hB)]
      unfold weight
      rw [withDensity_apply₀ _ (hm2.nullMeasurableSet_preimage (hA.prod hB)), ← lintegral_indicator₀ (hm2.nullMeasurableSet_preimage (hA.prod hB))]
      rfl
    rw [h1, hj, Measure.lintegral_compProd hf, ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [hkk] with x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, ← hx, Measure.map_apply hg hB]
      unfold weight
      rw [withDensity_apply _ (hg hB), ← lintegral_indicator (hg hB)]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ g ⁻¹' B
      · rw [indicator_of_mem (show (x,y) ∈ A ×ˢ (g ⁻¹' B) from ⟨hxA,hy⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h : (x,y) ∈ A ×ˢ (g ⁻¹' B) => hy h.2), indicator_of_notMem hy]
    · rw [indicator_of_notMem hxA]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun h : (x,y) ∈ A ×ˢ (g ⁻¹' B) => hxA h.1) _
  have hfin : IsFiniteMeasure ((weight P (w ∘ G)).map (fun ω => (F ω, g (G ω)))) := ⟨by
    rw [← univ_prod_univ, key MeasurableSet.univ MeasurableSet.univ]
    refine (lintegral_mono fun x => (hp' x).measure_univ.le).trans_lt ?_
    rw [setLIntegral_const, one_mul]
    exact measure_lt_top _ _⟩
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [key hA hB, Measure.compProd_apply_prod hA hB]
  rfl

/-- A weight of the first observation. -/
theorem weight_fst {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {k : X → Measure Y} {hk : Measurable k} (hp : ∀ x, IsProbabilityMeasure (k x)) (hj : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ ker hk)
    {w : X → ℝ} (hw : Measurable w) [IsFiniteMeasure (weight P (w ∘ F))] :
    (weight P (w ∘ F)).map (fun ω => (F ω, G ω)) = ((weight P (w ∘ F)).map F) ⊗ₘ ker hk := by
  haveI := ker_markov (hk := hk) hp
  have hac : weight P (w ∘ F) ≪ P := withDensity_absolutelyContinuous _ _
  have hwm : Measurable fun y => ENNReal.ofReal (w y) := hw.ennreal_ofReal
  have hm : AEMeasurable (fun ω => (F ω, G ω)) P := hF.prodMk hG
  have h1 : (weight P (w ∘ F)).map F = (P.map F).withDensity fun x => ENNReal.ofReal (w x) := by
    ext A hA
    rw [Measure.map_apply_of_aemeasurable (hF.mono_ac hac) hA, withDensity_apply _ hA]
    unfold weight
    rw [withDensity_apply₀ _ (hF.nullMeasurableSet_preimage hA), Measure.restrict_map_of_aemeasurable hF hA,
      lintegral_map' hwm.aemeasurable hF.restrict]
    rfl
  haveI : IsFiniteMeasure ((weight P (w ∘ F)).map fun ω => (F ω, G ω)) := inferInstance
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have hS : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hf : Measurable fun y : X × Y => (A ×ˢ B).indicator (fun y => ENNReal.ofReal (w y.1)) y := (hwm.comp measurable_fst).indicator hS
  have h2 : (weight P (w ∘ F)).map (fun ω => (F ω, G ω)) (A ×ˢ B) =
      ∫⁻ y, (A ×ˢ B).indicator (fun y => ENNReal.ofReal (w y.1)) y ∂P.map (fun ω => (F ω, G ω)) := by
    rw [lintegral_map' hf.aemeasurable hm, Measure.map_apply_of_aemeasurable (hm.mono_ac hac) hS]
    unfold weight
    rw [withDensity_apply₀ _ (hm.nullMeasurableSet_preimage hS), ← lintegral_indicator₀ (hm.nullMeasurableSet_preimage hS)]
    rfl
  rw [h2, hj, Measure.lintegral_compProd hf, Measure.compProd_apply_prod hA hB, h1,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hwm (Kernel.measurable_coe _ hB) hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, Pi.mul_apply, ← lintegral_indicator_const hB]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (show (x,y) ∈ A ×ˢ B from ⟨hxA,hy⟩), indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h : (x,y) ∈ A ×ˢ B => hy h.2), indicator_of_notMem hy]
  · rw [indicator_of_notMem hxA]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun h : (x,y) ∈ A ×ˢ B => hxA h.1) _

end IGBlueprint.Lib.N75_1Fin
