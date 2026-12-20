import IGBlueprint.Lib.N1_1Cond
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- A bounded jointly measurable test of observed history and fresh output can
be integrated using its specified conditional kernel. -/
theorem integral_given_complex {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {f : X × Y → ℂ} (hf : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ 1) {v : X → ℂ}
    (hv : ∀ᵐ x ∂P.map F, (∫ y, f (x,y) ∂K x) = v x) :
    AEMeasurable (v ∘ F) P ∧
      (∫ ω, f (F ω,G ω) ∂P) = ∫ ω, v (F ω) ∂P := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  haveI : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  let g := fun x => ∫ y, f (x,y) ∂κ x
  have hgm : Measurable g := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hgv : g =ᵐ[P.map F] v := by
    filter_upwards [hκK,hv] with x hx hy
    change (∫ y, f (x,y) ∂κ x) = v x
    rwa [hx]
  have he : g ∘ F =ᵐ[P] v ∘ F := ae_of_ae_map hG.1 (p := fun x => g x = v x) hgv
  refine ⟨(hgm.comp_aemeasurable hG.1).congr he,?_⟩
  rw [← integral_map (hG.1.prodMk hG.2.1) hf.aestronglyMeasurable,hFG,
    Measure.integral_compProd (Integrable.of_bound hf.aestronglyMeasurable (C := 1)
      (Eventually.of_forall hb)),integral_map hG.1 hgm.aestronglyMeasurable]
  exact integral_congr_ae he

end IGBlueprint.Lib.N21_2
