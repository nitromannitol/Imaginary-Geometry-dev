import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.AeFactor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-- Appending a function of the first coordinate to the first marginal preserves the
kernel of the second coordinate. -/
theorem compProd_map_first_graph {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] {T : X → Z} (hT : Measurable T) :
    (μ ⊗ₘ κ).map (Prod.map (fun x => (T x, x)) id) =
      (μ.map (fun x => (T x, x))) ⊗ₘ (κ.prodMkLeft Z) := by
  have hf : Measurable (fun x => (T x, x)) := hT.prodMk measurable_id
  have hm : Measurable (Prod.map (fun x => (T x, x)) (id : Y → Y)) :=
    hf.prodMap measurable_id
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    change MeasurableSet A at hA
    change MeasurableSet B at hB
    rw [Measure.map_apply hm (hA.prod hB)]
    change (μ ⊗ₘ κ) (((fun x : X => (T x, x)) ⁻¹' A) ×ˢ B) = _
    rw [Measure.compProd_apply_prod (hA.preimage hf) hB, Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA ((κ.prodMkLeft Z).measurable_coe hB) hf]
    rfl
  · simp [Measure.map_apply hm, Measure.map_apply hf]

/-- A specified conditional law is preserved under disintegration by any measurable
function of the conditioning data. This remains true when that law is only specified
almost everywhere and does not define a globally measurable kernel. -/
theorem ae_given_condDistrib {Ω X Y Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {T : X → Z}
    (hF : Measurable F) (hG : Measurable G) (hT : Measurable T) {K : X → Measure Y}
    (h : Given P F G K) :
    ∀ᵐ z ∂P.map (T ∘ F), Given (condDistrib id (T ∘ F) P z) F G K := by
  let H := T ∘ F
  let A := fun ω : Ω => (F ω, G ω)
  let δ := condDistrib F H P
  let η := condDistrib id H P
  have hH : Measurable H := hT.comp hF
  have hA : Measurable A := hF.prodMk hG
  have hf : Measurable (fun x => (T x, x)) := hT.prodMk measurable_id
  have hm : Measurable (Prod.map (fun x => (T x, x)) (id : Y → Y)) :=
    hf.prodMap measurable_id
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd h
  letI := hκ
  let ξ := κ.prodMkLeft Z
  have htriple : P.map (fun ω => ((H ω, F ω), G ω)) =
      (P.map H) ⊗ₘ δ ⊗ₘ ξ := by
    calc
      _ = (P.map A).map (Prod.map (fun x => (T x, x)) id) := by
        rw [Measure.map_map hm hA]
        rfl
      _ = (P.map (fun ω => (H ω, F ω))) ⊗ₘ ξ := by
        rw [show P.map A = (P.map F) ⊗ₘ κ from hpair,
          compProd_map_first_graph _ _ hT, Measure.map_map hf hF]
        rfl
      _ = _ := by rw [← compProd_map_condDistrib hH.aemeasurable hF.aemeasurable]
  have hjoint : P.map (fun ω => (H ω, A ω)) = (P.map H) ⊗ₘ (δ ⊗ₖ ξ) := by
    rw [← Measure.compProd_assoc', ← htriple, Measure.map_map
      MeasurableEquiv.prodAssoc.measurable ((hH.prodMk hF).prodMk hG)]
    rfl
  have hδξ := condDistrib_ae_eq_of_measure_eq_compProd hH.aemeasurable hA.aemeasurable hjoint
  have hηA : condDistrib A H P =ᵐ[P.map H] η.map A :=
    condDistrib_comp (μ := P) hH.aemeasurable aemeasurable_id hA
  have hηF : condDistrib F H P =ᵐ[P.map H] η.map F :=
    condDistrib_comp (μ := P) hH.aemeasurable aemeasurable_id hF
  have hκP : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF.aemeasurable hκK
  have hηP : η ∘ₘ (P.map H) = P := by
    rw [show η = condDistrib id H P from rfl, condDistrib_comp_map hH.aemeasurable aemeasurable_id,
      Measure.map_id]
  have hfiber : ∀ᵐ z ∂P.map H, ∀ᵐ ω ∂η z, κ (F ω) = K (F ω) :=
    Measure.ae_ae_of_ae_comp (hηP.symm ▸ hκP)
  filter_upwards [hδξ, hηA, hηF, hfiber] with z hz hza hzf hzk
  have hjoint' : (η z).map A = ((η z).map F) ⊗ₘ κ := by
    rw [← Kernel.map_apply _ hA, ← hza, hz, Kernel.compProd_apply_eq_compProd_sectR,
      show Kernel.sectR ξ z = κ from Kernel.sectR_prodMkLeft Z κ z,
      show δ z = condDistrib F H P z from rfl, hzf, Kernel.map_apply _ hF]
  have hGκ : Given (η z) F G κ := by
    refine ⟨hF.aemeasurable, hG.aemeasurable, κ.measurable.aemeasurable,
      Eventually.of_forall fun _ => inferInstance, fun B C hB hC => ?_⟩
    change (η z) (A ⁻¹' (B ×ˢ C)) = _
    rw [← Measure.map_apply hA (hB.prod hC), hjoint', Measure.compProd_apply_prod hB hC,
      setLIntegral_map hB (κ.measurable_coe hC) hF]
  exact N14_1.given_kernel_congr hGκ (AeFactor.ae_map_of_ae hF hzk)

end IGBlueprint.Lib.N14_4
