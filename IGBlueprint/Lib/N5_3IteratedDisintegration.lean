import IGBlueprint.Lib.N5_3SampledOrder
import Mathlib.Probability.Kernel.Disintegration.Unique

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- The joint conditional law of a dependent observation and the field
from which it is read. -/
def dependentReadKernel (κ : Kernel X Z) (F : X × Z → Y) : Kernel X (Y × Z) :=
  (Kernel.id ×ₖ κ).map (fun z => (F z,z.2))

theorem dependentReadKernel_apply (κ : Kernel X Z) [IsSFiniteKernel κ] {F : X × Z → Y} (hF : Measurable F) (x : X) :
    dependentReadKernel κ F x = (κ x).map (fun z => (F (x,z),z)) := by
  rw [dependentReadKernel,Kernel.map_apply _ (hF.prodMk measurable_snd),Kernel.prod_apply,
    Kernel.id_apply,Measure.dirac_prod,Measure.map_map (hF.prodMk measurable_snd) measurable_prodMk_left]
  rfl

theorem dependentReadKernel_markov (κ : Kernel X Z) [IsMarkovKernel κ]
    {F : X × Z → Y} (hF : Measurable F) : IsMarkovKernel (dependentReadKernel κ F) := by
  constructor
  intro x
  rw [dependentReadKernel_apply κ hF]
  exact (Measure.isProbabilityMeasure_map_iff ((hF.prodMk measurable_snd).comp measurable_prodMk_left).aemeasurable).2 inferInstance

/-- A second conditional field experiment, jointly measurable in the first
and second observations, has exactly the original full field law. -/
theorem iterated_disintegration [StandardBorelSpace Z] [Nonempty Z]
    [CountableOrCountablyGenerated X Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Z) [IsMarkovKernel κ] {F : X × Z → Y} (hF : Measurable F) :
    ∃ η : Kernel (X × Y) Z, IsMarkovKernel η ∧
      (μ ⊗ₘ κ).map (fun z => ((z.1,F z),z.2)) =
        ((μ ⊗ₘ κ).map (fun z => (z.1,F z))) ⊗ₘ η ∧
      ∀ x, Given (κ x) (fun z => F (x,z)) id (fun y => η (x,y)) := by
  let K := dependentReadKernel κ F
  letI : IsMarkovKernel K := dependentReadKernel_markov κ hF
  let η := K.condKernel
  have hQ : (μ ⊗ₘ κ).map (fun z => (z.1,F z,z.2)) = μ ⊗ₘ K := by
    let T := fun z : X × Z => (z.1,F z,z.2)
    have hT : Measurable T := measurable_fst.prodMk (hF.prodMk measurable_snd)
    ext S hS
    rw [Measure.map_apply hT hS,Measure.compProd_apply (hT hS),Measure.compProd_apply hS]
    refine lintegral_congr fun x => ?_
    have hm : Measurable (fun z : Z => (F (x,z),z)) :=
      (hF.prodMk measurable_snd).comp measurable_prodMk_left
    rw [show K x = (κ x).map (fun z => (F (x,z),z)) from dependentReadKernel_apply κ hF x,
      Measure.map_apply hm (measurable_prodMk_left hS)]
    rfl
  have hJ : (μ ⊗ₘ κ).map (fun z => ((z.1,F z),z.2)) = μ ⊗ₘ K.fst ⊗ₘ η := by
    rw [←Measure.compProd_assoc,K.disintegrate η,←hQ,Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_fst.prodMk (hF.prodMk measurable_snd))]
    rfl
  have hM : (μ ⊗ₘ κ).map (fun z => (z.1,F z)) = μ ⊗ₘ K.fst := by
    have he := congrArg (fun ν : Measure ((X × Y) × Z) => ν.map Prod.fst) hJ
    change (Measure.map (fun z => ((z.1,F z),z.2)) (μ ⊗ₘ κ)).map Prod.fst = (μ ⊗ₘ K.fst ⊗ₘ η).fst at he
    have hm : Measurable (fun z : X × Z => ((z.1,F z),z.2)) :=
      (measurable_fst.prodMk hF).prodMk measurable_snd
    rwa [Measure.fst_compProd,Measure.map_map measurable_fst hm] at he
  refine ⟨η,inferInstance,by rw [hM]; exact hJ,?_⟩
  intro x
  have hx : K x = (κ x).map (fun z => (F (x,z),z)) := dependentReadKernel_apply κ hF x
  have hFx : Measurable (fun z => F (x,z)) := hF.comp measurable_prodMk_left
  have hm : Measurable (fun z : Z => (F (x,z),z)) := hFx.prodMk measurable_id
  have hKfst : K.fst x = (κ x).map (fun z => F (x,z)) := by
    rw [Kernel.fst_apply,hx,Measure.map_map measurable_fst hm]
    rfl
  have hProd : K x = (K.fst x) ⊗ₘ η.comap (fun y => (x,y)) measurable_prodMk_left := by
    ext S hS
    conv_lhs => rw [←K.disintegrate η]
    rw [Kernel.compProd_apply hS,Measure.compProd_apply hS]
    rfl
  refine ⟨hFx.aemeasurable,aemeasurable_id,(η.measurable.comp measurable_prodMk_left).aemeasurable,
    ae_of_all _ fun _ => inferInstance,?_⟩
  intro A B hA hB
  have he := congrArg (fun ν : Measure (Y × Z) => ν (A ×ˢ B)) hProd
  rw [hx,Measure.map_apply hm (hA.prod hB),
    Measure.compProd_apply_prod hA hB,hKfst,
    setLIntegral_map hA (((η.comap (fun y => (x,y)) measurable_prodMk_left).measurable_coe hB)) hFx] at he
  exact he

end IGBlueprint.Lib.N5_3
