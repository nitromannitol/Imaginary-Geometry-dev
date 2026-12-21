import IGBlueprint.Lib.N28_2HelperCoupling
import IGBlueprint.Lib.N22_1SigmaKernelUnique
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2

/-- Every measurable local read of the full reference recruitment
has exactly its previously determined local conditional kernel.
Absolute continuity of the retained field transfers that read to the
actual receiver experiment, before any receiver record is selected. -/
theorem reference_kernel_read {X Y Z R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace R]
    [StandardBorelSpace R] [Nonempty R] {P : Measure X} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : X→Y} {G : Z→Y} {F : Z→R}
    (hH : Measurable H) (hG : Measurable G) (hF : Measurable F)
    (hAC : P.map H≪μ.map G) (L : Kernel Y R) [IsMarkovKernel L]
    (hL : Given μ G F L) :
    ∀ᵐ x∂P,((condDistrib id G μ) (H x)).map F=L (H x) := by
  let κ := condDistrib id G μ
  have hκ : Given μ G id κ := given_condDistrib hG.aemeasurable measurable_id.aemeasurable
  have h := N29_2.given_comp_output hκ hF
  have hRead : Given μ G F (κ.map F) := N20_0.given_kernel_congr h
    (ae_of_all _ fun y=>(Kernel.map_apply κ hF y).symm)
  have hEq := given_sigmaFinite_kernel_unique hG hF (κ.map F) L hRead hL
  filter_upwards [ae_of_ae_map hH.aemeasurable (hAC.ae_le hEq)] with x hx
  exact (Kernel.map_apply κ hF (H x)).symm.trans hx

/-- In the actual extension, the local read's conditional law given
its original sample is this same field-only kernel. -/
theorem recruited_local_read {X Y Z R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace R]
    [StandardBorelSpace R] [Nonempty R] {P : Measure X} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {H : X→Y} {G : Z→Y} {F : Z→R}
    (hH : Measurable H) (hG : Measurable G) (hF : Measurable F)
    (hAC : P.map H≪μ.map G) (L : Kernel Y R) [IsMarkovKernel L]
    (hL : Given μ G F L) :
    let κ := (condDistrib id G μ).comap H hH
    Given (P⊗ₘκ) Prod.fst (F∘Prod.snd) (L.comap H hH) := by
  intro κ
  have hP : (P⊗ₘκ).map Prod.fst=P := Measure.fst_compProd _ _
  have hκ : Given (P⊗ₘκ) Prod.fst Prod.snd κ := given_of_compProd_ae measurable_fst.aemeasurable measurable_snd.aemeasurable κ
    (by rw [hP]; exact Measure.map_id)
  have hRead := N29_2.given_comp_output hκ hF
  apply N20_0.given_kernel_congr hRead
  rw [hP]
  exact reference_kernel_read hH hG hF hAC L hL

end IGBlueprint.Lib.N28_2
