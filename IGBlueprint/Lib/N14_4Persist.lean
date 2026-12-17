import IGBlueprint.Lib.N14_4
import IGBlueprint.Lib.N14_4Kernel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem compProd_prodMkRight_eq_prod (κ : Kernel X Y) (η : Kernel X Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] : κ ⊗ₖ (Kernel.prodMkRight Y η) = κ ×ₖ η := by
  ext x A hA
  rw [Kernel.prod_apply' κ η x hA, Kernel.compProd_apply hA]
  rfl

/-- Two conditionally independent additions to a marginal can be sampled in either order. -/
theorem compProd_swap_additions (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) (η : Kernel X Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    (μ ⊗ₘ κ ⊗ₘ (Kernel.prodMkRight Y η)).map (fun p => ((p.1.1, p.2), p.1.2)) =
      μ ⊗ₘ η ⊗ₘ (Kernel.prodMkRight Z κ) := by
  let e := (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
    (MeasurableEquiv.prodComm : Y × Z ≃ᵐ Z × Y)).trans MeasurableEquiv.prodAssoc.symm
  have hm : Measurable fun p : (X × Y) × Z => ((p.1.1, p.2), p.1.2) := by fun_prop
  rw [← Measure.compProd_assoc, compProd_prodMkRight_eq_prod, ← Measure.compProd_assoc,
    compProd_prodMkRight_eq_prod, Measure.map_map hm MeasurableEquiv.prodAssoc.symm.measurable]
  change (μ ⊗ₘ (κ ×ₖ η)).map e = (μ ⊗ₘ (η ×ₖ κ)).map MeasurableEquiv.prodAssoc.symm
  have he : (e : X × Y × Z → (X × Z) × Y) =
      MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap := rfl
  rw [he, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap measurable_swap), ← Measure.compProd_map measurable_swap,
    Kernel.map_prod_swap]

/-- Adding a right-hand neighbor from a kernel depending only on the retained coordinate leaves
the earlier conditional unchanged, now conditioned on the retained coordinate and the addition. -/
theorem given_after_adding_neighbor (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) (η : Kernel X Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    Given (μ ⊗ₘ κ ⊗ₘ (Kernel.prodMkRight Y η)) (fun p => (p.1.1, p.2)) (fun p => p.1.2)
      (fun p => κ p.1) := by
  let e : ((X × Y) × Z) ≃ᵐ ((X × Z) × Y) := MeasurableEquiv.prodAssoc |>.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.prodComm) |>.trans
    MeasurableEquiv.prodAssoc.symm
  have h := given_compProd (μ ⊗ₘ η) (Kernel.prodMkRight Z κ)
  have he : (e : (X × Y) × Z → (X × Z) × Y) = fun p => ((p.1.1, p.2), p.1.2) := rfl
  rw [← compProd_swap_additions μ κ η, ← he] at h
  exact (given_map_equiv e).1 h

end IGBlueprint.Lib.N14_4
