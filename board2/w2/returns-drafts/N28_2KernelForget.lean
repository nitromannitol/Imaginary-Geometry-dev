import IGBlueprint.Lib.N28_2DependentArray

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- A pointwise existence conclusion established almost surely on
an actual Markov extension descends to the original experiment.
No measurability of the existential geometric conclusion is needed. -/
theorem ae_exists_of_kernel_extension {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) [IsProbabilityMeasure P] (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : X → Y → Prop} (hA : ∀ᵐ x ∂P ⊗ₘ κ,A x.1 x.2) :
    ∀ᵐ x ∂P,∃ y,A x y := by
  let N := toMeasurable (P ⊗ₘ κ) {x | ¬ A x.1 x.2}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (P ⊗ₘ κ) N = 0 := by rw [show N=toMeasurable (P ⊗ₘ κ) {x | ¬ A x.1 x.2} from rfl,
    measure_toMeasurable]; exact ae_iff.1 hA
  have hFull : ∀ᵐ x ∂P ⊗ₘ κ,x∉N := compl_mem_ae_iff.2 hN0
  have hFiber := (Measure.ae_compProd_iff hN.compl).1 hFull
  filter_upwards [hFiber] with x hx
  obtain ⟨y,hy⟩ := hx.exists
  exact ⟨y,by by_contra hn; exact hy (subset_toMeasurable _ _ hn)⟩

end IGBlueprint.Lib.N28_2
