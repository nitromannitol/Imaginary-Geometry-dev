import IGBlueprint.Lib.N21_2GivenExhaust
import IGBlueprint.Lib.AeFactor
import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2

/-- A measurable version of a function on a standard Borel image
descends from a standard Borel probability realization. -/
theorem aemeasurable_descend {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {read : Ω→X} (hread : Measurable read)
    {f : X→Y} (hf : AEMeasurable (f ∘ read) P) : AEMeasurable f (P.map read) := by
  let g := hf.mk (f ∘ read)
  have hg : Measurable g := hf.measurable_mk
  let E := (toMeasurable P {ω | g ω≠f (read ω)})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hfull : ∀ᵐ ω∂P,ω∈E := by
    rw [ae_iff,show {ω | ω∉E}=toMeasurable P {ω | g ω≠f (read ω)} by ext ω;simp [E],measure_toMeasurable]
    exact ae_iff.1 hf.ae_eq_mk.symm
  have hEq (ω : Ω) (hω : ω∈E) : g ω=f (read ω) := by
    by_contra hne
    exact hω (subset_toMeasurable P _ hne)
  obtain ⟨b,hb,hbE⟩ := AeFactor.exists_factor hread hg hE hEq
  let κ := condDistrib id read P
  have hκ : IsMarkovKernel κ := inferInstance
  let R : Set (X×Ω) := {z | z.2∈E ∧ read z.2=z.1}
  have hRm : MeasurableSet R := (measurable_snd hE).inter (measurableSet_eq_fun (hread.comp measurable_snd) measurable_fst)
  have hR : ∀ᵐ z∂P.map read ⊗ₘ κ,z∈R := by
    rw [show P.map read ⊗ₘ κ=P.map (fun ω=>(read ω,ω)) from compProd_map_condDistrib hread.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hread.prodMk measurable_id).aemeasurable hRm).2 (hfull.mono fun ω hw=>⟨hw,rfl⟩)
  refine ⟨b,hb,?_⟩
  filter_upwards [(Measure.ae_compProd_iff hRm).1 hR] with x hx
  obtain ⟨ω,hω,hreadω⟩ := hx.exists
  exact hreadω ▸ ((hEq ω hω).symm.trans (hbE ω hω))

end IGBlueprint.Lib.N21_2
