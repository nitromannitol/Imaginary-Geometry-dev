import IGBlueprint.Lib.N21_2Descend

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2

/-- On a standard Borel image, an arbitrary predicate which holds on
almost every original sample holds on almost every image sample. -/
theorem ae_map_pred_standard {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableEq X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω→X} (hf : Measurable f) {p : X→Prop} (h : ∀ᵐ ω∂P,p (f ω)) :
    ∀ᵐ x∂P.map f,p x := by
  let E := (toMeasurable P {ω | ¬p (f ω)})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hfull : ∀ᵐ ω∂P,ω∈E := by
    rw [ae_iff,show {ω | ω∉E}=toMeasurable P {ω | ¬p (f ω)} by ext; simp [E],measure_toMeasurable]
    exact ae_iff.1 h
  let κ := condDistrib id f P
  let R : Set (X×Ω) := {z | z.2∈E ∧ f z.2=z.1}
  have hR : MeasurableSet R := (measurable_snd hE).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  have hAE : ∀ᵐ z∂P.map f ⊗ₘ κ,z∈R := by
    rw [show P.map f ⊗ₘ κ = P.map (fun ω=>(f ω,ω)) from compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hR).2 (hfull.mono fun ω hw=>⟨hw,rfl⟩)
  filter_upwards [(Measure.ae_compProd_iff hR).1 hAE] with x hx
  obtain ⟨ω,hω,hfω⟩ := hx.exists
  rw [← hfω]
  by_contra hn
  exact hω (subset_toMeasurable P _ hn)

end IGBlueprint.Lib.N21_2
