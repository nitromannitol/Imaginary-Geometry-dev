import IGBlueprint.Lib.N22_1FiberUniqueRead

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A standard Borel realization of a law suffices to obtain a Borel
reader from deterministic uniqueness on a conull set of original samples. -/
theorem recovers_of_decoded_conull_fiber_unique {Ω Ξ H Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    [MeasurableSpace H] [MeasurableEq H] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {d : Ξ→Ω} (hd : Measurable d) (hLaw : Q.map d=P)
    {A : Ω→H} {X : Ω→Y} (hA : Measurable A) (hX : Measurable X)
    {E : Set Ω} (hE : ∀ᵐ x∂P,x∈E)
    (hUnique : ∀ x∈E,∀ y∈E,A x=A y→X x=X y) :
    Recovers P A X := by
  have hEc : ∀ᵐ z∂Q,d z∈E := ae_of_ae_map hd.aemeasurable (hLaw.symm ▸ hE)
  letI : IsProbabilityMeasure (Q.map (A∘d)) := (Measure.isProbabilityMeasure_map_iff (hA.comp hd).aemeasurable).2 inferInstance
  obtain ⟨_,g,hg,he⟩ := recovers_of_conull_fiber_unique
    (hA.comp hd) (hX.comp hd) hEc (fun x hx y hy h=>hUnique (d x) hx (d y) hy h)
  refine ⟨hA.aemeasurable,g,hg,?_⟩
  rw [←hLaw]
  apply (ae_map_iff hd.aemeasurable (measurableSet_eq_fun (hg.comp hA) hX)).2
  exact he

end IGBlueprint.Lib.N22_1
