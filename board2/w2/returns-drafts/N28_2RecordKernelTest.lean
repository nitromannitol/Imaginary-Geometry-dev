import IGBlueprint.Lib.N28_2MeasurableKernelCompare

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2

/-- The conditional one-level chart-kernel equality can be imposed
as a jointly Borel test of the receiver record and its normalized
retained field. For each fixed record, local absolute continuity of
the reconstructed physical field transfers the corresponding fixed
proper experiment's kernel equality to that reference field law. -/
theorem record_kernel_agreement_test {A C H H' Y Y' : Type*}
    [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace.CountablyGenerated Y']
    (K : Kernel H Y) (L : Kernel H' Y') [IsMarkovKernel K] [IsMarkovKernel L]
    (F : A×C→H) (G : A×C→H') (hF : Measurable F) (hG : Measurable G)
    (T : A×Y→Y') (hT : Measurable T)
    (Q : A→Measure C) (μ : A→Measure H) (J : A→H→H')
    (Ready : A→Prop)
    (hAC : ∀ a,Ready a → (Q a).map (fun h=>F (a,h))≪μ a)
    (hAgree : ∀ a,Ready a → ∀ᵐ h∂μ a,
      (K h).map (fun z=>T (a,z))=L (J a h))
    (hRead : ∀ a,Ready a → ∀ᵐ h∂Q a,G (a,h)=J a (F (a,h))) :
    ∃ E : Set (A×C),MeasurableSet E ∧
      (∀ a,Ready a → ∀ᵐ h∂Q a,(a,h)∈E) ∧
      ∀ z∈E,(K (F z)).map (fun y=>T (z.1,y))=L (G z) := by
  let E : Set (A×C) := {z|(K (F z)).map (fun y=>T (z.1,y))=L (G z)}
  have hE := measurableSet_variable_kernel_eq F G hF hG K L
    (fun z : (A×C)×Y=>T (z.1.1,z.2))
    (hT.comp (measurable_fst.fst.prodMk measurable_snd))
  refine ⟨E,hE,?_,fun z hz=>hz⟩
  intro a ha
  have hFa : Measurable (fun h=>F (a,h)) := hF.comp measurable_prodMk_left
  have h := ae_of_ae_map hFa.aemeasurable ((hAC a ha).ae_le (hAgree a ha))
  filter_upwards [h,hRead a ha] with h hh he
  change (K (F (a,h))).map (fun y=>T (a,y))=L (G (a,h))
  exact hh.trans (congrArg L he).symm

end IGBlueprint.Lib.N28_2
