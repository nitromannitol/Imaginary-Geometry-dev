import IGBlueprint.Lib.N21_3Wrap

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3

theorem integral_zero_of_piSystem {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω→ℝ} (hw : Integrable w P) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {S : Set (Set Ω)} (hgen : G=MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (huniv : univ∈S) (h : ∀ A∈S, ∫ x in A,w x ∂P=0)
    {A : Set Ω} (hA : MeasurableSet[G] A) : ∫ x in A,w x ∂P=0 := by
  refine MeasurableSpace.induction_on_inter (m:=G) (C:=fun B _=>∫ x in B,w x ∂P=0)
    hgen hpi (by simp) h ?_ ?_ A hA
  · intro B hB hzero
    have htotal : ∫ x,w x ∂P=0 := by simpa using h univ huniv
    rw [setIntegral_compl (hG _ hB) hw,htotal,hzero,sub_zero]
  · intro B hd hBm hzero
    rw [integral_iUnion (fun i=>hG _ (hBm i)) hd hw.integrableOn]
    simp_rw [hzero]
    simp

theorem generated_intersections {Ω : Type} (G H : MeasurableSpace Ω) :
    G⊔H=MeasurableSpace.generateFrom {A : Set Ω | ∃ B C,MeasurableSet[G] B ∧ MeasurableSet[H] C ∧ A=B∩C} := by
  apply le_antisymm
  · apply sup_le
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom ⟨B,univ,hB,MeasurableSet.univ,by simp⟩
    · intro C hC
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ,C,MeasurableSet.univ,hC,by simp⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨B,C,hB,hC,rfl⟩
    exact ((show G ≤ G⊔H from le_sup_left) _ hB).inter ((show H ≤ G⊔H from le_sup_right) _ hC)

theorem isPiSystem_intersections {Ω : Type} (G H : MeasurableSpace Ω) :
    IsPiSystem {A : Set Ω | ∃ B C,MeasurableSet[G] B ∧ MeasurableSet[H] C ∧ A=B∩C} := by
  rintro _ ⟨B,C,hB,hC,rfl⟩ _ ⟨D,E,hD,hE,rfl⟩ _
  exact ⟨B∩D,C∩E,hB.inter hD,hC.inter hE,by ext x; simp only [mem_inter_iff]; tauto⟩

theorem condExp_eq_of_intersections {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G H : MeasurableSpace Ω} (hG : G ≤ mΩ) (hH : H ≤ mΩ)
    {v w : Ω→ℝ} (hv : Integrable v P) (hw : Integrable w P) (hwm : StronglyMeasurable[G] w)
    (h : ∀ B C,MeasurableSet[G] B→MeasurableSet[H] C→∫ x in B∩C,(v x-w x) ∂P=0) :
    P[v|G⊔H]=ᵐ[P] w := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hG hH) hv
    (fun _ _ _=>hw.integrableOn) (fun A hA _=>?_) (hwm.mono le_sup_left).aestronglyMeasurable
  have hz : ∫ x in A,(v x-w x) ∂P=0 :=
    @integral_zero_of_piSystem Ω mΩ P (fun x=>v x-w x) (hv.sub hw) (G⊔H) (sup_le hG hH) _ (generated_intersections G H)
      (isPiSystem_intersections G H) ⟨univ,univ,MeasurableSet.univ,MeasurableSet.univ,by simp⟩
      (by rintro _ ⟨B,C,hB,hC,rfl⟩;exact h B C hB hC) A hA
  rw [integral_sub hv.integrableOn hw.integrableOn,sub_eq_zero] at hz
  exact hz.symm

end IGBlueprint.Lib.N21_3
