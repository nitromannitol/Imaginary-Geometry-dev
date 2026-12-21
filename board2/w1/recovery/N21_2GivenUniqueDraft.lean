import IGBlueprint.Lib.N21_2CutCoupling

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The conditional kernel and the marginal record law uniquely fix
the joint observable law. -/
theorem given_joint_unique {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty B] {P₁ P₂ : Measure Ω} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {F : Ω→A} {G : Ω→B} {K : A→Measure B}
    (hF : P₁.map F=P₂.map F) (h₁ : Given P₁ F G K) (h₂ : Given P₂ F G K) :
    P₁.map (fun x=>(F x,G x))=P₂.map (fun x=>(F x,G x)) := by
  obtain ⟨κ₁,hκ₁,hκ₁K,hEq₁⟩ := N1_1.map_pair_eq_compProd h₁
  obtain ⟨κ₂,hκ₂,hκ₂K,hEq₂⟩ := N1_1.map_pair_eq_compProd h₂
  have hEq : κ₁=ᵐ[P₂.map F] κ₂ := by
    filter_upwards [hF ▸ hκ₁K,hκ₂K] with a ha hb
    exact ha.trans hb.symm
  rw [hEq₁,hEq₂,hF,Measure.compProd_congr hEq]

end IGBlueprint.Lib.N21_2
