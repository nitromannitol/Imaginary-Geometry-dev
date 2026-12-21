import IGBlueprint.Lib.N27_5GateFiber

/-! At a fixed eligible past, both stopped curves are measurable
functions of the one retained field read. Their joint comparison
follows from the field comparison and the two actual graph identities. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace IGBlueprint.Lib.N27_5JointGraphs

/-- Joint domination for two actual graph observations using the same
field, even when the two paths intersect. -/
theorem joint_graph_observation_ac {Ω A Y X Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace X] [MeasurableSpace Z]
    (P : Measure Ω) (Q : Measure A)
    {Y₁ : Ω→Y} {Y₂ : A→Y} (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ Q)
    (hAC : P.map Y₁≪Q.map Y₂)
    {C₁ : Ω→X} {D₁ : Ω→Z} {C₂ : A→X} {D₂ : A→Z}
    (G : Y→X) (J : Y→Z) (hG : Measurable G) (hJ : Measurable J)
    (hC₁ : C₁=ᵐ[P] G∘Y₁) (hD₁ : D₁=ᵐ[P] J∘Y₁)
    (hC₂ : C₂=ᵐ[Q] G∘Y₂) (hD₂ : D₂=ᵐ[Q] J∘Y₂) :
    P.map (fun ω=>(Y₁ ω,C₁ ω,D₁ ω))≪Q.map (fun a=>(Y₂ a,C₂ a,D₂ a)) := by
  let F (y : Y) := (y,G y,J y)
  have hF : Measurable F := measurable_id.prodMk (hG.prodMk hJ)
  have e₁ : (fun ω=>(Y₁ ω,C₁ ω,D₁ ω))=ᵐ[P] F∘Y₁ := by
    filter_upwards [hC₁,hD₁] with ω hω hω'
    change C₁ ω=G (Y₁ ω) at hω
    change D₁ ω=J (Y₁ ω) at hω'
    simp [F,Function.comp_apply,hω,hω']
  have e₂ : (fun a=>(Y₂ a,C₂ a,D₂ a))=ᵐ[Q] F∘Y₂ := by
    filter_upwards [hC₂,hD₂] with a ha ha'
    change C₂ a=G (Y₂ a) at ha
    change D₂ a=J (Y₂ a) at ha'
    simp [F,Function.comp_apply,ha,ha']
  rw [Measure.map_congr e₁,Measure.map_congr e₂,
    ←AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hY₁,
    ←AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hY₂]
  exact hAC.map hF

end IGBlueprint.Lib.N27_5JointGraphs

#print axioms IGBlueprint.Lib.N27_5JointGraphs.joint_graph_observation_ac
