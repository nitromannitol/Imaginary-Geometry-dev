import IGBlueprint.Lib.N21_3PlaneTwistedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3

/-- Project a twisted first moment through an additional observation which
still determines the conditional character and the covariance term. -/
theorem condExp_project_twist {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G H : MeasurableSpace Ω} (hGH : G≤H) (hH : H ≤ mΩ)
    {X : Ω→ℝ} (hX : Integrable X P) {Y : Ω→ℂ} (hY : Integrable Y P)
    {Z C : Ω→ℂ} (hZ : StronglyMeasurable[G] Z) (hC : StronglyMeasurable[G] C)
    (hZb : ∀ᵐ x∂P,‖Z x‖≤1)
    (h : P[Y|H]=ᵐ[P] fun x=> Z x*(I*(P[X|H] x:ℂ))-C x) :
    P[Y|G]=ᵐ[P] fun x=>Z x*(I*(P[X|G] x:ℂ))-C x := by
  have hG := hGH.trans hH
  have hZm := hZ.mono hG
  let W (x : Ω) := Z x*I
  have hW : StronglyMeasurable[G] W := hZ.mul_const I
  have hWb : ∀ᵐ x∂P,‖W x‖≤1 := by
    filter_upwards [hZb] with x hx
    simpa [W,norm_mul] using hx
  let M := P[X|H]
  have hMi : Integrable M P := integrable_condExp
  have hMW : Integrable (fun x=>Z x*(I*(M x:ℂ))) P := by
    have hI : Integrable (fun x=>I*(M x:ℂ)) P :=
      (Complex.ofRealCLM.integrable_comp hMi).const_mul _
    exact hI.bdd_mul hZm.aestronglyMeasurable hZb
  have hCint : Integrable C P := by
    apply (hMW.sub (integrable_condExp (μ:=P) (m:=H) (f:=Y))).congr
    filter_upwards [h] with x hx
    simp only [Pi.sub_apply,M,hx]
    ring
  have hEq : (fun x=>Z x*(I*(M x:ℂ)))= M • W := by
    funext x
    change Z x*(I*(M x:ℂ))= (M x:ℂ)*W x
    unfold W
    ring
  have hCEq := (condExp_congr_ae (m:=G) h)
  change P[P[Y|H]|G]=ᵐ[P] P[(fun x=>Z x*(I*(M x:ℂ)))-C|G] at hCEq
  rw [hEq] at hCEq
  have ht := condExp_condExp_of_le hGH hH (μ:=P) (f:=Y)
  have hlin := condExp_sub hMW hCint G
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m:=G) hMi
    (hEq ▸ hMW) hW.aestronglyMeasurable
  have hMC := condExp_condExp_of_le hGH hH (μ:=P) (f:=X)
  have hCC := condExp_of_stronglyMeasurable hG hC hCint
  filter_upwards [ht,hCEq,hlin,hpull,hMC] with x ht he hl hp hm
  rw [hCC,hEq] at hl
  rw [← ht,he,hl,Pi.sub_apply,hp]
  change ((P[M|G] x:ℝ):ℂ)*W x-C x= _
  change P[M|G] x=P[X|G] x at hm
  rw [hm]
  unfold W
  ring

end IGBlueprint.Lib.N21_3
