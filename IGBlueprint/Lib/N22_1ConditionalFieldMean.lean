import IGBlueprint.Lib.N22_1CenterMoments
import IGBlueprint.Lib.GivenOutput

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3 LQGMetric

/-- An integrable field evaluation has the Gaussian kernel mean as its
conditional expectation, with no second-moment requirement. -/
theorem conditional_field_mean {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→H} (hA : Measurable A)
    {F : Ω→PlaneField} (K : Kernel H PlaneField) [IsMarkovKernel K]
    (hK : Given P A F K) {M : H→PlaneField} (φ : PlaneTest)
    {v : Ω→ℝ≥0} (hφ : Integrable (fun x=>F x φ) P)
    (hG : ∀ᵐ x∂P,(K (A x)).map (fun g=>g φ)=gaussianReal (M (A x) φ) (v x)) :
    P[fun x=>F x φ|readSigma P A]=ᵐ[P] fun x=>M (A x) φ := by
  let f (g : PlaneField) := g φ
  let L := K.map f
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ (measurable_distOn_apply _)
  have hL := N20_0.given_kernel_congr (N29_2.given_comp_output hK (measurable_distOn_apply φ))
    (ae_of_all _ fun z=>(Kernel.map_apply K (measurable_distOn_apply φ) z).symm)
  have hU := given_kernel_unique (given_condDistrib hL.1 hL.2.1) hL
  have hEq : ∀ᵐ x∂P,condDistrib ((fun g : PlaneField=>g φ)∘F) A P (A x)=gaussianReal (M (A x) φ) (v x) := by
    filter_upwards [hU,hG] with x hx hg
    change _=L (A x) at hx
    rw [hx,show L (A x)=(K (A x)).map f from Kernel.map_apply _ (measurable_distOn_apply φ) _]
    exact hg
  refine (condExp_read_eq_observed hA hφ).trans
    ((condExp_ae_eq_integral_condDistrib hA hL.2.1 continuous_id.stronglyMeasurable hφ).trans ?_)
  filter_upwards [hEq] with x hx
  rw [hx]
  exact integral_id_gaussianReal

end IGBlueprint.Lib.N22_1
