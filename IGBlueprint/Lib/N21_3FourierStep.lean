import IGBlueprint.Lib.N21_3FourierWeights
import IGBlueprint.Lib.N21_3IntegralPi
import IGBlueprint.Laws

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint

theorem condExp_eq_of_fourier_step {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r : ℝ} [Fact (0<r)] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F : Ω→AddCircle r} (hF : @Measurable Ω (AddCircle r) mΩ _ F)
    {v w : Ω→ℝ} (hv : Integrable v P) (hw : Integrable w P)
    (hwm : StronglyMeasurable[G] w)
    (h : ∀ n : ℤ,P[fun x=>fourier n (F x)*((v x-w x:ℝ):ℂ)|G]=ᵐ[P] 0) :
    P[v|G ⊔ observed F]=ᵐ[P] w := by
  apply @condExp_eq_of_intersections Ω mΩ P _ G (observed F) hG hF.comap_le v w hv hw hwm
  intro A B hA hB
  obtain ⟨C,hC,rfl⟩ := hB
  have hAi : MeasurableSet[mΩ] A := hG _ hA
  let Q := P.restrict A
  have hint : Integrable (fun x=>v x-w x) Q := (hv.sub hw).integrableOn
  have hz : ∀ n : ℤ,(∫ x,fourier n (F x)*((v x-w x:ℝ):ℂ) ∂Q)=0 := by
    intro n
    have hfn : @Measurable Ω ℂ mΩ _ (fun x=>fourier n (F x)) := (fourier n).continuous.measurable.comp hF
    have hXi : Integrable (fun x=>fourier n (F x)*((v x-w x:ℝ):ℂ)) P :=
      (hv.sub hw).ofReal.bdd_mul hfn.aestronglyMeasurable (ae_of_all P (fun x=>show ‖fourier n (F x)‖≤(1:ℝ) by simp))
    change ∫ x in A,fourier n (F x)*((v x-w x:ℝ):ℂ) ∂P=0
    rw [← setIntegral_condExp hG hXi hA,integral_congr_ae (ae_restrict_of_ae (h n))]
    simp
  have hh := @circle_weight_zero Ω mΩ Q r _ F hF (fun x=>v x-w x) hint hz C hC
  change ∫ x,(v x-w x) ∂(P.restrict A).restrict (F ⁻¹' C)=0 at hh
  rw [Measure.restrict_restrict (hF hC),inter_comm] at hh
  exact hh

end IGBlueprint.Lib.N21_3
