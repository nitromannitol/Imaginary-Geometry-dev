import IGBlueprint.Lib.N27_5MovingFieldRead
import IGBlueprint.Lib.N27_5GateFiber

/-! A common reference completion may be required to preserve
measurable conull properties that depend on the actual past,
including both canonical graph identities in its selected
deterministic launch charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5DependentCompletion

theorem ae_past_preserving_dependent_completion {Ω Y A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableEq X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure A) [IsProbabilityMeasure Q]
    (past : Ω→Y) (obs : Ω→X) (hPast : Measurable past) (hObs : Measurable obs)
    (K : Kernel Y X) [IsMarkovKernel K]
    (R : Y×A→X) (hR : Measurable R)
    (hLaw : P.map (fun ω=>(past ω,obs ω))=(P.map past) ⊗ₘ K)
    (hAC : ∀ᵐ y∂P.map past,K y≪Q.map (fun a=>R (y,a)))
    {Good : Y×A→Prop} (hGood : ∀ᵐ z∂(P.map past).prod Q,Good z) :
    ∀ᵐ ω∂P,∃ a,Good (past ω,a) ∧ R (past ω,a)=obs ω := by
  let μ := P.map past
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hPast.aemeasurable).2 inferInstance
  let F (z : Y×A) := (z.1,R z)
  have hF : Measurable F := measurable_fst.prodMk hR
  have hDom : P.map (fun ω=>(past ω,obs ω))≪(μ.prod Q).map F := by
    rw [hLaw]
    exact N27_5GateFiber.fiber_observation_ac μ Q K R hR hAC
  have hc := N27_5Completion.ae_completion_of_ac (hPast.prodMk hObs).aemeasurable
    hF.aemeasurable hDom hGood
  filter_upwards [hc] with ω ⟨z,hz,he⟩
  have h₁ : z.1=past ω := congrArg Prod.fst he
  have h₂ : R z=obs ω := congrArg Prod.snd he
  exact ⟨z.2,by simpa only [←h₁,Prod.eta] using hz,
    by simpa only [←h₁,Prod.eta] using h₂⟩

/-- In particular, a Borel condition holding almost surely in
each eligible fixed past is a conull condition on the joint
past and reference-field experiment. -/
theorem ae_dependent_good {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    (μ : Measure Y) [SFinite μ] (Q : Measure A) [SFinite Q]
    {Good : Y×A→Prop} (hm : MeasurableSet {p | Good p})
    (h : ∀ᵐ y∂μ,∀ᵐ a∂Q,Good (y,a)) : ∀ᵐ p∂μ.prod Q,Good p :=
  (Measure.ae_prod_iff_ae_ae hm).2 h

end IGBlueprint.Lib.N27_5DependentCompletion

#print axioms IGBlueprint.Lib.N27_5DependentCompletion.ae_past_preserving_dependent_completion
#print axioms IGBlueprint.Lib.N27_5DependentCompletion.ae_dependent_good
