import IGBlueprint.Lib.N27_5Completion
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! In a fixed list-index experiment, conditional domination of the
whole stopped two-curve and field observation gives joint domination
with the actual past retained. A reference completion therefore has
the same past, and so uses the same chosen chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5GateFiber

/-- Integrate the actual per-past domination, keeping the past as the
first coordinate of the observed law. -/
theorem fiber_observation_ac {Y A X : Type} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace X] (μ : Measure Y) [IsFiniteMeasure μ] (Q : Measure A)
    [IsProbabilityMeasure Q] (K : Kernel Y X) [IsMarkovKernel K]
    (R : Y×A→X) (hR : Measurable R)
    (h : ∀ᵐ y∂μ,K y≪Q.map (fun a=>R (y,a))) :
    μ ⊗ₘ K≪(μ.prod Q).map (fun z=>(z.1,R z)) := by
  let F (z : Y×A) := (z.1,R z)
  have hF : Measurable F := measurable_fst.prodMk hR
  refine Measure.AbsolutelyContinuous.mk fun E hE h0=>?_
  have hpre : MeasurableSet (F ⁻¹' E) := hF hE
  rw [Measure.map_apply hF hE,Measure.prod_apply hpre,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hpre)] at h0
  rw [Measure.compProd_apply hE]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [h0,h] with y hy hky
  have hRy : Measurable (fun a=>R (y,a)) := hR.comp measurable_prodMk_left
  apply hky
  rw [Measure.map_apply hRy (measurable_prodMk_left hE)]
  exact hy

/-- For almost every original sample choose a good reference field
which gives precisely its observed field and both stopped arcs with
the same actual past. This is a single joint completion. -/
theorem ae_past_preserving_completion {Ω Y A X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableEq X]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure A) [IsProbabilityMeasure Q]
    (past : Ω→Y) (obs : Ω→X) (hPast : Measurable past) (hObs : Measurable obs)
    (K : Kernel Y X) [IsMarkovKernel K]
    (R : Y×A→X) (hR : Measurable R)
    (hLaw : P.map (fun ω=>(past ω,obs ω))=(P.map past) ⊗ₘ K)
    (hAC : ∀ᵐ y∂P.map past,K y≪Q.map (fun a=>R (y,a)))
    {Good : A→Prop} (hGood : ∀ᵐ a∂Q,Good a) :
    ∀ᵐ ω∂P,∃ a,Good a ∧ R (past ω,a)=obs ω := by
  let μ := P.map past
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hPast.aemeasurable).2 inferInstance
  let F (z : Y×A) := (z.1,R z)
  have hF : Measurable F := measurable_fst.prodMk hR
  have hDom : P.map (fun ω=>(past ω,obs ω))≪(μ.prod Q).map F := by
    rw [hLaw]
    exact fiber_observation_ac μ Q K R hR hAC
  have hQ : ∀ᵐ z∂μ.prod Q,Good z.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    change ∀ᵐ a∂(μ.prod Q).snd,Good a
    rw [Measure.snd_prod]
    exact hGood
  have hc := N27_5Completion.ae_completion_of_ac (hPast.prodMk hObs).aemeasurable
    hF.aemeasurable hDom hQ
  filter_upwards [hc] with ω ⟨z,hz,he⟩
  have h₁ : z.1=past ω := congrArg Prod.fst he
  have h₂ : R z=obs ω := congrArg Prod.snd he
  exact ⟨z.2,hz,by simpa only [←h₁,Prod.eta] using h₂⟩

end IGBlueprint.Lib.N27_5GateFiber

#print axioms IGBlueprint.Lib.N27_5GateFiber.fiber_observation_ac
#print axioms IGBlueprint.Lib.N27_5GateFiber.ae_past_preserving_completion
