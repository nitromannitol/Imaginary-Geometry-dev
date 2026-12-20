import IGBlueprint.Lib.N1_1Center
import IGBlueprint.Lib.N1_1Adapt

/-! Conditional means at a live prefix cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

theorem centered_restart {μ : Measure Curve} {Q : Curve → SphereMap → Measure Curve → Prop}
    (hR : RestartU μ Q) {S : PrefixStop} (hS : S.Valid)
    {E : Set Curve} (hEm : MeasurableSet E) (ha : ∀ᵐ c ∂μ, c ∈ E)
    (hl : ∀ c ∈ E, c ∈ S.live) (hcut : CutAt S E)
    {f : Curve → ℝ} (hf : Measurable f) (hi : Integrable f μ)
    (hkey : ∀ a U g ν, IsComp (half \ a.trace) U → ChordChart g U a.finish pole → Q a g ν →
      (∀ᵐ d ∂ν, (a,d.map g) ∈ goodPairs S E) →
      (∫ d, f (N1_1J.joinC (a,d.map g)) ∂ν) = 0)
    {A : Set Curve} (hA : MeasurableSet[aeComap μ S.cut] A) :
    (∫ c in A, f c ∂μ) = 0 := by
  have : IsProbabilityMeasure μ := hR.1
  obtain ⟨D,hD,hAD⟩ := hA
  have hC := hR.2.2 S hS
  have hfull : μ.restrict S.live = μ :=
    Measure.restrict_eq_self_of_ae_mem (ha.mono hl)
  rw [hfull] at hC
  have hp : ∀ᵐ c ∂μ, (S.cut c,S.tail c) ∈ goodPairs S E ∧
      N1_1J.joinC (S.cut c,S.tail c) = c :=
    ha.mono fun c hc => mem_goodPairs hcut hc (hl c hc)
  have he : f =ᵐ[μ] fun c => f (N1_1J.joinC (S.cut c,S.tail c)) :=
    hp.mono fun c h => congrArg f h.2.symm
  rw [setIntegral_congr_set hAD, integral_congr_ae (ae_restrict_of_ae he)]
  refine centered_of_conditional hC (measurableSet_goodPairs hS hEm)
    (hp.mono fun _ h => h.1) (hf.comp N1_1J.measurable_joinC) (hi.congr he) ?_ hD hS.2.1
  intro a ν hν hgood
  obtain ⟨U,g,ν',hU,hg,hq,hlaw⟩ := hν
  rw [← hlaw.2] at hgood ⊢
  have hsec : MeasurableSet {y : Curve | (a,y) ∈ goodPairs S E} :=
    measurable_prodMk_left (measurableSet_goodPairs hS hEm)
  refine (integral_map hlaw.1 ((hf.comp N1_1J.measurable_joinC).comp
    (measurable_prodMk_left (x := a))).aestronglyMeasurable).trans ?_
  exact hkey a U g ν' hU hg hq ((ae_map_iff hlaw.1 hsec).mp hgood)

end IGBlueprint.Lib.N1_1.GapCutoff
