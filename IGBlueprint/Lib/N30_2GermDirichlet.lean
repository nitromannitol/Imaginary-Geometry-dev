import IGBlueprint.Lib.N30_2GermContainment

/-! Actual smooth centered-GFF exterior energy coordinates are
conditionally centered given the frozen labelled germ on compact
containment events. This is the precise smooth-noise input of the
countably localized proper-domain mean uniqueness argument. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2GermDirichlet

open N30_2GermContainment N30_2ReadIndependence N30_2InteriorNoise

/-- The labelled record containment test gives the desired smooth
Dirichlet-noise conditional centering in the exact compact germ. -/
theorem dirichlet_zero_on_germ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} (hb : b.gauge = .absolute) (hUne : (b.U : Set ℂ).Nonempty)
    (hU : ZBAdmissible b.U) {V : Window} (hVU : V ≤ b.U)
    {R : Ω → X} {h : Ω → Fld b.U} {A : Ω → Window} (hR : Measurable R) (hh : IsZeroBoundaryGFF b.U h P)
    {a : X → Window} (ha : Measurable a) (hee : A =ᵐ[P] a ∘ R)
    {E : Set Ω} (hE : MeasurableSet[observed R] E)
    (hK : ∀ᵐ ω ∂P.restrict E, IsCompact (b.wall (A ω)) ∧ b.wall (A ω) ⊆ points V)
    (htest : ∀ B, MeasurableSet[observed R] B → condExp (readSigma P h) P ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (fun ω => restrictField V (h ω))) P ((E ∩ B).indicator (1 : Ω → ℝ)))
    (f : zsSub b.U) (hf : Disjoint (tsupport f.1) (V : Set ℂ)) :
    condExp (germ b P h R A) P (fun ω => h ω (cmTestOn f)) =ᵐ[P.restrict E] 0 := by
  have hYi := (N30_2ZeroBoundaryIso.memLp_eval hh (cmTestOn f)).integrable one_le_two
  have hYH : AEStronglyMeasurable[readSigma P h] (fun ω => h ω (cmTestOn f)) P := ((measurable_distOn_apply (cmTestOn f)).comp (measurable_readSigma hh.measurable)).stronglyMeasurable.aestronglyMeasurable
  have hi := indep_dirichlet_restrict hU hUne hVU hh f hf
  have hz := condExp_readSigma_zero (hh.process.measurable _) (hh.process.centered _) hi
  exact condExp_zero_on_germ hVU hb hR hh.measurable ha hee hE hK hYi hYH hz htest

end IGBlueprint.Lib.N30_2GermDirichlet
