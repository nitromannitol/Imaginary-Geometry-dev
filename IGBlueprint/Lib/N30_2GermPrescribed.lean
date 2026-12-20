import IGBlueprint.Lib.N30_2GermDirichlet
import IGBlueprint.Lib.N25_2Markov

/-! Prescribed proper harmonic means are removed from the noise
coordinate by the fixed regular distribution. The original field and
its fixed restriction retain the same observation sigma algebras, and
the containment proof applies to the original frozen labelled germ. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2GermPrescribed

open N30_2GermContainment N30_2ReadIndependence N30_2InteriorNoise

/-- Centering by a fixed ambient distribution commutes with actual
restriction to any smaller window. -/
theorem restrict_center {U V : Window} (hVU : V ≤ U) (T c : Fld U) :
    restrictField V T = restrictField V (T-c) + restrictField V c := by
  rw [N25_2.restrictField_eq hVU,N25_2.restrictField_eq hVU,N25_2.restrictField_eq hVU,
    ← N25_2.restrictDist_add,sub_add_cancel]

/-- Exterior centered Dirichlet noise in the actual proper GFF with
prescribed harmonic mean has zero conditional expectation given the
original compact labelled germ on every labelled containment event. -/
theorem dirichlet_centered_zero_on_germ {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} (hb : b.gauge = .absolute) (hUne : (b.U : Set ℂ).Nonempty)
    (hU : ZBAdmissible b.U) (hm : Harmonic (points b.U) b.m) {V : Window} (hVU : V ≤ b.U)
    {R : Ω → X} {h : Ω → Fld b.U} {A : Ω → Window} (hR : Measurable R) (hh : GFF P h b.m)
    {a : X → Window} (ha : Measurable a) (hee : A =ᵐ[P] a ∘ R)
    {E : Set Ω} (hE : MeasurableSet[observed R] E)
    (hK : ∀ᵐ ω ∂P.restrict E, IsCompact (b.wall (A ω)) ∧ b.wall (A ω) ⊆ points V)
    (htest : ∀ B, MeasurableSet[observed R] B → condExp (readSigma P h) P ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (fun ω => restrictField V (h ω))) P ((E ∩ B).indicator (1 : Ω → ℝ)))
    (f : zsSub b.U) (hf : Disjoint (tsupport f.1) (V : Set ℂ)) :
    condExp (germ b P h R A) P (fun ω => (h ω - regular b.U b.m) (cmTestOn f)) =ᵐ[P.restrict E] 0 := by
  let c := regular b.U b.m
  let h₀ (ω : Ω) := h ω-c
  let Y (ω : Ω) := h₀ ω (cmTestOn f)
  have hml : LocallyIntegrableOn b.m (points b.U) := hm.continuousOn.locallyIntegrableOn b.U.isOpen.measurableSet
  have hh₀ : IsZeroBoundaryGFF b.U h₀ P := ((N25_2.gff_iff hml).1 hh).2.2
  have hYi := (N30_2ZeroBoundaryIso.memLp_eval hh₀ (cmTestOn f)).integrable one_le_two
  have hYH : AEStronglyMeasurable[readSigma P h] Y P :=
    ((measurable_distOn_apply (cmTestOn f)).comp ((N25_2.measurable_sub_fld c).comp (measurable_readSigma hh.2.1))).stronglyMeasurable.aestronglyMeasurable
  have hi := indep_dirichlet_restrict hU hUne hVU hh₀ f hf
  have hL : (fun ω => restrictField V (h ω)) = (fun T : Fld V => T + restrictField V c) ∘ (fun ω => restrictField V (h₀ ω)) := by
    funext ω
    exact restrict_center hVU _ _
  have hind : IndepFun Y (fun ω => restrictField V (h ω)) P := by
    rw [hL]
    simpa only [Function.id_comp] using hi.comp measurable_id (N25_2.measurable_add_fld (restrictField V c))
  have hz := condExp_readSigma_zero (hh₀.process.measurable _) (hh₀.process.centered _) hind
  exact condExp_zero_on_germ hVU hb hR hh.2.1 ha hee hE hK hYi hYH hz htest

end IGBlueprint.Lib.N30_2GermPrescribed
