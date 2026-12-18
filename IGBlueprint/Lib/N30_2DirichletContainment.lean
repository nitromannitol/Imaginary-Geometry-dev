import IGBlueprint.Lib.N30_2NoiseContainment
import IGBlueprint.Lib.N30_2InteriorNoise

/-! The actual smooth zero-boundary Dirichlet noise has zero
conditional expectation on each labelled germ containment event, once
the event test is available for that record's sub-sigma algebra. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2DirichletContainment

open N30_2ReadIndependence N30_2InteriorNoise N30_2NoiseContainment

/-- For a proper centered GFF, the labelled containment test makes
smooth Dirichlet noise supported away from the fixed local window
conditionally centered on the containment event. -/
theorem dirichlet_condExp_zero_on_containment {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (hVU : V ≤ U)
    {h : Ω → Fld U} (hh : IsZeroBoundaryGFF U h μ) {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet[G] E)
    (htest : ∀ B, MeasurableSet[G] B →
      condExp (letI := mΩ; readSigma μ h) μ ((E ∩ B).indicator (1 : Ω → ℝ)) =ᵐ[μ]
      condExp (letI := mΩ; readSigma μ (fun ω => restrictField V (h ω))) μ ((E ∩ B).indicator (1 : Ω → ℝ)))
    (f : zsSub U) (hf : Disjoint (tsupport f.1) (V : Set ℂ)) :
    condExp G μ (fun ω => h ω (cmTestOn f)) =ᵐ[μ.restrict E] 0 := by
  letI := mΩ
  let Y (ω : Ω) := h ω (cmTestOn f)
  let L (ω : Ω) := restrictField V (h ω)
  have hHi : readSigma μ h ≤ mΩ := readSigma_le_ambient h
  have hLi : readSigma μ L ≤ mΩ := readSigma_le_ambient L
  have hYm : Measurable Y := hh.process.measurable _
  have hYi : Integrable Y μ := (N30_2ZeroBoundaryIso.memLp_eval hh (cmTestOn f)).integrable one_le_two
  have hYH : Measurable[readSigma μ h] Y := (measurable_distOn_apply _).comp (measurable_readSigma hh.measurable)
  have hind : IndepFun Y L μ := indep_dirichlet_restrict hU hUne hVU hh f hf
  have hzero : condExp (readSigma μ L) μ Y =ᵐ[μ] 0 := condExp_readSigma_zero hYm (hh.process.centered _) hind
  exact condExp_zero_on_of_containment hG hHi hLi hYi hYH.stronglyMeasurable.aestronglyMeasurable hzero hE htest

end IGBlueprint.Lib.N30_2DirichletContainment
