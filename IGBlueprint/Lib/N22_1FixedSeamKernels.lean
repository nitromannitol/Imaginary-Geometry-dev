import IGBlueprint.Lib.N22_1ExitSeamSetup
import IGBlueprint.Lib.N22_1CandidateLaw
import IGBlueprint.Lib.N22_1SigmaDisintegrate

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2

/-- Both exterior disintegrations are chosen once from the baseline
laws, before any stopped trace or conditional mean is specified. -/
theorem exists_fixed_seam_kernels {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)
    (hU : ZBAdmissible U) {m : ℂ→ℝ} (hm : Harmonic (points U) m) :
    ∃ Lw : Kernel (Fld G.Y) (Fld G.E),∃ _ : IsMarkovKernel Lw,
    ∃ Lp : Kernel (Fld G.Y) (Fld G.EU),∃ _ : IsMarkovKernel Lp,
      Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw ∧
      Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp := by
  let W := (P.prod volume).map (model 1 h)
  haveI : SigmaFinite (W.map (restrictDist G.Y)) := sigmaFinite_local_unpinned hh.measurable G.Yne
  letI : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hU
    ((continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
  obtain ⟨Lw,hLw,hW⟩ := exists_sigmaFinite_given (P:=W) (measurable_restrictDist G.Y) (measurable_restrictDist G.E)
  obtain ⟨Lp,hLp,hP⟩ := exists_sigmaFinite_given (P:=gffLaw U m) (measurable_restrictDist G.Y) (measurable_restrictDist G.EU)
  exact ⟨Lw,hLw,Lp,hLp,hW,hP⟩

end IGBlueprint.Lib.N22_1
