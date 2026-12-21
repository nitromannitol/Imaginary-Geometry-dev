import IGBlueprint.Lib.N27_5BankNoise

/-! One conull carrier for a fixed conditional domain keeps the local
noise bounds for all members of a chosen countable cutoff list.
Subsequent reflected chart choices within each cutoff are arbitrary. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff
open InteractingSLE.Sobolev LQGMetric

namespace IGBlueprint.Lib.N27_5CutoffCarrier
open N28_3 N27_5CollarRescale N27_5CollarProfiles

structure LocalCutoff (U : Window) where
  V : Window
  inHalf : V≤hWin
  start : ℕ
  fits : ∀ n : ℕ,(verticalScale ((2:ℝ)^(n+start)) (by positivity)) ⁻¹' points V⊆points U
  ζ : Test V
  ψ : ℝ→ℝ
  η : ℝ→ℝ
  M : ℝ
  L : ℝ
  ψContinuous : Continuous ψ
  ηContinuous : Continuous η
  ψNonneg : ∀ x,0≤ψ x
  ηNonneg : ∀ y,0≤η y
  ψMass : ∫ x,ψ x=1
  ηMass : ∫ y,η y=1
  ψBound : ∀ x,ψ x≤M
  Lpos : 0<L
  ηSupport : ∀ y,η y≠0→0<y ∧ y≤L
  product : ∀ z,ζ z=ψ z.re*η z.im

namespace LocalCutoff

variable {U : Window}

def rescale (C : LocalCutoff U) (n : ℕ) (g : Fld U) : Fld C.V :=
  localRescale ((2:ℝ)^(n+C.start)) (by positivity) (C.fits n) g

def Good (C : LocalCutoff U) (g : Fld U) : Prop :=
  Tendsto (fun n=>negSobolevSq 2 (C.rescale n g) C.ζ) atTop (𝓝 0)

theorem measurable_good (C : LocalCutoff U) : MeasurableSet {g : Fld U | C.Good g} :=
  measurableSet_tendsto_fun (l:=atTop)
    (fun n=>(measurable_negSobolevSq 2 C.ζ).comp (measurable_localRescale _ _ _))
    measurable_const

theorem ae_good {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : U≤hWin) {g : Ω→Fld U} (hg : IsZeroBoundaryGFF U g P) (C : LocalCutoff U) :
    ∀ᵐ ω∂P,C.Good (g ω) :=
  ae_local_transverse_zero hU C.inHalf hg C.start C.fits C.ψContinuous C.ηContinuous
    C.ψNonneg C.ηNonneg C.ψMass C.ηMass C.ψBound C.Lpos C.ηSupport C.ζ C.product

end LocalCutoff

/-- The full Borel noise event depends only on the actual field and
all members of the predetermined countable list. -/
theorem exists_cutoff_carrier {U : Window} (hU : U≤hWin)
    {ι : Type} [Countable ι] (C : ι→LocalCutoff U) :
    ∃ E : Set (Fld U),MeasurableSet E ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω→Fld U},IsZeroBoundaryGFF U g P→∀ᵐ ω∂P,g ω∈E) ∧
      ∀ g∈E,∀ i,(C i).Good g := by
  let E := ⋂ i, {g : Fld U | (C i).Good g}
  refine ⟨E,MeasurableSet.iInter fun i=>(C i).measurable_good,?_,?_⟩
  · intro Ω _ P _ g hg
    exact (ae_all_iff.2 fun i=>(C i).ae_good hU hg).mono fun ω hω=>mem_iInter.2 hω
  · intro g hg i
    exact mem_iInter.1 hg i

end IGBlueprint.Lib.N27_5CutoffCarrier

#print axioms IGBlueprint.Lib.N27_5CutoffCarrier.LocalCutoff.measurable_good
#print axioms IGBlueprint.Lib.N27_5CutoffCarrier.exists_cutoff_carrier
