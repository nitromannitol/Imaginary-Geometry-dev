import IGBlueprint.Boundary
import IGBlueprint.SurveyKernels
import InteractingSLE.GFF.LocalSets.Prop38
import InteractingSLE.GFF.LocalSets.SubdomainLaw

/-!
# The union mean of two local sets: finite energy away from one of them, and measurability for two lines
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.LocalSets
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The mean of the zero-boundary field on two local sets differs from the mean on the second one by a
function of finite energy, after a cutoff which stays away from the part of the first set which is not in the
second. Points of the real line may lie in the support of the cutoff. -/
theorem union_mean_finite_energy (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (A₁ A₂ : Ω → Set ℂ)
    (hA₁ : Measurable[mΩ, hittingSigma] A₁) (hA₂ : Measurable[mΩ, hittingSigma] A₂)
    (hci : LQGMetric.CondIndepEv (MeasurableSpace.comap h₀ inferInstance)
      (MeasurableSpace.comap A₁ hittingSigma) (MeasurableSpace.comap A₂ hittingSigma) P)
    (h₁ : IsLocalSet A₁ h₀ P) (h₂ : IsLocalSet A₂ h₀ P)
    (hunb : ∀ᵐ ω ∂P, ∀ z ∈ lowerUnion (A₂ ω),
      ¬ Bornology.IsBounded (connectedComponentIn (lowerUnion (A₂ ω)) z))
    (g g₂ : Ω → HField)
    (hg : IsLocalSetMean (fun ω => A₁ ω ∪ A₂ ω) h₀ P g) (hg₂ : IsLocalSetMean A₂ h₀ P g₂) :
    ∀ᵐ ω ∂P, ∀ χ : ℂ → ℝ, smooth χ → HasCompactSupport χ →
      Disjoint (tsupport χ) (closure (A₁ ω \ A₂ ω)) →
        dirichletMember (win (QuantumZipper.H \ (A₁ ω ∪ A₂ ω)))
          (fun z => χ z * (hvalue (g ω) z - hvalue (g₂ ω) z)) := by
  sorry

/-- The union mean of two boundary flow lines is, pairing by pairing, a measurable function of the two
lines. The boundary data is split off: `h = h₀ + F` with `h₀` a zero-boundary field. The two local sets are
measurable versions of the parts of the traces in the half plane. -/
theorem union_mean_of_lines (P : Measure Ω) [IsProbabilityMeasure P]
    (k x y θ φ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (X Y : Ω → Curve) (hX : BoundaryLine k b x θ P h X) (hY : BoundaryLine k b y φ P h Y)
    (F : ℂ → ℝ) (hF : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes F)
    (h₀ : Ω → HField) (hh₀ : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P)
    (hsplit : ∀ ω (ψ : HTest), h ω ψ = h₀ ω ψ + ∫ z, F z * ψ z)
    (AX AY : Ω → Set ℂ)
    (hAX : Measurable[mΩ, hittingSigma] AX) (hAY : Measurable[mΩ, hittingSigma] AY)
    (hAXX : ∀ᵐ ω ∂P, AX ω = (X ω).finiteTrace ∩ QuantumZipper.H)
    (hAYY : ∀ᵐ ω ∂P, AY ω = (Y ω).finiteTrace ∩ QuantumZipper.H)
    (g : Ω → HField) (hg : IsLocalSetMean (fun ω => AX ω ∪ AY ω) h₀ P g)
    (ψ : HTest) :
    ∃ Ψ : Curve × Curve → ℝ, Measurable Ψ ∧ ∀ᵐ ω ∂P, g ω ψ = Ψ (X ω, Y ω) := by
  sorry

end IGBlueprint.PrintedIV
