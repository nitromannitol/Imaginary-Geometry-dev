import InteractingSLE.Spec.Coupling.Assembly11BProvider

/-!
# The facts about the driving process which the construction of a coupling uses

The construction of the coupling of an `SLE_κ(ρ)` with a field (library `InteractingSLE`) uses the
driving process only through the functional `cfAt`: the characteristic function of the conditional
law of the field given the curve. `CfFacts` lists what is used: the functional is measurable and a
martingale at stopping times before the lifetime, and at time zero it is the characteristic function
of the field with mean `u₀`. Here `u ω t` is any function harmonic in the upper half plane, not only
the harmonic extension of boundary data.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling LQGMetric GFF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- What the construction of the coupling uses of the driving process. -/
structure CfFacts (κ : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (u : Ω → ℝ≥0 → ℂ → ℝ) (u₀ : ℂ → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  adapted : AdaptedBefore 𝓕 ζ W
  path : ∀ᵐ ω ∂P, ContinuousOn (fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧ W 0 ω = 0
  harm : ∀ ω s, InnerProductSpace.HarmonicOnNhd (u ω s) H
  harm₀ : InnerProductSpace.HarmonicOnNhd u₀ H
  meas : ∀ (ψ : TestOn upperHalfPlaneOpens) {τ : Ω → ℝ≥0},
    IsStoppingTime (usualAugmentation 𝓕 P) (fun ω => (τ ω : WithTop ℝ≥0)) →
    (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω))) →
    ∀ θ : ℝ, AEStronglyMeasurable (cfAt κ W u ψ θ τ) P
  mart : ∀ (ψ : TestOn upperHalfPlaneOpens) {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (σ ω : WithTop ℝ≥0)),
    IsStoppingTime (usualAugmentation 𝓕 P) (fun ω => (τ ω : WithTop ℝ≥0)) →
    (∀ ω, σ ω ≤ τ ω) →
    (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω))) →
    ∀ {S : Set Ω}, MeasurableSet[hσ.measurableSpace] S → ∀ θ : ℝ,
      ∫ ω in S, cfAt κ W u ψ θ τ ω ∂P = ∫ ω in S, cfAt κ W u ψ θ σ ω ∂P
  zero : ∀ (ψ : TestOn upperHalfPlaneOpens) (θ : ℝ),
    ∫ ω, cfAt κ W u ψ θ (fun _ => 0) ω ∂P =
      Complex.exp (Complex.I * θ * ((∫ z, u₀ z * ψ z : ℝ) : ℂ) -
        θ ^ 2 * ((greenEnergy0 ψ : ℝ) : ℂ) / 2)

variable {κ : ℝ} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

theorem CfFacts.cont₀ (hF : CfFacts κ P 𝓕 W ζ u u₀) : ContinuousOn u₀ H :=
  fun z hz => (hF.harm₀ z hz).1.continuousAt.continuousWithinAt

/-- The expectation of the functional at a stopping time before the lifetime is that of time zero. -/
theorem CfFacts.integral_eq (hF : CfFacts κ P 𝓕 W ζ u u₀) (ψ : TestOn upperHalfPlaneOpens)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (τ ω : WithTop ℝ≥0))
    (hτs : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (τ ω))) (θ : ℝ) :
    ∫ ω, cfAt κ W u ψ θ τ ω ∂P =
      Complex.exp (Complex.I * θ * ((∫ z, u₀ z * ψ z : ℝ) : ℂ) -
        θ ^ 2 * ((greenEnergy0 ψ : ℝ) : ℂ) / 2) := by
  have h0 : IsStoppingTime (usualAugmentation 𝓕 P) fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) :=
    isStoppingTime_const _ _
  have h := hF.mart ψ h0 hτ (fun ω => zero_le (a := τ ω)) hτs (S := univ)
    MeasurableSet.univ θ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [h, hF.zero]

end IGBlueprint.PrintedIV.R4A
