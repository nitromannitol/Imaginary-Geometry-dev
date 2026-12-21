import IGBlueprint.Lib.N27_1JoinPrefix
import IGBlueprint.Lib.N27_1ForceReader
import IGBlueprint.Lib.N27_1PassiveReader

/-! Node 27.1 (board draft, igc-c2): **the force angle is a Borel function of the chain state.**

The chain state at the `n`-th stop is the prefix curve (`JoinPrefix.chainState_eq_prefixTo`,
under the pathwise stop conditions `GoodStops`: strictly increasing stops, tip off `0`). The prefix readers therefore read the
force angle from the chain:
* `recovers_chain_force` (ρ ≠ 0, integral form): `X (τ (n+1)) = Ξ ((state n, state (n+1)), X (τ n))`
  a.s. This is the explicit transport input `Ξ` of `CapStep.capStepDecoderX`, composed with the
  step decoder for `state (n+1)`.
* `recovers_chain_passive` (ρ = 0, passive marks): `X (τ n) = Ξ (state n)` a.s. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ChainForce

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω}

/-- Recovery is invariant under a.e. changes of the reading and of the read variable. -/
theorem recovers_of_ae_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A A' : Ω → X} {B B' : Ω → Y} (hA : A =ᵐ[P] A') (hB : B =ᵐ[P] B') (h : Recovers P A B) :
    Recovers P A' B' := by
  obtain ⟨hAm, f, hf, hfe⟩ := h
  refine ⟨hAm.congr hA, f, hf, ?_⟩
  filter_upwards [hfe, hA, hB] with ω h1 h2 h3
  rw [← h2, ← h3, h1]

/-- The pathwise stop conditions of the chain at `ω`: strictly increasing stops and the tip off
`0` at the stops (original 23.1, `ordinaryTo`). -/
def GoodStops (τ : ℕ → Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | (∀ m, τ m ω < τ (m + 1) ω) ∧ ∀ m, (R ω).η (τ m ω) ≠ 0}

/-- The chain state, as a function of the sample. -/
def state (τ : ℕ → Ω → ℝ) (R : Ω → PlaneRay) (n : ℕ) (ω : Ω) : Curve :=
  CapStepState.chainState (R ω) (fun m => τ m ω) n

theorem state_eq_read {τ : ℕ → Ω → ℝ} {R : Ω → PlaneRay} {ω : Ω} (hg : (R ω).generated)
    (hr : R ω ∈ N22_1.PrefixRegular) (hs : ω ∈ GoodStops τ R) (n : ℕ) :
    state τ R n ω = N22_1.prefixRead (τ n ω, R ω) := by
  obtain ⟨hτ, h0⟩ := hs
  rw [N22_1.prefixRead_eq hr]
  exact JoinPrefix.chainState_eq_prefixTo hg hτ h0 n

/-- **The force transport on the chain** (ρ ≠ 0, integral form). -/
theorem recovers_chain_force {τ : ℕ → Ω → ℝ} {R : Ω → PlaneRay} (n : ℕ) (hd : Measurable d)
    (hLaw : Q.map d = P)
    (hm₁ : Measurable fun ω => (τ n ω, R ω)) (hm₂ : Measurable fun ω => (τ (n + 1) ω, R ω))
    (hX₁ : Measurable fun ω => (R ω).X (τ n ω)) (hX₂ : Measurable fun ω => (R ω).X (τ (n + 1) ω))
    (hE : ∀ᵐ ω ∂P, ω ∈ ForceReader.Good (τ n) (τ (n + 1)) R)
    (hS : ∀ᵐ ω ∂P, ω ∈ GoodStops τ R) :
    Recovers P (fun ω => ((state τ R n ω, state τ R (n + 1) ω), (R ω).X (τ n ω)))
      (fun ω => (R ω).X (τ (n + 1) ω)) := by
  have h := ForceReader.recovers_force hd hLaw hm₁ hm₂ hX₁ hX₂ hE
  refine recovers_of_ae_eq ?_ (Filter.EventuallyEq.refl _ _) h
  filter_upwards [hE, hS] with ω hω hs
  obtain ⟨hg, hr, -⟩ := hω
  show ((N22_1.prefixRead (τ n ω, R ω), N22_1.prefixRead (τ (n + 1) ω, R ω)), (R ω).X (τ n ω)) =
    ((state τ R n ω, state τ R (n + 1) ω), (R ω).X (τ n ω))
  rw [state_eq_read hg hr hs n, state_eq_read hg hr hs (n + 1)]

/-- **The passive separator on the chain** (ρ = 0). -/
theorem recovers_chain_passive {τ : ℕ → Ω → ℝ} {R : Ω → PlaneRay} (n : ℕ) (hd : Measurable d)
    (hLaw : Q.map d = P) (hm : Measurable fun ω => (τ n ω, R ω))
    (hX : Measurable fun ω => (R ω).X (τ n ω))
    (hE : ∀ᵐ ω ∂P, ω ∈ PassiveReader.Good (τ n) R) (hS : ∀ᵐ ω ∂P, ω ∈ GoodStops τ R) :
    Recovers P (state τ R n) (fun ω => (R ω).X (τ n ω)) := by
  have h := PassiveReader.recovers_passive_X hd hLaw hm hX hE
  refine recovers_of_ae_eq ?_ (Filter.EventuallyEq.refl _ _) h
  filter_upwards [hE, hS] with ω hω hs
  obtain ⟨hg, hr, -⟩ := hω
  exact (state_eq_read hg hr hs n).symm

end ChainForce

end IGBlueprint.Lib.N27_1
