import IGBlueprint.Bridges

/-!
# Node 13.5: the steps

`Post`: the only input that is not proved, one clause of node 12.2. `Cond`: a stationary law has the conditional law of
the middle given its end segments. `Dom`: a stationary law with these conditional laws is dominated by the law `Q` of the
profile. `Read`: small end pieces in the metric of the sphere determine the end segments at a low level.
`One`: a dominated law with the same conditional laws is `Q`. `of_steps`: the node.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_5Fin

open IGBlueprint

/-- The input: under a stationary step the old path given both walks is a redraw between their shields. This is the
second clause of node 12.2, for one profile. -/
def Post (k : ℝ) (p : Profile) : Prop :=
  ∀ (ν : Measure Curve) (A : Measure Update), p.stepLaw k ν A → A.map Update.new = ν →
    Given A Update.draws Update.old (p.redraw k ∘ shields)

/-- Step 1. -/
def Cond (k : ℝ) (p : Profile) : Prop :=
  ∀ ν, p.stationary k ν → ∀ n : ℝ, p.clearEnds n → whole.conditioned p k n ν

/-- Step 2. -/
def Dom (k : ℝ) (p : Profile) : Prop :=
  ∀ ν, p.stationary k ν → (∀ n : ℝ, p.clearEnds n → whole.conditioned p k n ν) → ν ≪ p.Q k

/-- Step 3. -/
def Read : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ n : ℝ in atTop, ∀ x : Curve, Middle x →
    takeStubs n x = ((x.stub r).through (atLevel (-n)), (x.rev.stub r).through (atLevel n))

/-- Step 4. -/
def One (k : ℝ) (p : Profile) : Prop :=
  ∀ ν, IsProbabilityMeasure ν → ν ≪ p.Q k → (∀ n : ℝ, p.clearEnds n → whole.conditioned p k n ν) → ν = p.Q k

/-- **The node from its steps.** -/
theorem of_steps {k : ℝ} {p : Profile} (hP : ∀ ν, p.stationary k ν → IsProbabilityMeasure ν) (h0 : p.stationary k (p.Q k))
    (h1 : Cond k p) (h2 : Dom k p) (h4 : One k p) : ∀ μ, p.stationary k μ ↔ μ = p.Q k := fun μ =>
  ⟨fun h => h4 μ (hP μ h) (h2 μ h (h1 μ h)) (h1 μ h), fun h => h ▸ h0⟩

end IGBlueprint.Lib.N13_5Fin
