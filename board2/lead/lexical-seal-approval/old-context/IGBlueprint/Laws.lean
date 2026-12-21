import IGBlueprint.Imports

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! Probability conventions. The ambient spaces here and below are ordinary small
measurable spaces. A property of a conditional law holds almost everywhere over
the joint observation, with ONE disintegration for the entire property. -/

variable {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

/-- An observation with the specified law, allowing restriction to an event first. -/
def HasLawOn (P : Measure Ω) (F : Ω → X) (μ : Measure X) : Prop :=
  AEMeasurable F P ∧ P.map F = μ

/-- Version measurable without completing the target or source. -/
def Recovers (P : Measure Ω) (X₁ : Ω → X) (Y₁ : Ω → Y) : Prop :=
  AEMeasurable X₁ P ∧ ∃ f : X → Y, Measurable f ∧ (∀ᵐ ω ∂P, f (X₁ ω) = Y₁ ω)

/-- Equality of joint measures on rectangles. No restriction on values of K
outside the law of the conditioning data. -/
def Given (P : Measure Ω) (F : Ω → X) (G : Ω → Y) (K : X → Measure Y) : Prop :=
  AEMeasurable F P ∧ AEMeasurable G P ∧ AEMeasurable K (P.map F) ∧
  (∀ᵐ x ∂P.map F, IsProbabilityMeasure (K x)) ∧
  ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
    P {ω | F ω ∈ A ∧ G ω ∈ B} = ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P

/-- Test a disintegration against a predicate on probability laws. -/
def Conditional (P : Measure Ω) (F : Ω → X) (G : Ω → Y)
    (R : X → Measure Y → Prop) : Prop :=
  ∃ K, Given P F G K ∧ ∀ᵐ x ∂P.map F, R x (K x)

/-- Each input in the indicated set, including inputs of measure zero.
The map has a Borel extension. -/
def ProbKernelOn (D : Set X) (K : X → Measure Y) : Prop :=
  (∃ L : X → Measure Y, Measurable L ∧ EqOn L K D) ∧ ∀ x ∈ D, IsProbabilityMeasure (K x)

/-- The observation sigma field. -/
@[instance_reducible] def observed (F : Ω → X) : MeasurableSpace Ω :=
  MeasurableSpace.comap F inferInstance

/-- Events equal modulo P to some event in m. -/
def Known (P : Measure Ω) (m : MeasurableSpace Ω) (A : Set Ω) : Prop :=
  ∃ B : Set Ω, MeasurableSet[m] B ∧ (∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B)

def Equivalent (μ ν : Measure X) : Prop := μ ≪ ν ∧ ν ≪ μ

def Coupling (J : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  J.map Prod.fst = μ ∧ J.map Prod.snd = ν

def normalize (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

def weight (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

def IsTilt (ν μ : Measure X) (w : X → ℝ) : Prop :=
  Integrable w μ ∧ (∀ᵐ x ∂μ, 0 ≤ w x) ∧ 0 < ∫ x, w x ∂μ ∧ ν = normalize (weight μ w)

def tv (μ ν : Measure X) : ℝ :=
  sSup {r | ∃ A, MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal|}

def Setwise {ι : Type} (L : Filter ι) (μ : ι → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun i => ∫ x, f x ∂μ i) L (𝓝 (∫ x, f x ∂ν))

/-- Convergence against bounded continuous functions, allowing a distance given
as a formula (e.g. Fréchet distance on the directed quotient). -/
def WeakFor {ι : Type} (d : X → X → ℝ) (L : Filter ι) (μ : ι → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, (∀ x, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y, d x y < δ → |f x - f y| < ε) → (∃ C, ∀ x, |f x| ≤ C) →
    Tendsto (fun i => ∫ x, f x ∂μ i) L (𝓝 (∫ x, f x ∂ν))

def Deterministic (μ : Measure X) : Prop := ∃ x, μ = Measure.dirac x

/-- Existence of a joint probability with a given collection of observations.
A convenient way of binding the sample space once, including its measurable structure. -/
structure Experiment where
  space : Type
  sigma : MeasurableSpace space
  law : @Measure space sigma

attribute [instance] Experiment.sigma

def Experiment.prob (e : Experiment) : Prop := IsProbabilityMeasure e.law

/-- The notion of a positive event used for all inner probability assertions. -/
def Positive (P : Measure Ω) (A : Set Ω) : Prop :=
  ∃ B : Set Ω, MeasurableSet B ∧ B ⊆ A ∧ 0 < P B

end IGBlueprint
