import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Kernels
import IGBlueprintAudit.IV1_16_19.Defs.LQGMetric.Field.ZeroBoundary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Independence.Basic
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_jumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_leftLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_rightLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsPiecewiseConstantBoundaryData
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.upperHalfPlaneOpens
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOptionalHullCoupling
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineRhoR
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXL
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineXR
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Filtration
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsBoundedHarmonicExtension
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition

/-! Copies from `IGBlueprint/Laws.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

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

def Coupling (J : Measure (X × Y)) (μ : Measure X) (ν : Measure Y) : Prop :=
  J.map Prod.fst = μ ∧ J.map Prod.snd = ν

def normalize (μ : Measure X) : Measure X := (μ univ)⁻¹ • μ

def weight (μ : Measure X) (w : X → ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (w x))

/-- Existence of a joint probability with a given collection of observations.
A convenient way of binding the sample space once, including its measurable structure. -/
structure Experiment where
  space : Type
  sigma : MeasurableSpace space
  law : @Measure space sigma

attribute [instance] Experiment.sigma

end IGBlueprint

end

end
