import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Loewner.Forward
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Basic
import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.GFF.Defs
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Copies from `ig/quantum_zipper/QuantumZipper/Statements/Thm11.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuantumZipper

/-- The measure `ρ⁺(z) dz` of the positive part of a test function (as in `pairTest`). -/
noncomputable def testMeasPos (ρ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (ρ z)

/-- The measure `ρ⁻(z) dz` of the negative part of a test function (as in `pairTest`). -/
noncomputable def testMeasNeg (ρ : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (-ρ z)

/-- `Cov(⟨h,ρ⟩, ⟨h,σ⟩)` for `h` a zero-boundary GFF on the open set `U`: the dual Dirichlet
covariance `dualCov U (zeroSpace U)` of `IsZeroBoundaryGFFOn U`, expanded bilinearly on the
signed measures `ρ⁺ − ρ⁻` and `σ⁺ − σ⁻`. -/
noncomputable def zeroGFFTestCov (U : Set ℂ) (ρ σ : ℂ → ℝ) : ℝ :=
  dualCov U (zeroSpace U) (testMeasPos ρ) (testMeasPos σ)
    - dualCov U (zeroSpace U) (testMeasPos ρ) (testMeasNeg σ)
    - dualCov U (zeroSpace U) (testMeasNeg ρ) (testMeasPos σ)
    + dualCov U (zeroSpace U) (testMeasNeg ρ) (testMeasNeg σ)

end QuantumZipper

end
