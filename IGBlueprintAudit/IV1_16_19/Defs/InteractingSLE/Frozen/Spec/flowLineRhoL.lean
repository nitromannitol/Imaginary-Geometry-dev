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
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_rightLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_leftLim
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.PiecewiseConstantBoundaryData_jumpSet
import IGBlueprintAudit.IV1_16_19.Defs.InteractingSLE.Frozen.Spec.flowLineNL

/-! Copies from `ig/interacting_sle/InteractingSLE/Frozen/Spec/flowLineRhoL.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

universe u

namespace InteractingSLE

/-- The left mark weights of the force word of the angle-`θ` flow line from `x` of the field
`h + θχ`, where `h` has boundary data `b` (see `flowLineNL`): the seed mark `0⁻` has weight
`-(b(x⁻) + θχ)/λ - 1`, and the mark at `y - x` of a genuine jump `y < x` has weight
`(b(y⁺) - b(y⁻))/λ` (`λ = sleLambda κ`, `χ = QuantumZipper.chiC κ`). With these weights the
force-word boundary data of Theorem 1.1, `-λ(1 + Σ_{i ≤ j} ρ^{i,L})` on the left, equal
`b(· + x) + θχ` off the marks. The seed mark is kept even when its weight is `0` (passive mark). -/
def flowLineRhoL (κ : ℝ) (b : ℝ → ℝ) (jumps : Finset ℝ) (x θ : ℝ) :
    Fin (flowLineNL b jumps x) → ℝ :=
  Fin.cons
    (-(PiecewiseConstantBoundaryData.leftLim b x + θ * QuantumZipper.chiC κ) / sleLambda κ - 1)
    fun i =>
      let y := ((PiecewiseConstantBoundaryData.jumpSet b jumps).filter (· < x)).orderEmbOfFin rfl
        (Fin.rev i)
      (PiecewiseConstantBoundaryData.rightLim b y - PiecewiseConstantBoundaryData.leftLim b y) /
        sleLambda κ

end InteractingSLE

end

end
