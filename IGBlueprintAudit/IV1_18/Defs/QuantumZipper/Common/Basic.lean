import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Support

/-! Copies from `ig/quantum_zipper/QuantumZipper/Common/Basic.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

noncomputable section

open MeasureTheory

namespace QuantumZipper

/-- The open upper half-plane `ℍ = {z : Im z > 0}`, as a subset of `ℂ`. -/
def H : Set ℂ := {z | 0 < z.im}

end QuantumZipper

end

end
