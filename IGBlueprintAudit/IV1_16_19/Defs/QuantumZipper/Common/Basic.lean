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

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The LQG constant `Q = 2/γ + γ/2`. -/
def Qc (γ : ℝ) : ℝ := 2 / γ + γ / 2

/-- The imaginary-geometry constant `χ = 2/√κ − √κ/2`. -/
def chiC (κ : ℝ) : ℝ := 2 / Real.sqrt κ - Real.sqrt κ / 2

end QuantumZipper

end

end
