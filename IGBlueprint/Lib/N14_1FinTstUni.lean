import IGBlueprint.Lib.N14_1Assembly
import IGBlueprint.Lib.N14_1Hahn

/-!
# Node 14.1, uniqueness: the tests are equivalent to uniqueness

In `n14_1_of_tests` the frame is chosen after the two candidate laws `ν` and `π`. So its hypothesis
`htests` is exactly the uniqueness of the bichordal law:

* `Uniq k w`: two `Bichord k w` laws are equal;
* **`trivial_tests`**: a probability law of the left curve has tests over a frame with one label, one
  level type, whole curves as left records and a point as right record. So `ν = π` gives the tests.

The structures `Frame` and `Tested` are in `N14_1Tests.lean` of the shared main, which is not in this
tree. The fields are therefore proved here for the data written out, and the frame itself is built
from them in the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N14_1FinTst
open IGBlueprint

/-- Uniqueness of the bichordal law. -/
def Uniq (k : ℝ) (w : Word) : Prop :=
  ∀ ν π, Bichord k w ν → Bichord k w π → ν = π

/-- The forward kernel of the trivial frame: the right record is a point. -/
def fwd : Kernel Curve Unit := Kernel.const Curve (Measure.dirac ())

/-- The backward kernel of the trivial frame: the left record has law `ρ`. -/
def bwd (ρ : Measure Curve) : Kernel Unit Curve := Kernel.const Unit ρ

instance : IsFiniteKernel fwd := by unfold fwd; infer_instance

instance (ρ : Measure Curve) [IsFiniteMeasure ρ] : IsFiniteKernel (bwd ρ) := by
  unfold bwd; infer_instance

theorem fwd_overlap (x x' : Curve) : ¬ fwd x ⟂ₘ fwd x' := by
  rintro ⟨S, -, h, h'⟩
  have e : fwd x univ ≤ fwd x S + fwd x' Sᶜ := by
    rw [← union_compl_self S]
    exact measure_union_le S Sᶜ
  rw [h, h', add_zero] at e
  simp [fwd] at e

theorem fwd_joint (ρ : Measure Curve) [IsFiniteMeasure ρ] :
    ρ ⊗ₘ fwd = ρ.prod (Measure.dirac ()) := Measure.compProd_const

theorem bwd_joint (ρ : Measure Curve) [IsFiniteMeasure ρ] :
    ((Measure.dirac ()) ⊗ₘ bwd ρ).map Prod.swap = ρ.prod (Measure.dirac ()) := by
  rw [show (Measure.dirac ()) ⊗ₘ bwd ρ = (Measure.dirac ()).prod ρ from Measure.compProd_const,
    Measure.prod_swap]

end IGBlueprint.Lib.N14_1FinTst
