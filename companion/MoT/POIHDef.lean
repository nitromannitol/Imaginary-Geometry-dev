import Mathlib
import QuantumZipper.Proofs.Probability.BMExistence

/-!
# The word of: joint characteristic function of independent Poisson variables
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MoT.POIH

/-- The real variables `X i` have the joint characteristic function of independent Poisson variables of means `r i`.
(It is equivalent to "independent with these Poisson laws", see `IsPC.iIndepFun` and `IsPC.hasLaw`.) -/
def IsPC {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (r : ι → ℝ≥0) (X : ι → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ θ : ι → ℝ, ∫ ω, Complex.exp (∑ i, (θ i * X i ω : ℝ) * Complex.I) ∂P =
    Complex.exp (∑ i, (r i : ℂ) * (Complex.exp (θ i * Complex.I) - 1))

end MoT.POIH
