import IGBlueprint.S76QuantumData
import Mathlib
import MoT.SrfBase

/-!
# Words for S10 (text §10, "Equality of the two lengths on a finite slit")
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S10

/-- The mean `(2/γ) log|z|` of the text. -/
def logMean (γ : ℝ) (z : ℂ) : ℝ := 2 / γ * Real.log ‖z‖

/-- `F^* Y = Y ∘ F + Q log|F'|` with `Y = G + (2/γ) log|z|` and `F = F_{0,T}` the centered reverse map
of the driver `W` at time `T`; text §10: "Write `Y = G + (2/γ) log|z|` ... Let `H` be `F_{0,T}^* Y`". -/
def slitField (γ : ℝ) (W : ℝ → ℝ) (T : ℝ) (G : HField) : HField :=
  chg γ hWin (QuantumZipper.revMap W T) (G + regular hWin (logMean γ))

end MoT.S10
