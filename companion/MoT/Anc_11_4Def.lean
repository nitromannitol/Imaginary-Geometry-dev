import MoT.Anc11Slit
import MoT.Anc11Def

/-! # Definitions and lemmas for `Anc_11_4` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The scale `ε₀` of the length zoom of `J` at `0`, with the negative ray as gauge. -/
def scaleJ (γ w : ℝ) (σ : Test hWin) (a : Stage) (G : HField) (b : ℝ) : ℝ :=
  zoomScale γ (.len .left) 1 b (fieldJ γ w σ a G)

end MoT.Anc
