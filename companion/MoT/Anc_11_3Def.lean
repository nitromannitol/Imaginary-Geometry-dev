import MoT.Anc11Def

/-! # Definitions and lemmas for `Anc_11_3` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- The two zooms of 11.3, on the window of radius `R`: at `-1` with the outer (left) ray as gauge, at `y`
with the outer (right) ray as gauge; the same `b` is added. The other special points of `H` are at
distance at least `1` from `-1`, and at least `y` from `y`. -/
def pairZoom (γ R b y : ℝ) (h : HField) : Fld (ballWin hWin R) × Fld (ballWin hWin R) :=
  (near R (zoom γ (.len .left) 1 b (atRoot γ (-1) h)),
    near R (zoom γ (.len .right) y b (atRoot γ y h)))

end MoT.Anc
