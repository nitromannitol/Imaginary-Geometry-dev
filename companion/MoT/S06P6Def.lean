import MoT.Sk06Def

/-!
# Words for P6: one attempt (text 09-marks 219 to 249)

A field `G` on the right half-strip is the unknown part beyond a cut; `m = a_0(0)` and the coefficients `α` of `cos y, cos 2y, …` at the cut
are known. The drift is `-c`. In `eq:future` the field beyond the cut is `beyond m (-c) α G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 Sk06

/-- The field beyond the cut: `m + d x + ∑ α_n e^{-nx} cos (n y) + G`. -/
def beyond (m d : ℝ) (α : ℕ → ℝ) (G : Fld rightStrip) : Fld rightStrip :=
  G + regular rightStrip fun z => m + d * z.re + tailFun α z

/-- The part `x > -l` of a field beyond the cut, in the chart with the point at distance `D` from the cut at `x = 0`. (For `l ≤ D`.) -/
def farPart (l D : ℝ) (K : Fld rightStrip) : Fld (farStrip l) := S03F1.comp (farStrip l) (fun z => z + D) K

/-- The coefficients `1, 2, …` of a field at the cut. -/
def coefs (H : Fld quantumStrip) (n : ℕ) : ℝ := mode (n + 1) H 0

/-- The radial coordinate of a field on the strip reaches `r` at or after the cut `x = 0`. -/
def HitsR (r : ℝ) (H : Fld quantumStrip) : Prop := ∃ x : ℝ, 0 ≤ x ∧ r ≤ mode 0 H x

/-- The distance from the cut to the first such place. -/
def distR (r : ℝ) (H : Fld quantumStrip) : ℝ := sInf {x | 0 ≤ x ∧ r ≤ mode 0 H x}

end MoT.S06P6
