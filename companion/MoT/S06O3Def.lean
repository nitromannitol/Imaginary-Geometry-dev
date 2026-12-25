import MoT.Anc6Def
import MoT.S06O2Def

/-!
# Words for the field read at a moving cut (piece O3, text Lemma 6.1)

A field `H` on the strip is cut at `x = x₀`. In the chart of the cut (`Anc6.slide x₀ H = H(· + x₀)`) the past
is the field on the open left half-strip `x < 0`: `past H x₀`. Everything below is a function of the past:
* `rule n`: the coefficient `a_n(x₀)`;
* `pastDecay`: the harmonic continuation `P_{x₀}(· + x₀)` into `x > 0`;
* `pastField d`: the known part `a_0(x₀) + d x + P_{x₀}(· + x₀)` as a distribution on `x > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O3

open Anc6

/-- The field strictly to the left of the cut `x₀`, in the chart of the cut. -/
def past (H : Fld quantumStrip) (x₀ : ℝ) : Fld leftStrip := restrictField leftStrip (slide x₀ H)

/-- The test `ρ_k(-x) χ_l(y) c_n cos (n y)`; it has its support in `x < 0`. -/
def cutTest (n k l : ℕ) : Test leftStrip := asTest leftStrip (modeTest n l fun t => S06O2.rho k (0 - t))

/-- The value at the cut of the `n`-th vertical coefficient, read from the field on `x < 0`: first the
cutoff in `y` is removed, then the average in `x` is contracted to the cut. -/
def rule (n : ℕ) (g : Fld leftStrip) : ℝ :=
  limUnder atTop fun k => limUnder atTop fun l => g (cutTest n k l)

/-- The harmonic continuation from the cut: `∑_{n ≥ 1} a_n e^{-n x} cos (n y)` with the coefficients `rule n g`. -/
def pastDecay (g : Fld leftStrip) (z : ℂ) : ℝ :=
  ∑' n : ℕ, rule (n + 1) g * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)

/-- The known part `a_0 + d x + P`. -/
def pastKnown (d : ℝ) (g : Fld leftStrip) (z : ℂ) : ℝ := rule 0 g + d * z.re + pastDecay g z

/-- The coefficients at the cut grow at most like `n²`. -/
def Slow (g : Fld leftStrip) : Prop := ∃ C : ℕ, ∀ n : ℕ, |rule (n + 1) g| ≤ C * ((n + 1 : ℕ) : ℝ) ^ 2

/-- The known part as a distribution on `x > 0` (zero if the coefficients are not `Slow`). -/
def pastField (d : ℝ) (g : Fld leftStrip) : Fld rightStrip :=
  if Slow g then regular rightStrip (pastKnown d g) else 0

end MoT.S06O3
