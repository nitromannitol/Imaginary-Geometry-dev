import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# Piece 8b, words: the moving strip of the chord

For a chord `a`, a strip chart `ψ` of the component cut off by an excursion and the coordinate `x` of the arc in `ψ`:
* `strip a ψ x v`: the chart of the same component in the half-plane of the time `v`, with the current tip at `0`
  (`F_v(z) = f_v(ψ(z + m(v)))` of the plan, `m = x`);
* `later a v`: the driver after the time `v`, started at `0`;
* `ahead a v t`: the point `η(t)`, `t ≥ v`, seen in the half-plane of the time `v` (the future curve).
-/

set_option autoImplicit false
noncomputable section
open Set IGBlueprint
open scoped NNReal

namespace MoT.Anc8

/-- The moving strip chart `F_v(z) = f_v(ψ(z + x(v)))`, `f_v` the centered map of the chord. -/
def strip (a : Stage) (ψ : ℂ → ℂ) (x : ℝ → ℝ) (v : ℝ≥0) (z : ℂ) : ℂ := a.centered v (ψ (z + x v))

/-- The driver after the time `v`: `r ↦ W(v + r) - W(v)`. -/
def later (a : Stage) (v : ℝ≥0) (r : ℝ) : ℝ := a.realDriver (v + r) - a.realDriver v

/-- The future curve in the half-plane of the time `v`. -/
def ahead (a : Stage) (v t : ℝ≥0) : ℂ := a.centered v (a.η t)

/-- The force point in the half-plane of the time `v`: the centered image of `0⁺`. -/
def forceAt (a : Stage) (v : ℝ≥0) : ℝ := a.V .right 0 v - a.W v

end MoT.Anc8
