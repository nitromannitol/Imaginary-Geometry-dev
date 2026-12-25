import IGBlueprint.Lib.N25_6WindowReadMeas

/-!
# The Bessel clock: words (text §4.2, `eq:clockBES`, piece B1)

"For a continuous radial path `X` on strip time `x`, write `U = exp(γX/2)`, `dτ = (kv/4) e^{γX} dx`", with `k = γ²`.
The path lives on a set `I` of strip times: `I = [0,∞)` for a path from a given start, `I = ℝ` for a path which comes from `-∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace MoT.S04B1

/-- The speed `kv/4 · e^{γ X_x}` of the clock, `k = γ²`. -/
def speed (γ v : ℝ) (X : ℝ → ℝ) (x : ℝ) : ℝ := γ ^ 2 * v / 4 * Real.exp (γ * X x)

/-- The clock `τ(x)`: the integral of the speed over the strip times `y ∈ I`, `y ≤ x`. -/
def clock (γ v : ℝ) (I : Set ℝ) (X : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in I ∩ Iic x, speed γ v X y

open Classical in
/-- `U = exp(γX/2)` read in the time of the clock: the value at the strip time `x ∈ I` with `τ(x) = s`; zero if there is none
(the starting value of a path from `-∞`, and the value after a finite total clock). -/
def inClock (γ v : ℝ) (I : Set ℝ) (X : ℝ → ℝ) (s : ℝ≥0) : ℝ :=
  if h : ∃ x ∈ I, clock γ v I X x = s then Real.exp (γ / 2 * X h.choose) else 0

/-- The dimension `δ = 2 + 4d/(γv)`. -/
def dim (γ v d : ℝ) : ℝ := 2 + 4 * d / (γ * v)

/-- The coefficient `c = (δ-1)/2` of the Bessel equation `dU = dβ + (c/U) dτ`. -/
def coef (γ v d : ℝ) : ℝ := (dim γ v d - 1) / 2

/-- `V` solves `V_s = u + b_s + ∫₀ˢ c/V` for all times `s ≤ S`, with an integrable `1/V`. -/
def SolvesUpTo (c u : ℝ) (b V : ℝ≥0 → ℝ) (S : ℝ) : Prop :=
  ∀ s : ℝ≥0, (s : ℝ) ≤ S → IntervalIntegrable (fun r : ℝ => (V r.toNNReal)⁻¹) volume 0 s ∧
    V s = u + b s + ∫ r in (0 : ℝ)..s, c / V r.toNNReal

/-- Brownian motion of variance rate `v` and drift `d` from `x₀`, read at real times (constant before time zero). -/
def driftPath (v d x₀ : ℝ) (b : ℝ≥0 → ℝ) (x : ℝ) : ℝ := x₀ + Real.sqrt v * b x.toNNReal + d * x.toNNReal

end MoT.S04B1
