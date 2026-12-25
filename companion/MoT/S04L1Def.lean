import MoT.SrfRad
import MoT.LevBasic

/-!
# The motion `R^{v,d}` (text §4.1, 06-levels lines 10 to 57): words

The law of `R^{v,d}` started at zero is `Lev.condPosLaw v d`; the process is `condPos v d` of `SrfRad`. Here: the kernels of the text and the
motion started at `x ≥ 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

/-- `g_t(z)`: the centered normal density of variance `v t`. -/
def gKer (v t z : ℝ) : ℝ := (√(2 * π * (v * t)))⁻¹ * Real.exp (-z ^ 2 / (2 * (v * t)))

/-- `p_t^d(x,y)`: the density of the motion with variance rate `v` and drift `d`, killed at zero. -/
def pKill (v d t x y : ℝ) : ℝ :=
  Real.exp (d * (y - x) / v - d ^ 2 * t / (2 * v)) * (gKer v t (y - x) - gKer v t (y + x))

/-- `u_t(y) = (y/t) g_t(y - d t)`: the density of the first hit of zero for the drift `-d`, from `y`. -/
def uHit (v d t y : ℝ) : ℝ := y / t * gKer v t (y - d * t)

/-- `s(x) = (v/2d)(1 - e^{-2dx/v})`, and `s(x) = x` for `d = 0`. -/
def sFun (v d x : ℝ) : ℝ := if d = 0 then x else v / (2 * d) * (1 - Real.exp (-2 * d * x / v))

/-- The transition density of `R^{v,d}` for the time `t`: from `x > 0` it is `p_t^d(x,y) s(y)/s(x)`, from `x = 0` the entrance density
`(2/v) u_t(y) s(y)`. -/
def qKer (v d t x y : ℝ) : ℝ :=
  if x = 0 then 2 / v * uHit v d t y * sFun v d y else pKill v d t x y * sFun v d y / sFun v d x

/-- The density of the values at the times `t 0 < t 1 < ... < t n` of the motion started at `x`. -/
def qChain (v d x : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ≥0) (y : Fin (n + 1) → ℝ) : ℝ :=
  qKer v d (t 0) x (y 0) * ∏ i : Fin n, qKer v d ((t i.succ : ℝ) - t i.castSucc) (y i.castSucc) (y i.succ)

/-- `sinh r / r`, as the mean of `exp (r c)` over the first coordinate `c = cos θ` of a uniform direction. -/
def shc (r : ℝ) : ℝ := (∫ θ in (0 : ℝ)..π, Real.exp (r * Real.cos θ) * Real.sin θ) / 2

/-- The law of the initial direction (polar angle `θ` with the drift, azimuth `φ`) of the motion started at radius `x`: the uniform
direction, tilted by the exponential of the scalar product of the initial vector with the drift, divided by `v`. -/
def dirLaw (v d x : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 π ×ˢ Ioo (-π) π)).withDensity fun a =>
    ENNReal.ofReal (Real.exp (d * x / v * Real.cos a.1) * Real.sin a.1 / (4 * π * shc (d * x / v)))

/-- The norm of `x·(direction a) + √v W_t + d t e₁`. -/
def radius (v d x : ℝ) (a : ℝ × ℝ) (w : HalfPath × HalfPath × HalfPath) (t : ℝ≥0) : ℝ :=
  √((x * Real.cos a.1 + √v * w.1 t + d * t) ^ 2 + (x * Real.sin a.1 * Real.cos a.2 + √v * w.2.1 t) ^ 2 +
    (x * Real.sin a.1 * Real.sin a.2 + √v * w.2.2 t) ^ 2)

/-- Text: "Starting at radius `x > 0` one can equivalently tilt the initial direction by the exponential of its scalar product with the
drift divided by `v`, using a vector of length `x`": the law of `R^{v,d}` started at `x`. -/
def condPosFrom (v d x : ℝ) : Measure HalfPath :=
  ((dirLaw v d x).prod (Lev.wiener.prod (Lev.wiener.prod Lev.wiener))).map fun q => Lev.toC (radius v d x q.1 q.2)

/-- The path read from the time `T` on. -/
def shiftPath (T : ℝ≥0) (w : HalfPath) : HalfPath := ⟨fun u => w (T + u), by fun_prop⟩

end MoT.S04L1
