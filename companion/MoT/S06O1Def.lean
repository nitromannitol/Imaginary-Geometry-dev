import IGBlueprint.S76QuantumData

/-!
# Words for the distortion in a strip (piece O1, text Lemma 6.1, proof)

The strip `ℝ × (0, π)` is `IGBlueprint.stripArea` (as a window: `IGBlueprint.quantumStrip`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric IGBlueprint
open scoped Real

namespace MoT.S06O1

/-- `δ(z) = 1 ∧ y ∧ (π − y)` for `z = x + iy` in the strip. -/
def depth (z : ℂ) : ℝ := min 1 (min z.im (π - z.im))

/-- `M(z) = 1 + |x|` for `z = x + iy`. -/
def size (z : ℂ) : ℝ := 1 + |z.re|

/-- The distortion bounds of `F` on the strip with the constant `K`, which is also the power of
`δ`. The positivity clauses say that no logarithm is taken of `0`. -/
structure Distorts (F : ℂ → ℂ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  deriv_ne : ∀ z ∈ stripArea, deriv F z ≠ 0
  /-- `|log |F'(z)|| ≤ K (M + |log δ|)` -/
  log_deriv : ∀ z ∈ stripArea, |Real.log ‖deriv F z‖| ≤ K * (size z + |Real.log (depth z)|)
  /-- `log⁺ |F(z)| ≤ K (M + |log δ|)` -/
  log_norm : ∀ z ∈ stripArea, Real.posLog ‖F z‖ ≤ K * (size z + |Real.log (depth z)|)
  dist_pos : ∀ z ∈ stripArea, 0 < infDist (F z) (frontier (F '' stripArea))
  /-- `−log dist(F(z), ∂C) ≤ K (M + |log δ|)`, `C = F(S)` -/
  log_dist : ∀ z ∈ stripArea,
    -Real.log (infDist (F z) (frontier (F '' stripArea))) ≤ K * (size z + |Real.log (depth z)|)
  /-- `|F(z) − F(w)| ≥ e^{−KM} δ(z)^K (1 ∧ |z − w|)`; no condition on the distance of `z`, `w` -/
  sep : ∀ z ∈ stripArea, ∀ w ∈ stripArea,
    Real.exp (-(K * size z)) * depth z ^ K * min 1 ‖z - w‖ ≤ ‖F z - F w‖
  /-- the same distance bound to each single point outside `C = F(S)` -/
  sep_out : ∀ z ∈ stripArea, ∀ p ∉ F '' stripArea,
    Real.exp (-(K * size z)) * depth z ^ K ≤ ‖F z - p‖

end MoT.S06O1
