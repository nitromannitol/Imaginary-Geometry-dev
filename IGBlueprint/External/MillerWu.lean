import IGBlueprint.Boundary
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# External results: Miller–Wu, *Intersections of SLE paths: the double and cut point dimension of SLE*

Source: J. Miller, H. Wu, arXiv 1303.4725 (the version in the reference folder), Theorems 1.5 and
1.6, p. 6 (printed page 6 = PDF page 6).

Correspondence of objects with the package:
* MW's `SLE_κ(ρ)` process from `0` to `∞` in `ℍ` with a single force point at `0⁺`, read on curves
  modulo parametrization, is `chordal k ⟨[], [(0, ρ)]⟩` (`IGBlueprint.Chordal`). For
  `ρ > −2` the one-mark word never reaches its continuation threshold.
* `η ∩ ℝ₊` is `c.realTrace ∩ Ioi 0`, a subset of `ℝ`. Its Hausdorff dimension in `ℝ` equals that
  in `ℂ`, since `ℝ → ℂ` is an isometry.
* "`h` is a GFF on `ℍ` with piecewise constant boundary data" and "`η_θ` is the flow line of `h`
  of angle `θ` starting from `0`" are `BoundaryLine k b 0 θ P h X` (`IGBlueprint.Boundary`). It
  holds when `X` is almost surely the completed trace of Leo's `InteractingSLE.IsFlowLine`. That
  predicate contains the statement that the field `h + θχ` is a GFF whose boundary data is that
  of the flow-line force word, obtained from `b`. Hence `h` is a GFF with boundary data
  `b.value`, piecewise constant off `b.changes` (`b.valid`). The same `h` is used for both
  angles.
* `η_{θ₁} ∩ η_{θ₂} ∩ ℍ` is `(X₁ ω).finiteTrace ∩ (X₂ ω).finiteTrace ∩ H`.

Leo's library and the package have neither theorem: searched for Miller, Wu, 1303.4725, and the
Hausdorff dimension results of Leo (`InteractingSLE.Spec.Dimension`: only interior upper bounds
for the trace).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.External.MillerWu

open IGBlueprint

/-- **Miller–Wu, Theorem 1.5**, arXiv 1303.4725, p. 6. "Suppose that `h` is a GFF on `ℍ` with
piecewise constant boundary data. Fix `κ ∈ (0,4)`, angles `θ₁ < θ₂ < θ₁ + κπ/(4−κ)`, and let
`ρ = (1/π)(θ₂ − θ₁)(2 − κ/2) − 2`. For `i = 1,2`, let `η_{θᵢ}` be the flow line of `h` starting
from `0`. We have that `dim_H(η_{θ₁} ∩ η_{θ₂} ∩ ℍ) = 2 − (1/(2κ))(ρ + κ/2 + 2)(ρ − κ/2 + 6)` almost
surely on the event `{η_{θ₁} ∩ η_{θ₂} ∩ ℍ ≠ ∅}`."
* The flow lines are `BoundaryLine k b 0 θᵢ P h Xᵢ`, and `b.valid` says the data are piecewise
  constant. See the module docstring.
* The dimension is a real number in `[0, 2]` on this range of `ρ`, and is written with
  `ENNReal.ofReal`. -/
theorem flowLine_intersection_dimH (k : ℝ) (hk : 0 < k) (hk4 : k < 4) (b : Steps)
    (hb : b.valid) (θ₁ θ₂ : ℝ) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + k * Real.pi / (4 - k))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (X₁ X₂ : Ω → Curve)
    (hX₁ : BoundaryLine k b 0 θ₁ P h X₁) (hX₂ : BoundaryLine k b 0 θ₂ P h X₂) :
    let ρ := (θ₂ - θ₁) * (2 - k / 2) / Real.pi - 2
    ∀ᵐ ω ∂P, ((X₁ ω).finiteTrace ∩ (X₂ ω).finiteTrace ∩ H).Nonempty →
      dimH ((X₁ ω).finiteTrace ∩ (X₂ ω).finiteTrace ∩ H) =
        ENNReal.ofReal (2 - (ρ + k / 2 + 2) * (ρ - k / 2 + 6) / (2 * k)) := by
  sorry

/-- **Miller–Wu, Theorem 1.6**, arXiv 1303.4725, p. 6. "Fix `κ > 0` and
`ρ ∈ ((−2) ∨ (κ/2 − 4), κ/2 − 2)`. Let `η` be an `SLE_κ(ρ)` process with a single force point
located at `0⁺`. Almost surely, `dim_H(η ∩ ℝ₊) = 1 − (1/κ)(ρ + 2)(ρ + 4 − κ/2)` (1.13)."
* The law of `η` is `chordal k ⟨[], [(0, ρ)]⟩`.
* `ℝ₊` is taken as `Ioi 0`. Adding the point `0` does not change the dimension.
* The value lies in `[0, 1]` on this range of `ρ`, and is written with `ENNReal.ofReal`. -/
theorem boundary_intersection_dimH (k : ℝ) (hk : 0 < k) (ρ : ℝ) (hρ₁ : -2 < ρ)
    (hρ₂ : k / 2 - 4 < ρ) (hρ₃ : ρ < k / 2 - 2) :
    ∀ᵐ c ∂chordal k ⟨[], [(0, ρ)]⟩,
      dimH (c.realTrace ∩ Ioi 0) = ENNReal.ofReal (1 - (ρ + 2) * (ρ + 4 - k / 2) / k) := by
  sorry

end IGBlueprint.External.MillerWu
