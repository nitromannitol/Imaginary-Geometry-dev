import IGBlueprint.Radial

/-!
# External results: Alberts–Kozdron–Lawler, *The Green's function for the radial SLE*

Source: T. Alberts, M. J. Kozdron, G. F. Lawler, *The Green's function for the radial
Schramm–Loewner evolution*, arXiv 1207.3721v1. Page numbers are those printed in the arXiv file.

Correspondence of objects (p. 3–4, (6); p. 6, (20)–(21); p. 7, (30); p. 13, Lemmas 5.1–5.2):
* `H∗` is `ℍ` with `w₁ ~ w₂` when `w₁ − w₂ ∈ πℤ`, and `ψ(z) = e^{2iz}` maps `H∗` onto `D \ {0}`.
  A point `z = x + iy ∈ H∗` is written with its representative `x ∈ [−π/2, π/2]` (as in Lemma 5.1,
  p. 13), so that `S(z) = y/|z|` is well defined; `x = ±π/2` give the same point and the same `S`.
* Radial `SLE_κ` in `H∗` from `0` to `∞` is mapped by `ψ` to radial `SLE_κ` in `D` from `1` to `0`
  (p. 6: `g_t(e^{2iz}) = exp{2i h_t(z)}`). After a linear time change its driving point is
  `exp(i√κ B_t)`. This is the package's `radial κ 0 ⟨0, []⟩` (`IGBlueprint.Radial`: driving angle
  `W_t = √κ B_t`, maps `g_t = Radial.g r t` with `g_t'(0) = e^t`, no force points).
* `Υ̃_t(z) = Υ_{H∗ \ γ_t}(z)` is the conformal radius (Lawler's normalization) of the slit domain at
  `z`. Conformal radius is covariant under conformal maps, so
  `Υ̃_t(z)/Υ̃_0(z) = crad(D_t, w)/crad(D, w)` with `w = e^{2iz}` and `D_t = Radial.dom r t`. In the
  disk, `crad(D_t, w) = (1 − |g_t(w)|²)/|g_t'(w)|` and `crad(D, w) = 1 − |w|²`; the constant factor
  of Lawler's normalization cancels in the ratio.
* `Υ̃_∞(z) = lim_{t→∞} Υ̃_t(z)`. This limit is nonincreasing, so `Υ̃_∞(z) ≤ ε Υ̃_0(z)` says that
  for every `δ > 0` some time `t` has `crad(D_t, w) ≤ (ε + δ)(1 − |w|²)`. A time with `w ∉ D_t`
  (the path has reached `w`) counts as `Υ̃_∞(z) = 0`. At `κ = 2` the path is simple and swallows no
  region, so this is the only way to leave `D_t`.

Leo's library has no statement of this result (searched: Kozdron, Alberts; the only mention is a
remark in a proof comment).
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace IGBlueprint.External.AlbertsKozdronLawler

open IGBlueprint

/-- **Alberts–Kozdron–Lawler, Proposition 5.3**, arXiv 1207.3721v1, p. 13, at `κ = 2`. "There exists
`0 < c₁ < c₂ < ∞` such that if `z = x + iy ∈ H∗` with `y ≤ 1` and `ε ≤ 1/2`, then
`c₁ S(z)^{4a−1} ε^{2−d} ≤ P{Υ̃_∞(z) ≤ ε Υ̃_0(z)} ≤ c₂ S(z)^{4a−1} ε^{2−d}`, where `S(z) = y/|z|`."
* Here `a = 2/κ` (p. 2) and `d = 1 + κ/8` (p. 1), so at `κ = 2`, `4a − 1 = 3` and `2 − d = 3/4`.
* The paper fixes `κ < 8` (p. 4). Only `κ = 2` is stated here. For `κ > 4` the reading of
  `Υ̃_∞` would also have to account for swallowed points.
* `ε > 0` is assumed (the event is defined with `ε Υ̃_0(z)`).
* See the module docstring for the correspondence of objects. -/
theorem conformal_radius_drop :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x y ε : ℝ, x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) → 0 < y → y ≤ 1 → 0 < ε → ε ≤ 1 / 2 →
        let w : ℂ := Complex.exp (2 * Complex.I * (x + y * Complex.I))
        let S : ℝ := y / ‖(x + y * Complex.I : ℂ)‖
        let E : Set Radial := {r | ∀ δ : ℝ, 0 < δ → ∃ t : ℝ≥0, w ∈ r.dom t →
          (1 - ‖r.g t w‖ ^ 2) / ‖deriv (r.g t) w‖ ≤ (ε + δ) * (1 - ‖w‖ ^ 2)}
        ENNReal.ofReal (c₁ * S ^ 3 * ε ^ (3 / 4 : ℝ)) ≤ radial 2 0 ⟨0, []⟩ E ∧
          radial 2 0 ⟨0, []⟩ E ≤ ENNReal.ofReal (c₂ * S ^ 3 * ε ^ (3 / 4 : ℝ)) := by
  sorry

end IGBlueprint.External.AlbertsKozdronLawler
