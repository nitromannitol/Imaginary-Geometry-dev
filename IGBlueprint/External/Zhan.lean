import IGBlueprint.Chordal

/-!
# External results: Zhan, *Reversibility of some chordal SLE(κ; ρ) traces*

Source: D. Zhan, arXiv 0807.3265v2, Theorem 1.1, p. 1.

Correspondence of objects with the package:
* Zhan's chordal `SLE(κ; ρ)` trace started from `(0; 0^σ)`, `σ ∈ {+, −}` (one degenerate force
  point at `0⁺` or `0⁻`, p. 3), read on curves modulo time change, has law
  `chordal k (Word.one σ 0 ρ)`. Here `Word.one .right 0 ρ = ⟨[], [(0, ρ)]⟩` is the force point
  `0⁺` and `Word.one .left 0 ρ = ⟨[(0, ρ)], []⟩` is `0⁻`.
* `t ↦ β₀(1/t)` is the reversed curve: the law `(chordal k w).map Curve.rev`. This is the
  package's `backwards` (`IGBlueprint.S03`), written out because this file must not import
  that module.
* `W₀(z) = 1/z̄` is `antiExchange = mirror ∘ exchange`: `z ↦ −conj(−1/z) = 1/z̄`
  (`IGBlueprint.Geometry`). Applying it to curves is `inChart antiExchange`.
* "after a time-change … has the same distribution" is equality of laws on `Curve`, whose points
  are curves modulo reparametrization. Both curves run from `0` to `∞`.

The map: the PDF of arXiv 0807.3265v2 prints `W₀(z) = 1/z̄` in Theorem 1.1 (and in Conjecture 1
and Theorem 1.2). The plain text extraction drops the bar and reads `1/z`, as the blueprint
audit noted. The map `1/z` does not preserve `ℍ`. The statement below uses the map `1/z̄`.

Leo's library has no reversal theorem for `SLE(κ; ρ)` (searched: reversal, reversibility,
0807.3265). The package does not prove this theorem.
-/

noncomputable section

open MeasureTheory

namespace IGBlueprint.External.Zhan

open IGBlueprint

/-- **Zhan, Theorem 1.1**, arXiv 0807.3265v2, p. 1. "Let `κ ∈ (0, 4)` and `ρ ≥ (κ − 4)/2`.
Suppose `β₀(t)`, `0 ≤ t < ∞`, is a chordal `SLE(κ; ρ)` trace started from `(0; 0^σ)`, where
`σ ∈ {+, −}`. Let `W₀(z) = 1/z̄`. Then after a time-change, `W₀(β₀(1/t))`, `0 < t < ∞`, has the
same distribution as `β₀(t)`, `0 < t < ∞`."
* `W₀(z) = 1/z̄` is `antiExchange`, applied after reversal. The text extraction prints `1/z`; the
  PDF has the bar.
* The side `σ` is `σ : Side`. See the module docstring for the other objects. -/
theorem reversal_one_force (k ρ : ℝ) (hk : 0 < k) (hk4 : k < 4) (hρ : (k - 4) / 2 ≤ ρ)
    (σ : Side) :
    inChart antiExchange ((chordal k (Word.one σ 0 ρ)).map Curve.rev) =
      chordal k (Word.one σ 0 ρ) := by
  sorry

end IGBlueprint.External.Zhan
