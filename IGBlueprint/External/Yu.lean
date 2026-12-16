import IGBlueprint.Derivatives

/-!
# External results: Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*

Source: P. Yu, arXiv 2211.04581 (the version in the reference folder), Theorem B, p. 2. Yu
attributes Theorem B to Zhan (Theorem 1.2 and Section 3.2 of [Zha22]).

Correspondence of objects with the package (`IGBlueprint.Chordal`, `IGBlueprint.Derivatives`):
* A right list `r : Marks` of pairs `(x, ρ)` with `0 ≤ x`, strictly increasing in `x`, is Yu's
  force points `0⁺ = x^{0,R} < x^{1,R} < … < x^{ℓ,R}` with weights `ρ^{i,R}`. A pair with `x = 0` is
  the mark `0⁺`. If `r` has no pair with `x = 0`, then Yu's `ρ^{0,R}` is `0`.
* Yu's chordal `SLE_κ(ρ^R)` law from `0` to `∞` in `ℍ`, read on curves modulo parametrization, is
  `chordal k ⟨[], r⟩`.
* `J(z) = −1/z` is `exchange`. The law of `R(J ∘ η)` (time reversal, then `J`) is
  `reverseLaw (chordal k ⟨[], r⟩)`, where `reverseLaw μ = μ.map changeEnds` and
  `changeEnds c = c.rev.map exchange`.
* Yu's new force points `x̂^{i,L} = J(x^{ℓ+1−i,R})` and weights `ρ̂^{i,L} = −ρ^{ℓ+1−i,R}`, for
  `0 ≤ i ≤ ℓ`, use `x^{ℓ+1,R} = +∞`, `ρ^{ℓ+1,R} = −Σ ρ^{i,R}` and `J(+∞) = 0⁻`. They are the left
  list `Word.checkSide ⟨[], r⟩ .right`, which is `(0, total)` followed by `(−1/x, −ρ)` for the
  pairs with `x ≠ 0`, in reversed order. There are no right force points:
  `⟨Word.checkSide ⟨[], r⟩ .right, []⟩`.
* Yu's Radon–Nikodym factor `∏_{i ≥ 1} |x̂^{i,L} (ψ^{i,L}_η)'(x̂^{i,L})|^{α̂^{i,L}}` (Definition 1.1, (1.2),
  p. 2) has `α̂^{i,L} = ρ̂^{i,L}(κ−4)/(2κ)`. Here `ψ^{i,L}_η` is the conformal map of the component of
  `ℍ \ η` containing `x̂^{i,L}`, sending its first point, `x̂^{i,L}` and its last point to
  `0, −1, ∞`. This factor is `sideTilt k r`. Each pair `(x, ρ)` of `r` with `x ≠ 0` contributes
  `sideD c (−1/x) ^ reversalExponent k (−ρ)`, with `reversalExponent k b = (k−4)/(2k) * b`.
  `sideD c y` is `|y ψ'(y)|` for the chart of the component of `c` at `y` normalized to send `y`
  to `−1` (`IGBlueprint.Derivatives`).
* "The law is `(1/Z) SLẼ_κ(ρ̂^L; α̂^L)` for some `Z ∈ (0, ∞)`" is `IsTilt`: the factor is
  integrable and nonnegative with positive integral `Z`, and the law is the normalized weighted
  measure.

Leo's library has no reversal theorem for `SLE_κ(ρ)` (searched: reversal, reversibility, Yu,
2211.04581).
-/

noncomputable section

open MeasureTheory

namespace IGBlueprint.External.Yu

open IGBlueprint

/-- **Yu, Theorem B, case `κ ∈ (0, 4]`**, arXiv 2211.04581, p. 2 (Zhan's one-sided reversal).
"Let `ℓ ≥ 0`. Fix `ρ^{0,R}, …, ρ^{ℓ,R} ∈ ℝ` such that … `min_{0≤j≤ℓ} Σ_{i=0}^{j} ρ^{i,R} > −2` if
`κ ∈ (0, 4]` … Let `η` be a chordal `SLE_κ(ρ^R)` curve in `ℍ` from `0` to `∞` with force points
`0⁺ = x^{0,R} < x^{1,R} < … < x^{ℓ,R}`. … Then up to reparametrization, the law of `R(J ∘ η)` is
equal to `(1/Z) SLẼ_κ(ρ̂^L; α̂^L)` with force points `x̂^L` for some normalizing constant
`Z ∈ (0, ∞)`."
* Hypotheses: `0 ≤ x` and strictly increasing positions are Yu's ordering of the force points.
  `−2 < cum .right s` for all `s ≥ 0` is Yu's condition on the partial sums, since `cum` at `s`
  is the sum of the weights at positions `≤ s`.
* Omitted: the case `κ ∈ (4, 8)`, with partial sums `≥ κ/2 − 2`.
* See the module docstring for the correspondence of objects. -/
theorem one_sided_reversal (k : ℝ) (hk : 0 < k) (hk4 : k ≤ 4) (r : Marks)
    (hpos : ∀ m ∈ r, 0 ≤ m.1) (hsort : r.Pairwise (fun a b => a.1 < b.1))
    (hcum : ∀ s : ℝ, 0 ≤ s → -2 < (⟨[], r⟩ : Word).cum .right s) :
    IsTilt (reverseLaw (chordal k ⟨[], r⟩))
      (chordal k ⟨(⟨[], r⟩ : Word).checkSide .right, []⟩) (sideTilt k r) := by
  sorry

end IGBlueprint.External.Yu
