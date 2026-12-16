import IGBlueprint.Derivatives

/-!
# External results: Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*

Source: P. Yu, arXiv 2211.04581v2, Theorem B, p. 2. Yu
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
open scoped ENNReal

namespace IGBlueprint.External.Yu

open IGBlueprint

/-- **Yu, Theorem B, case `κ ∈ (0, 4]`**, arXiv 2211.04581v2, p. 2 (Zhan's one-sided reversal).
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

/-! ### Proposition 2.1: two flow lines with weights

Source: P. Yu, arXiv 2211.04581v2, Proposition 2.1, p. 6, with the setting of Section 2.1, pp. 4-6
(`SLE_κ(ρ)` (2.1)-(2.2), conformal transport, and `SLẼ_κ(ρ; α)` in a domain bounded by two curves
as the product over its components), condition (1.1), p. 1, and Definition 1.1 with (1.2), p. 2.

Correspondence of objects with the package:
* Force points `x^{k,L} < … < x^{1,L} < x^{0,L} = 0^- < x^{0,R} = 0^+ < x^{1,R} < … < x^{ℓ,R}` and
  weights `ρ^{i,q}`: a word `w` whose left list holds `(x^{i,L}, ρ^{i,L})` (nonpositive positions,
  outwards) and right list `(x^{i,R}, ρ^{i,R})`. A pair at position `0` is the mark `0^∓`. If a side
  has no pair at `0`, Yu's `ρ^{0,q}` is `0`. Yu's strict order is `hw` together with `hsL`, `hsR`.
* The powers `α^{i,q}` for `i ≥ 1` are `αL x`, `αR x` at the position `x = x^{i,q}`. `α^{0,q} = 0`
  is built in: a pair at position `0` contributes the factor `1` (`yuFactor`).
* `|x^{i,q} · (ψ^{i,q}_η)'(x^{i,q})|` is `sideD η x` (`IGBlueprint.Derivatives`: the chart of the
  component of `H \ η` at `x`, normalized to send `x` to `±1`).
* `ρ̃ = (ρ + 2 + ρ^L ; −ρ − 2 + ρ^R)`: as in the caption of Figure 4, p. 7 ("η₂ is an
  `SLE_κ(ρ; −ρ − 2 + ρ^{0,R}, ρ^{1,R})` process"), the shift `±(ρ+2)` goes to the weight at `0^∓`.
  It is `tildeWord w ρ`, which adds a pair at position `0` on each side. Marks at one position
  merge (Section 2.1, p. 6: "they could be merged into a single force point of weight `ρ^{i,q} +
  ρ^{j,q}`").
* (1.1) for `κ < 4` reads `Σ_{i=0}^{j} ρ^{i,q} > −2` for every `j` and both sides, since
  `(−2) ∨ (κ/2 − 4) = −2`. Here `w.cum s r` is the sum of the weights at positions within `r` of `0`
  on side `s`, so the condition is `∀ s r, 0 ≤ r → −2 < w.cum s r`.
* `SLE_κ(ρ)` with force points `x` is `chordal k w` (curves modulo parametrization). `SLẼ_κ(ρ; α)` is
  `chordal k w` weighted by `yuFactor` on both sides (Definition 1.1, (1.2)).
* "An `SLẼ_κ(ρ; ρ̃^R; 0; α^R)` process `η₂` in the right part of `H \ η₁` with force points
  `(0^-; x^R)`": the unweighted part is `holderDraw k (tildeWord w ρ) .right ρ η₁` (`HolderLaw`:
  independent chordal laws in the right pockets of `η₁`, concatenated; the left bank of each pocket
  at constant cumulative `ρ`, the right bank reading `ρ̃^R`). The weight of `α^R` in each component
  (after its chart to `H`, as in Section 2.1) is `withinHolderD η₁ η₂ x`. Symmetrically on the left
  for the second bullet, with `holderDraw k w .left ρ η₂`.
* "First sampling `X` from `µ` and then `Y` from `ν_X`" (p. 6) is the measure `ν_x(dy) µ(dx)`. These
  are σ-finite weighted measures on pairs `(η₁, η₂)`. "The three laws agree" is stated as equality
  on every measurable rectangle `A × B` (`η₁ ∈ A`, `η₂ ∈ B`), in the style of `Given`.
-/

/-- Yu's one-sided factor `∏_{i ≥ 1} D(x^{i,q}) ^ α^{i,q}`, for a reading `D` of `|x ψ'(x)|`.
A pair at position `0` (`i = 0`, `α^{0,q} = 0`) contributes `1`. -/
def yuFactor (l : Marks) (α : ℝ → ℝ) (D : ℝ → ℝ) : ℝ :=
  ∏ i : Fin l.length, if (l.get i).1 = 0 then 1 else D (l.get i).1 ^ α (l.get i).1

/-- `ρ̃ = (ρ + 2 + ρ^L ; −ρ − 2 + ρ^R)`: the shift goes to the marks `0^∓`. -/
def tildeWord (w : Word) (ρ : ℝ) : Word := ⟨(0, ρ + 2) :: w.left, (0, -ρ - 2) :: w.right⟩

/-- First bullet: `η₁ ∼ SLẼ_κ(ρ; α)`, then `η₂ ∼ SLẼ_κ(ρ; ρ̃^R; 0; α^R)` in the right part of
`H \ η₁` with force points `(0^-; x^R)`. Value on `A × B`. -/
def firstWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ c in A, ENNReal.ofReal (yuFactor w.left αL (sideD c) * yuFactor w.right αR (sideD c)) *
    ∫⁻ y in B, ENNReal.ofReal (yuFactor w.right αR (withinHolderD c y))
      ∂(holderDraw k (tildeWord w ρ) .right ρ c) ∂(chordal k w)

/-- Second bullet: `η₂ ∼ SLẼ_κ(ρ̃; α)`, then `η₁ ∼ SLẼ_κ(ρ^L; ρ; α^L; 0)` in the left part of
`H \ η₂` with force points `(x^L; 0^+)`. Value on `A × B` (`η₁ ∈ A`, `η₂ ∈ B`). -/
def secondWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ y in B, ENNReal.ofReal (yuFactor (tildeWord w ρ).left αL (sideD y) *
      yuFactor (tildeWord w ρ).right αR (sideD y)) *
    ∫⁻ c in A, ENNReal.ofReal (yuFactor w.left αL (withinHolderD y c))
      ∂(holderDraw k w .left ρ y) ∂(chordal k (tildeWord w ρ))

/-- Third bullet: `η₁ ∼ SLE_κ(ρ)`, then `η₂ ∼ SLE_κ(ρ; ρ̃^R)` in the right part of `H \ η₁` with
force points `(0^-; x^R)`, the pair weighted by
`∏_{i ≥ 1} |x^{i,L} (ψ^{i,L}_{η₁})'(x^{i,L})|^{α^{i,L}} · ∏_{i ≥ 1} |x^{i,R} (ψ^{i,R}_{η₂})'(x^{i,R})|^{α^{i,R}}`.
Value on `A × B`. -/
def thirdWay (k ρ : ℝ) (w : Word) (αL αR : ℝ → ℝ) (A B : Set Curve) : ℝ≥0∞ :=
  ∫⁻ c in A, ∫⁻ y in B, ENNReal.ofReal (yuFactor w.left αL (sideD c) * yuFactor w.right αR (sideD y))
    ∂(holderDraw k (tildeWord w ρ) .right ρ c) ∂(chordal k w)

/-- **Yu, Proposition 2.1**, arXiv 2211.04581v2, p. 6 (setting: Section 2.1, pp. 4-6; (1.1), p. 1;
Definition 1.1, p. 2). "Let `κ ∈ (0, 4)`. Fix `x^{k,L} < … < x^{1,L} < x^{0,L} = 0^- < x^{0,R} = 0^+
< x^{1,R} < … < x^{ℓ,R}`, `ρ^{i,q} ∈ ℝ`, `α^{i,q} ∈ ℝ` for `q ∈ {L, R}` and `ρ > −2`. Let
`ρ̃ = (ρ + 2 + ρ^L ; −ρ − 2 + ρ^R)`. Suppose that `ρ, ρ̃` both satisfy (1.1). The following three
laws on pairs of curves `(η₁, η₂)` agree: …" (the three bullets are `firstWay`, `secondWay`,
`thirdWay`). See the section docstring for the correspondence of objects. -/
theorem prop_2_1 (k ρ : ℝ) (hk : flowing k) (w : Word) (hw : w.ordered)
    (hsL : w.left.Pairwise (fun a b => b.1 < a.1)) (hsR : w.right.Pairwise (fun a b => a.1 < b.1))
    (αL αR : ℝ → ℝ) (hρ : -2 < ρ)
    (h1 : ∀ s r, 0 ≤ r → -2 < w.cum s r) (h2 : ∀ s r, 0 ≤ r → -2 < (tildeWord w ρ).cum s r)
    (A B : Set Curve) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    firstWay k ρ w αL αR A B = thirdWay k ρ w αL αR A B ∧
      secondWay k ρ w αL αR A B = thirdWay k ρ w αL αR A B := by
  sorry

end IGBlueprint.External.Yu
