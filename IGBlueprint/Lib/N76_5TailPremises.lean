import IGBlueprint.S76WeldingData
import QuantumZipper.Proofs.Complex.JSCharts
import QuantumZipper.Proofs.Complex.JSTents

/-!
Premises on the cone seam for node 76.5 (`TailAgreement`, printed-iv/N76-5-facts.lean.txt e98de4f52860).
Neither premise is proved; `weld_rigid` gives neither.

Plan for `TailAgreement` (x, x' with the same beads past the loop of bead n₀):
1. Lengths past n₀ are `lam` times; the clocks of x' are `lam * c + κ` with one κ for both shores.
2. No pinch crosses the loop: seam pairs have both clocks below the overlap clock x₀ or both above.
3. α := the loop, then the seam from the pinch t₀; α' the same; h := id on the loop, clock matching
   on the seam. Glue the later bead discs and the far part of bead n₀ (`z ↦ z + yR - (Im z/π)(yL+yR)`
   in strip coordinates, half plane outside the unit half disc) as in `N76_4Rigid.glue`, on a compact set.
4. closure V = that compact set; V = its complement-of-loop part, open by the same compactness for the near side.
5. Conformal off the seam by the strip maps; `SeamShadow`, the local form of `removable_of_shadow` and Baire give conformality on V.
6. Fields agree on the discs by `pullsField`; `SeamFieldNull` gives it across the seam.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

/-- **Premise (S).** The plane set `E` is covered, away from `0`, by countably many compact sets
each of which has finitely many charts with finite shadow sums: the hypotheses of
`QuantumZipper.JS.removable_of_shadow`, piece by piece. -/
def SeamShadow (E : Set ℂ) : Prop :=
  ∃ K : ℕ → Set ℂ,
    (∀ n, IsCompact (K n) ∧ ∃ (N : ℕ) (R : ℝ) (F : Fin N → ℂ → ℂ),
      (∀ i, QuantumZipper.JS.IsChart (K n) R (F i)) ∧
      (∀ i, QuantumZipper.JS.shadowSum R (F i) < ⊤) ∧
      K n ⊆ ⋃ i, F i '' (((↑) : ℝ → ℂ) '' Icc (-R) R)) ∧
    E \ {0} ⊆ ⋃ n, K n

/-- **Premise (F).** A distribution of class `H^{-1/8}` carried by `E` is zero. -/
def SeamFieldNull (E : Set ℂ) : Prop :=
  ∀ (W : Window) (d : Fld W), NegSobolev (1/8) d →
    (∀ φ : Test W, Disjoint (tsupport φ) E → d φ = 0) → d = 0

/-- What is asked of the law of the cone seam. -/
def ConeSeamPremise (γ W : ℝ) : Prop :=
  ∀ᵐ A ∂(zipperOrientedLaw γ W), SeamShadow (pt ⁻¹' A.trace) ∧ SeamFieldNull (pt ⁻¹' A.trace)

end IGBlueprint.Lib.N76_5Tail
