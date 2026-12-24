import IGBlueprint.Lib.N76_4Defs

/-!
Premises on the cone seam for node 76.5 (`TailAgreement`, printed-iv/N76-5-facts.lean.txt e98de4f52860).
NOT COMPILED YET. Neither premise is proved; `weld_rigid` gives neither.

Plan for `TailAgreement` (x, x' with the same beads past the loop of bead n₀):
1. Lengths past n₀ are `lam` times; the clocks of x' are `lam * c + κ` with one κ for both shores.
2. No pinch crosses the loop: seam pairs have both clocks below the overlap clock x₀ or both above.
3. α := the loop, then the seam from the pinch t₀; α' the same; h := id on the loop, clock matching
   on the seam. Glue the later bead discs and the far part of bead n₀ (`z ↦ z + yR - (Im z/π)(yL+yR)`
   in strip coordinates, half plane outside the unit half disc) as in `N76_4Rigid.glue`, on a compact set.
4. closure V = that compact set; V = its complement-of-loop part, open by the same compactness for the near side.
5. Conformal off the seam by the strip maps; `SeamLocRemovable` gives conformality on V.
6. Fields agree on the discs by `pullsField`; `SeamFieldRemovable` gives it across the seam.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

/-- Local conformal removability: a continuous injective map of an open set of the sphere which is
conformal off `K` is conformal on the whole set. -/
def SeamLocRemovable (K : Set Sph) : Prop :=
  ∀ O : Set Sph, IsOpen O → ∀ Φ : Sph → Sph, ContinuousOn Φ O → InjOn Φ O →
    (∀ z : ℂ, pt z ∈ O → pt z ∉ K → Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z) →
    ∀ z : ℂ, pt z ∈ O → Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z

/-- The local form contains the global one of `N76_4`. -/
theorem SeamLocRemovable.seamRemovable {K : Set Sph} (h : SeamLocRemovable K) :
    IGBlueprint.Lib.N76_4.SeamRemovable K := fun Φ hΦ z hz =>
  h univ isOpen_univ Φ Φ.continuous.continuousOn Φ.injective.injOn (fun w _ => hΦ w) z (mem_univ _) hz

/-- A pullback identity between two `H^{-1/8}` fields which holds off `K` holds across `K`. -/
def SeamFieldRemovable (K : Set Sph) : Prop :=
  ∀ (W : Window) (f : ℂ → ℂ) (g : ℂ → ℝ) (h : Fld W) (k : PlaneField),
    DifferentiableOn ℂ f (points W) → InjOn f (points W) → (∀ z ∈ points W, f z ≠ 0) →
    ContinuousOn g (points W) → NegSobolev (1/8) h →
    NegSobolev (1/8) (restrictField (win {z : ℂ | z ≠ 0}) k) →
    (∀ φ : Test W, (∀ z ∈ tsupport φ, pt z ∉ K) → ∃ ψ : PlaneTest, tsupport ψ ⊆ f '' points W ∧
      (∀ z ∈ points W, ψ (f z) * ‖deriv f z‖^2 = φ z) ∧ h φ = k ψ + ∫ z, g z * φ z) →
    PullAdd f g k h

/-- What is asked of the law of the cone seam. -/
def ConeSeamRemovable (γ W : ℝ) : Prop :=
  ∀ᵐ A ∂(zipperOrientedLaw γ W), SeamLocRemovable A.trace ∧ SeamFieldRemovable A.trace

end IGBlueprint.Lib.N76_5Tail
