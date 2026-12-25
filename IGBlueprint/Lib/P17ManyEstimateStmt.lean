import IGBlueprint.Lib.BoundaryPointStmt
import InteractingSLE.Frozen.Spec.IsOrderedForceWord

/-!
# The estimate with many force points

`hitBand x N`: the point `x < y` is swallowed while `y` is alive and, up to the swallowing time, the time and the driver
are at most `N` in size and every force point to the right of `y` stays at distance at least `1 / N` from the image of `y`.
The statement: its probability is at most `C (y - x) ^ a`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

/-- `x` is swallowed while `y` is alive, inside the band of size `N`. -/
def hitBand {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) {nR : ℕ} (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞)
    (xR : Fin nR → ℝ) (y x : ℝ) (N : ℕ) : Set Ω :=
  {ω | ω ∈ HitsBefore W ζ x y ∧ ∀ r : ℝ≥0, (r : ℝ≥0∞) < ζ ω →
    (∀ q : ℝ≥0, q < r → Alive (fun u : ℝ => W u.toNNReal ω) x q) →
    (r : ℝ) ≤ N ∧ |W r ω| ≤ N ∧ ∀ i, y < xR i → ∀ Z : ℝ → ℝ,
      IsPosSol (fun u : ℝ => W u.toNNReal ω) y r Z → (N : ℝ)⁻¹ ≤ VR i r ω - W r ω - Z r}

/-- The estimate, for a process whose path is good for every sample. -/
def ManyEstimateStmt : Prop :=
  ∀ (κ y : ℝ) {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ),
    0 < κ → 0 < y →
    -2 < (∑ i with xR i < y, ρR i) → κ / 2 - 4 < (∑ i with xR i ≤ y, ρR i) →
    IsOrderedForceWord xL xR →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞),
      IsFilteredBrownianReal 𝓕 B P → AdaptedBefore 𝓕 ζ W →
      (∀ i, AdaptedBefore 𝓕 ζ (VL i)) → (∀ i, AdaptedBefore 𝓕 ζ (VR i)) →
      (∀ ω, Continuous (B · ω) ∧ B 0 ω = 0 ∧
        IsIntegratedSLEPath κ xL xR ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω)
          (B · ω) (ζ ω)) →
      ∀ N : ℕ, ∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) y, (∀ i, xR i < y → xR i < x) →
        P (hitBand W VR ζ xR y x N) ≤ ENNReal.ofReal (C * (y - x) ^
          (exponent κ (∑ i with xR i < y, ρR i)
            ((∑ i with xR i ≤ y, ρR i) - (∑ i with xR i < y, ρR i))))

end IGBlueprint.Lib.BoundaryPoint.Many
