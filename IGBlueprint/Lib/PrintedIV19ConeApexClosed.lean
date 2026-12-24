import IGBlueprint.Lib.PrintedIV19ConeApex
import IGBlueprint.Lib.PrintedP4CoverHolds

/-!
# Theorem 1.9 of Imaginary Geometry IV with the cone point on the boundary

The covering of a boundary line by rays is proved (`coverShared_holds`), so
`theorem_1_9_apex_boundary_of` holds with no hypothesis on a covering.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.PrintedIV

/-- **Theorem 1.9 with the cone point `0` on the boundary.** The field `h - α arg` has step
data and no line crosses itself.  Two lines cross at most once, for two lines from the real line
when the angle gap is below `π`. -/
theorem theorem_1_9_apex_boundary (k α : ℝ) (hk : flowing k)
    (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) :
    let b' := coneSteps b α
    let h' := fun ω => coneField α (h ω)
    (b'.valid ∧ InteractingSLE.IsGFFWithBoundaryData P h' b'.value b'.changes ∧
      HasLawOn P h' b'.law) ∧
    (∀ (y θ φ : ℝ) (X Y : Ω → Curve), BoundaryLine k b' 0 θ P h' X →
      BoundaryLine k b' y φ P h' Y →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := boundaryPassage k φ (Y ω)
        ((0 < y → φ - θ < π) → (y < 0 → θ - φ < π) →
          (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1) ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) ∧
    (∀ (θ φ : ℝ) (z : ℂ) (X : Ω → Curve) (γ : Ω → Ray), BoundaryLine k b' 0 θ P h' X →
      RaySample (.proper hWin b'.mean) (.flow k 0 0) P z φ h' γ →
      ∀ᵐ ω ∂P,
        let A := boundaryPassage k θ (X ω)
        let B := Passage.ray hWin z (γ ω) k φ
        (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 ∧
          A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) :=
  theorem_1_9_apex_boundary_of k α hk coverShared_holds b hb P h hh

end IGBlueprint.PrintedIV
