import IGBlueprint.Lib.PrintedP4Same
import IGBlueprint.Lib.PrintedP4LineBanked
import IGBlueprint.Lib.PrintedP4Still
import IGBlueprint.Lib.PrintedP4Ray

/-!
# An interior ray and a boundary line measure the same height on a shared stretch

From the equal heights of two passages, the heights of the boundary line, and the heights of the
ray on a shared stretch.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- Where an interior ray and a boundary line of the same field trace one arc of the half-plane,
they have the same height on it. -/
theorem cover_heights {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k x θ φ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (X : Ω → Curve) (hX : BoundaryLine k b x φ P h X) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      let B := boundaryPassage k φ (X ω)
      ∀ s u t v : ℝ, s < u → t < v → Icc s u ⊆ A.I → Icc t v ⊆ B.I →
        (∀ r ∈ Icc t v, B.pos r ∈ H) → A.piece s u = B.piece t v → A.agreesOn B k s u t v := by sorry

end IGBlueprint.PrintedIV
