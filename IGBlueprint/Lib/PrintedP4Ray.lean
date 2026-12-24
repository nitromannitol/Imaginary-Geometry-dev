import IGBlueprint.Boundary
import IGBlueprint.GateLines
import IGBlueprint.RayFamilies
import IGBlueprint.Traversals
import IGBlueprint.QuotientField
import IGBlueprint.Lib.N27_3_Extend
import IGBlueprint.Lib.N62_8FinDefs

/-!
# The height of an interior ray on a stretch shared with a boundary line

The statement is for any passage which has the flow line heights of the field on the stretch.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- On a stretch which the ray shares with a passage that has flow line heights, the two
heights are equal at pairs of nearby times.  The argument of a passage is only known to be
continuous for nearby times. -/
theorem ray_height_of_banked_stretch {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      ∀ (c : Passage) (s u t w : ℝ) (σ : ℝ → ℝ), s < u → (∀ q ∈ Icc s u, A.localArc q) →
        (∀ q ∈ Icc t w, c.localArc q) → IGBlueprint.Lib.N27_3.Corr A c s u t w σ →
        (∀ r ∈ Icc s u, A.pos r ∈ H) → (∀ r ∈ Icc t w, Banked k (h ω) c r) →
        ∃ d > 0, ∀ x ∈ Icc s u, ∀ y ∈ Icc s u, x < y → y < x + d →
          A.offset + chi k * A.arg x y = c.offset + chi k * c.arg (σ x) (σ y) := by sorry

end IGBlueprint.PrintedIV
