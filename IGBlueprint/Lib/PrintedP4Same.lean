import IGBlueprint.Lib.N28_2ContactSplice
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Equal heights of two passages on a common arc

A boundary value of a field is unique.  So two passages which run along one arc and both have
the flow line heights of the field there have the same height on it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- Two passages with flow line heights at one corresponding time of a common arc have the same
height all along the arc. -/
theorem heights_of_two_banked (k : ℝ) (h : HField) (a b : Passage) (s u t w : ℝ) (σ : ℝ → ℝ)
    (pa : ∀ q ∈ Icc s u, a.localArc q) (pb : ∀ q ∈ Icc t w, b.localArc q)
    (hc : IGBlueprint.Lib.N27_3.Corr a b s u t w σ)
    (r : ℝ) (hr : r ∈ Ioo s u) (hH : a.pos r ∈ H) (hA : Banked k h a r) (hB : Banked k h b (σ r)) :
    ∀ x ∈ Icc s u, ∀ y ∈ Icc s u, x < y →
      a.offset + chi k * a.arg x y = b.offset + chi k * b.arg (σ x) (σ y) := by sorry

end IGBlueprint.PrintedIV
