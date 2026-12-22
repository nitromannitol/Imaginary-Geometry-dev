import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N27_1_StoppedAccess

/-! Node 27.1, card 85: the slit window at the first exit. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

def tipWindow (b : PlaneRay) : Window :=
  win (points (around hWin Complex.I) \ b.trace (b.exitTime tipBall))

theorem TipWindow {b : PlaneRay} (hb : tipAccess b) :
    points (tipWindow b) = {z : ℂ | z + Complex.I ∈ IGBlueprint.H \ tipSet b} := by
  have htr : b.trace (b.exitTime tipBall) = (fun z => z - Complex.I) '' tipSet b := by
    rw [tipSet, image_image]; simp
  have hcl : IsClosed (b.trace (b.exitTime tipBall)) := by
    rw [htr]; exact (hb.1.image (continuous_id.sub continuous_const)).isClosed
  have ho : IsOpen (points (around hWin Complex.I) \ b.trace (b.exitTime tipBall)) :=
    (around hWin Complex.I).2.sdiff hcl
  show interior (points (around hWin Complex.I) \ b.trace (b.exitTime tipBall)) = _
  rw [ho.interior_eq]
  ext z
  have hm : z ∈ points (around hWin Complex.I) ↔ z + Complex.I ∈ IGBlueprint.H := by
    rw [points_aroundI]; rfl
  have ht : z + Complex.I ∈ tipSet b ↔ z ∈ b.trace (b.exitTime tipBall) :=
    (add_left_injective Complex.I).mem_set_image
  show z ∈ points (around hWin Complex.I) ∧ z ∉ b.trace (b.exitTime tipBall) ↔
    z + Complex.I ∈ IGBlueprint.H ∧ z + Complex.I ∉ tipSet b
  rw [hm, ht]

end IGBlueprint.Lib.N27_1
