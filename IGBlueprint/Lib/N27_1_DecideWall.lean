import IGBlueprint.Lib.N27_1_WallRoom
import IGBlueprint.Lib.N27_1_WallLimit
import IGBlueprint.Lib.N27_1_WallIndex
import IGBlueprint.Lib.N27_1WallGap

/-! Node 27.1, piece 5i: the Borel decision agrees with the wall event on typical samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N29_1

namespace Items
namespace WallReadout
variable {k d : ℝ} {e : Side} {R : Reader} {A : Ang} {x : WallSample}

-- 5i
theorem decideWall (hk : flowing k) (ht : typical k e d x)
    (hr : correct WallU R) (ha : angles WallU A) :
    decision R A e d x.1 ↔ x ∈ wallSet k e (Ioo (-d) d) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ht.2.2.2 _ h3 h4 ((wallRoom hk ht hr).1 h1) ((wallLimit hk ht hr).1 h2).2
      ((wallIndex hk ht hr ha h2 _).1 h5)
  · intro h
    obtain ⟨hrange, -, y, hy, hy2, -, hgap⟩ := h
    have hidx := (ray_wallGap_iff hk hWin Complex.I x.1 y e).1 hgap
    obtain ⟨h2, hxr⟩ := (wallLimit hk ht hr).2 y hidx.1
    subst hxr
    exact ⟨(wallRoom hk ht hr).2 hrange, h2, hy, hy2, (wallIndex hk ht hr ha h2 _).2 hidx⟩

end WallReadout
end Items
end IGBlueprint.Lib.N27_1.Q025
