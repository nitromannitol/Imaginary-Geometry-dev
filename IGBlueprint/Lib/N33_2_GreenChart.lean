import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N24_3DiskChart

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 10: a disk uniformization has a Greenian image. -/

namespace IGBlueprint.Lib.N33_2

open InteractingSLE SupercriticalConformalCovariance

theorem GreenChart (U : Window) (hu : scDomain U) :
    Greenian U := by
  obtain ⟨f, hf⟩ := hu
  have hF := N24_3.disk_uniformization_local hf
  have h0 : localCoord f 0 ∈ points U := hF.2.mapsTo (mem_ball_self one_pos)
  have hg := InteractingSLE.isConformalBijection_invFunOn
    (show IsOpen IGBlueprint.D from isOpen_ball) hF
  exact ⟨⟨_, h0⟩, ZBConformal.zbAdmissible_of_conf (U := U) (V := ⟨IGBlueprint.D, isOpen_ball⟩) hg
    (LQGMetric.zbAdmissible_of_isBounded isBounded_ball)⟩

end IGBlueprint.Lib.N33_2
