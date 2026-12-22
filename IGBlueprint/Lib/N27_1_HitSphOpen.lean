import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_1_HitOpen

/-! 27.1: membership of a sphere point in a route window is open. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem HitSphOpen  :
    IsOpen {x : HitCode × Sph | x.2 ∈ pt '' points (hitObs x.1)} := by
  have hm : IsOpenMap (Prod.map (id : HitCode → HitCode) ((↑) : ℂ → Sph)) :=
    IsOpenMap.id.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap
  have e : {x : HitCode × Sph | x.2 ∈ pt '' points (hitObs x.1)} =
      Prod.map id ((↑) : ℂ → Sph) '' {x : HitCode × ℂ | x.2 ∈ points (hitObs x.1)} := by
    ext ⟨p, s⟩
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨(p, z), hz, rfl⟩
    · rintro ⟨⟨q, z⟩, hz, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨z, hz, rfl⟩
  rw [e]
  exact hm _ HitOpen

end IGBlueprint.Lib.N27_1
