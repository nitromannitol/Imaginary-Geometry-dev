import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable

/-! 27.1: membership in a route window is open in the code and the point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

abbrev HitCode := ℝ × C(ℝ, ℂ) × ℝ
abbrev hitObs (p : HitCode) := routeObs p.2.1 p.2.2
abbrev hitJ (p : HitCode) := Ioo (p.1 - p.2.2) (p.1 + p.2.2)

theorem HitOpen  :
    IsOpen {x : HitCode × ℂ | x.2 ∈ points (hitObs x.1)} := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have e : {x : HitCode × ℂ | x.2 ∈ points (hitObs x.1)} =
      (Prod.snd ⁻¹' IGBlueprint.H) ∩
        ⋃ u : Icc (0 : ℝ) 1, {x : HitCode × ℂ | dist x.2 (x.1.2.1 (u : ℝ)) < x.1.2.2} := by
    ext x
    rw [mem_setOf_eq, show points (hitObs x.1) = routeTube x.1.2.1 x.1.2.2 ∩ IGBlueprint.H
      from (TubePoints _ _).1]
    simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_setOf_eq, routeTube,
      mem_thickening_iff, routeTrace]
    constructor
    · rintro ⟨⟨_, ⟨u, hu, rfl⟩, h⟩, hz⟩; exact ⟨hz, ⟨u, hu⟩, h⟩
    · rintro ⟨hz, u, h⟩; exact ⟨⟨_, ⟨u, u.2, rfl⟩, h⟩, hz⟩
  rw [e]
  refine (hH.preimage continuous_snd).inter (isOpen_iUnion fun u => isOpen_lt ?_ (by fun_prop))
  exact continuous_snd.dist ((continuous_eval_const (u : ℝ)).comp
    (show Continuous (fun x : HitCode × ℂ => x.1.2.1) by fun_prop))

end IGBlueprint.Lib.N27_1
