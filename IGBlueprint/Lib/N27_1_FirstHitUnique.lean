import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_1_FirstHitSet

/-! 27.1: a code and a path have at most one first landing. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem FirstHitUnique  :
    InjOn Prod.fst hitGraph := by
  have key : ∀ (p : HitCode) (c : C(ℝ, Sph)) (t x s y : ℝ),
      ((p, c), t, x) ∈ hitGraph → ((p, c), s, y) ∈ hitGraph → s ≤ t := by
    rintro p c t x s y ⟨h1, -, h3, -⟩ ⟨-, -, -, h8⟩
    by_contra h
    have hm : c t ∈ pt '' points (hitObs p) := h8 ⟨t, ⟨h1.1, not_le.1 h⟩, rfl⟩
    obtain ⟨z, hz, e⟩ := hm
    rw [show points (hitObs p) = routeTube p.2.1 p.2.2 ∩ IGBlueprint.H
      from (TubePoints _ _).1] at hz
    have e2 : z = (x : ℂ) := OnePoint.coe_injective (e.trans h3)
    have h9 : 0 < (x : ℂ).im := e2 ▸ hz.2
    simp at h9
  rintro ⟨⟨p, c⟩, t, x⟩ ha ⟨⟨q, d⟩, s, y⟩ hb e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have hts : t = s := le_antisymm (key p c s y t x hb ha) (key p c t x s y ha hb)
  subst hts
  have hxy : x = y := Complex.ofReal_injective
    (OnePoint.coe_injective (ha.2.2.1.symm.trans hb.2.2.1))
  subst hxy
  rfl

end IGBlueprint.Lib.N27_1
