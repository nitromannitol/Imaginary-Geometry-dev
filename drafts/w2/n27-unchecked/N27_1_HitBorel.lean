import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_1_FirstHitUnique

/-! 27.1: landing through a route window is Borel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem HitBorel  :
    MeasurableSet {x : HitCode × Curve | landsIn (hitObs x.1) (hitJ x.1) x.2} := by
  have h0 : MeasurableSet (Prod.fst '' hitGraph) :=
    FirstHitSet.image_of_measurable_injOn measurable_fst FirstHitUnique
  let cc : Curve → C(ℝ, Sph) := fun c => ⟨c.run, N17_2Window.continuous_run c⟩
  have hcc : Measurable cc :=
    ContinuousMap.measurable_iff_eval.2 fun t => N1_1.measurable_run t
  have hm : Measurable (fun x : HitCode × Curve => (x.1, cc x.2)) :=
    measurable_fst.prodMk (hcc.comp measurable_snd)
  have e : {x : HitCode × Curve | landsIn (hitObs x.1) (hitJ x.1) x.2} =
      (fun x : HitCode × Curve => (x.1, cc x.2)) ⁻¹' (Prod.fst '' hitGraph) := by
    ext ⟨p, c⟩
    constructor
    · rintro ⟨t, ht, ⟨x, hx, hxe⟩, hs⟩
      exact ⟨((p, cc c), t, x), ⟨ht, hx, hxe.symm, hs⟩, rfl⟩
    · rintro ⟨⟨q, t, x⟩, ⟨h1, h2, h3, h4⟩, h⟩
      change q = (p, cc c) at h
      subst h
      exact ⟨t, h1, ⟨x, h2, h3.symm⟩, h4⟩
  rw [e]
  exact h0.preimage hm

end IGBlueprint.Lib.N27_1
