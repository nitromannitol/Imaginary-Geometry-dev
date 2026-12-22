import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N27_1_TubeOpen

/-! 27.1: a confined landing from a window tube is direct. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def landsIn (obs : Window) (J : Set ℝ) (c : Curve) : Prop :=
  ∃ t ∈ Ioc (0 : ℝ) 1, c.run t ∈ realPt '' J ∧ c.run '' Ioo 0 t ⊆ pt '' points obs

theorem DirectInside {obs : Window} {J : Set ℝ} {c : Curve} {d : Prop} (hd : d)
    (hc : ConfinedLanding c J (tubeOf obs) univ d) :
    landsIn obs J c := by
  obtain ⟨t, ht, hJ, hT, -, hdir⟩ := hc
  refine ⟨t, ht, hJ, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (TubeOpen obs).2 ⟨hT ⟨a, Ioo_subset_Icc_self ha, rfl⟩, hdir hd ⟨a, ha, rfl⟩⟩

end IGBlueprint.Lib.N27_1
