import IGBlueprint.S29BanksData
import IGBlueprint.Lib.N23_1FrontierInduction
import IGBlueprint.Lib.N23_1DyadicFrontier

/-!
The definitions shared by the pieces of node 29.6: the window data of the rational restarts, the
periodic mesh of every rational restart up to a time, and the repeated times of the past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_6
open N23_1 N22_1

/-- Every rational restart has local window data, and its gap starts strictly inside the circle
at every rational time. -/
def Windows (e : PlaneRay) : Prop :=
  ∀ s : ℚ, let g : Angle := fun r => 2*π - e.X ((s : ℝ) + r)
    LocalWindowFull (e.inward s).W g ∧
      ∀ a : ℚ, 0 ≤ a → g ((a : ℝ).toNNReal) ∈ Ioo 0 (2*π)

/-- Every rational restart before `t` has a periodic frontier up to time `t`. -/
def Mesh (e : PlaneRay) (t : ℝ) : Prop :=
  ∀ s : ℚ, (s : ℝ) < t →
    PeriodicFrontier (e.inward s).W (fun r => 2*π - e.X ((s : ℝ) + r))
      (t - (s : ℝ)).toNNReal

/-- The times before `t` at which the path is at an already visited point. -/
def Repeats (e : PlaneRay) (t : ℝ) : Set ℝ :=
  {v | v < t ∧ ∃ u < v, e.η u = e.η v}

end IGBlueprint.Lib.N29_6
