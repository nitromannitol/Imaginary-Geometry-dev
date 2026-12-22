import IGBlueprint.S22
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1_ProperStage
import IGBlueprint.Lib.N25_6SeparatedCuts

/-! Node 27.1, piece 1.01: every exhaustion stage of the wall ray has a logarithm and separated rational times. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1

theorem separatedStage {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) :
    ∀ᵐ x ∂wallLaw k e, let b := x.1 i
      logStage (exhauster WallU i) b ∧
      ∀ s : ℚ, (s : ℝ) ≤ Ray.endTime WallU x.1 i → b.X s ∈ Ioo 0 fullTurn := by
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hv := ((exhausts_exhauster n22_1 hp hU).1 i).1
  have hl := hasLawOn_maximal n22_1 hp hU i
  have h2 : ∀ᵐ y ∂(wallLaw k e).map (fun x => (x.1 i, x.2)),
      logStage (exhauster WallU i) y.1 ∧
      ∀ s : ℚ, (s : ℝ) ≤ y.1.exitTime (exhauster WallU i) → y.1.X s ∈ Ioo 0 fullTurn := by
    rw [hl.2]
    exact (ProperStage hp hq hU hv).and (N25_6.proper_rational_separated _ hp hU hv)
  filter_upwards [ae_of_ae_map hl.1 h2] with x hx
  exact hx

end IGBlueprint.Lib.N27_1.Q025
