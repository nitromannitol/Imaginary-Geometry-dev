import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.CurveBorel

/-! 27.1: every level of the wall sample is continuous and admissible. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

abbrev WallU := around hWin Complex.I
abbrev WallSample := MaxPair WallU
abbrev WallRead := Fld WallU × (ℕ → Curve)
def wallCut (i : ℕ) (s : ℝ) (x : WallSample) := levelCut WallU s i x.1

theorem WallLevels (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) :
    ∀ᵐ x ∂wallLaw k e, ∀ i, let O := exhauster WallU i
      x.1 i ∈ N20_0.planeCont ∧ (x.1 i).stoppedAt O ∧ (x.1 i).admissibleTo ((x.1 i).exitTime O) := by

  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hex := exhausts_exhauster h22 hp hU
  refine ae_all_iff.2 fun i => ?_
  have hl := hasLawOn_maximal h22 hp hU i
  have hP := exitJoint_spec h22 hp hU (hex.1 i).1
  have h2 : ∀ᵐ y ∂(wallLaw k e).map (fun x => (x.1 i, x.2)),
      y.1.stoppedAt (exhauster WallU i) ∧
      y.1.admissibleTo (y.1.exitTime (exhauster WallU i)) := by
    rw [hl.2]
    exact hP.2.1.mono fun y hy => ⟨hy.1, hy.2.1⟩
  filter_upwards [ae_of_ae_map hl.1 h2] with x hx
  exact ⟨N22_1.continuous_stopped_plane hx.1 hx.2, hx.1, hx.2⟩

end IGBlueprint.Lib.N27_1
