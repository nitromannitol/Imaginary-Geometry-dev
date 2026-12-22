import IGBlueprint.Lib.N27_1_WallLevels
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N25_6MaxFiberCode
import IGBlueprint.Lib.N25_6ConditionalReadEq
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.CurveBorel

/-! 27.1: the field marginal of the kernel is grounded at the cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

def wallGround (k : ℝ) (e : Side) (r : ℝ × PlaneRay) (μ : Measure (Fld WallU)) : Prop :=
  let V := cutResidual WallU r
  ∃ M : Fld WallU, r.2.grounded (Seed.flow k 0 0) (fun _ => e.sign * lam k) r.1 M ∧
    points V = points WallU \ r.2.trace r.1 ∧
    ∀ g : ℂ → ℝ, Harmonic (points V) g → Represents M (points V) g →
      μ.map (restrictField V) = gffLaw V g

theorem FullGround (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side)
    {i : ℕ} {s : ℝ} {F : WallSample → ℝ × PlaneRay}
    (hF : Measurable F) (he : F =ᵐ[wallLaw k e] wallCut i s)
    {Q : Kernel (ℝ × PlaneRay) WallSample} [IsMarkovKernel Q] (hQ : Given (wallLaw k e) (wallCut i s) id Q) :
    ∀ᵐ r ∂(wallLaw k e).map F, wallGround k e r ((Q r).map Prod.snd) := by

  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have : IsProbabilityMeasure (wallLaw k e) := isProb_maximal h22 hp hU
  have hMax := maximal_spec h22 hp hU
  have hex := exhausts_exhauster h22 hp hU
  have hPres := exitJoint_spec h22 hp hU (hex.1 i).1
  have e1 : (wallLaw k e).map F = (wallLaw k e).map (wallCut i s) := Measure.map_congr he
  rw [e1]
  exact maximal_cut_grounded hU hMax i s hPres hQ

end IGBlueprint.Lib.N27_1
