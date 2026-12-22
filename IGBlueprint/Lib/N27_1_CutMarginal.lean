import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1_WallLevels

/-! 27.1: the level cut law from the exit joint law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

def cutAtLevel (i : ℕ) (s : ℝ) (b : PlaneRay) : ℝ × PlaneRay :=
  let t := min s (b.exitTime (exhauster WallU i))
  (t,b.absolute t)
def turnRecord (r : ℝ × PlaneRay) (j : ℤ) : ℝ × PlaneRay := (r.1,r.2.addIndex j)

theorem CutMarginal (h22 : H22) {k : ℝ} (hk : flowing k) (e : Side) (i : ℕ) (s : ℝ) :
    let J := exitJoint (Seed.flow k 0 0) (fun _ => e.sign * lam k) (exhauster WallU i) WallU
    let G := fun x : ExitPair WallU => cutAtLevel i s x.1
    AEMeasurable G J ∧ (wallLaw k e).map (wallCut i s) = J.map G := by

  intro J G
  have hp : (Seed.flow k 0 0).good := flow_good' hk
  have hU : properData WallU (fun _ => e.sign * lam k) := properData_aroundI _
  have hex := exhausts_exhauster h22 hp hU
  have hJ := exitJoint_spec h22 hp hU (hex.1 i).1
  have hc := N22_1.exit_continuous hJ
  have ht : AEMeasurable (fun x : ExitPair WallU => x.1.exitTime (exhauster WallU i)) J :=
    N22_1.aemeasurable_exitTime measurable_fst hc _
  have hm : AEMeasurable (fun x : ExitPair WallU => min s (x.1.exitTime (exhauster WallU i))) J :=
    aemeasurable_const.min ht
  have ha := N22_1.aemeasurable_absolute (R := fun x : ExitPair WallU => x.1) measurable_fst hc hm
  have hG : AEMeasurable G J := hm.prodMk ha
  refine ⟨hG, ?_⟩
  have hl := hasLawOn_maximal h22 hp hU i
  have e1 : J = (wallLaw k e).map (fun x => (x.1 i, x.2)) := hl.2.symm
  have hG' : AEMeasurable G ((wallLaw k e).map (fun x => (x.1 i, x.2))) := e1 ▸ hG
  rw [e1, AEMeasurable.map_map_of_aemeasurable hG' hl.1]
  rfl

end IGBlueprint.Lib.N27_1
