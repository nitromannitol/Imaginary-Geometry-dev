import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1_ExitTurns

/-! 27.1: a full exit event survives every integer turn. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem AllTurns {p : Seed} {U V O : Window} {m : ℂ → ℝ} (hp : p.good) (hu : properData U m)
    (hv : exitWindow V U) (ho : exitWindow O U) (hvo : insideCompactly V O)
    (hun : N26_1.ExitUniquePremise p U m)
    {P : PlaneRay → Prop} (h : ∀ᵐ x ∂exitJoint p m V U, P x.1) :
    ∀ᵐ x ∂exitJoint p m V U, ∀ j : ℤ, P (x.1.addIndex j) := by

  refine ae_all_iff.2 fun j => ?_
  refine Int.induction_on j ?_ (fun i ih => ?_) (fun i ih => ?_)
  · refine h.mono fun x hx => ?_
    have e0 : x.1.addIndex 0 = x.1 := by
      rcases x.1 with ⟨u, X, η⟩
      simp [PlaneRay.addIndex]
    rwa [e0]
  · filter_upwards [ExitTurns hp hu hv ho hvo hun (P := fun b => P (b.addIndex i)) ih] with x hx
    have h2 := hx.2
    rwa [PlaneTurn.addIndex_addIndex, add_comm] at h2
  · filter_upwards [ExitTurns hp hu hv ho hvo hun (P := fun b => P (b.addIndex (-i))) ih] with x hx
    have h1 := hx.1
    rwa [PlaneTurn.addIndex_addIndex, show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by ring] at h1

end IGBlueprint.Lib.N27_1
