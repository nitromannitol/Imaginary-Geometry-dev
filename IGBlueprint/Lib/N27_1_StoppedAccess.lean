import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N27_1_HalfBounds
import IGBlueprint.Lib.N27_1_TwoAccess
import IGBlueprint.Lib.N27_1_CircleTrace
import IGBlueprint.Lib.N27_1_TipLC

/-! Node 27.1, card 64: access from one component at the stopped tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

/-- The deterministic accessibility package of the stopped tip. -/
def tipAccess (a : PlaneRay) : Prop :=
  let K := tipSet a
  let p := tipPoint a
  IsCompact K ∧ IsConnected K ∧ SphereRiemann.LocConn K ∧ K ⊆ IGBlueprint.H ∧
  p ∈ K ∧ dist p Complex.I = 1/2 ∧
  ∃ (q : ℂ) (d : ℝ) (U : Set Sph), q ∈ K ∧ q ≠ p ∧ 0 < q.im ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K) ∧ (seg q d 1).re ≠ 0 ∧
      IsComp (half \ pt '' cutSet K q d) U ∧ pt p ∈ closure U ∧ pt 0 ∈ closure U

theorem StoppedAccess {O : Window} {a : PlaneRay} (hs : a.stoppedAt O)
    (ha : a.admissibleTo (a.exitTime O)) (ho : ball (0 : ℂ) (1/2) ⊆ points O) :
    tipAccess a := by
  obtain ⟨hc, hcon, hI, hsub, hp, hd⟩ := CircleTrace hs ha ho
  refine ⟨hc, hcon, TipLC hs ha, fun z hz => ?_, hp, hd, TwoAccess hc hI hsub hp hd⟩
  have := (HalfBounds (hsub hz)).2.2.1
  show 0 < z.im
  linarith

end IGBlueprint.Lib.N27_1
