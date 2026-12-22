import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.PlaneIndex
import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import IGBlueprint.Lib.N27_1_CutPlateau
import IGBlueprint.Lib.N27_1_BothTilts

/-! 27.1: a full exit event survives one full turn either way. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem ExitTurns {p : Seed} {U V O : Window} {m : ℂ → ℝ} (hp : p.good) (hu : properData U m)
    (hv : exitWindow V U) (ho : exitWindow O U) (hvo : insideCompactly V O)
    (hun : N26_1.ExitUniquePremise p U m)
    {P : PlaneRay → Prop} (h : ∀ᵐ x ∂exitJoint p m V U, P x.1) :
    ∀ᵐ x ∂exitJoint p m V U, P (x.1.addIndex (-1)) ∧ P (x.1.addIndex 1) := by

  obtain ⟨g, hg, -⟩ := CutPlateau (U := U) ho.2.2.1 ho.2.2.2
  have ht := N26_1.shift_tilt_eq hp hu hv hvo hg hun
  exact BothTilts (μ := exitJoint p m V U) (N26_1.shiftEquiv p U g)
    (d := fun x => ENNReal.ofReal (N26_1.plateDensity m g p.r x.2))
    ((N26_1.measurable_plateDensity m g p.r).comp measurable_snd).ennreal_ofReal
    (fun x => ENNReal.ofReal_pos.2 (N26_1.plateDensity_pos m g p.r x.2))
    ht (P := fun x => P x.1) h

end IGBlueprint.Lib.N27_1
