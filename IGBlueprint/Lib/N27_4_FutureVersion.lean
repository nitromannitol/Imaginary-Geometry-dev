import IGBlueprint.Lib.N27_4_CutRestart

/-! A measurable version of the curve after the cut (Node 27.4, card 195). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem future_version {k : ℝ} (hk : 0 < k) {s : Side} {b : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hl : ∀ᵐ p ∂coupled k (Word.one s 0 b), (t : ℝ≥0∞) < p.1.life)
    {P : Measure HField} {D : HField → Stage × HField}
    (hD : HasLawOn P D (coupled k (Word.one s 0 b))) :
    ∃ C : HField → Curve, Measurable C ∧ ∀ᵐ h ∂P, C h = (D h).1.liftedFuture t := by
  have h1 := (given_cut hk s b ht hl).2.1
  rw [← hD.2] at h1
  have h2 : AEMeasurable (fun h => (cutFuture k t (D h)).1) P :=
    measurable_fst.comp_aemeasurable (h1.comp_aemeasurable hD.1)
  exact ⟨h2.mk, h2.measurable_mk, h2.ae_eq_mk.symm⟩

end IGBlueprint.Lib.N27_4
