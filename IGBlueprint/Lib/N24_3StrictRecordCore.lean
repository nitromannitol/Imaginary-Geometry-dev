import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- Strict comparisons are read from deterministic plane prefixes.
This is sufficient on the usual-augmented radial experiments. -/
def StrictPlaneRecordStop {H : Type} [MeasurableSpace H]
    (P : Measure PlaneRay) (past : PlaneRay→ℝ→H) (τ : PlaneRay→ℝ) : Prop :=
  AEMeasurable τ P ∧ ∀ t : ℝ,Known P (observed (fun r=>past r t)) {r|τ r<t}

/-- Continuous earlier absolute cuts have a Borel reader on the full
path code, via the standard continuous repair. -/
def strictAbsoluteRead (q : ℝ) (e : PlaneRay) := (planeContinuous e).absolute q

theorem measurable_strictAbsoluteRead (q : ℝ) : Measurable (strictAbsoluteRead q) :=
  measurable_absolute_cont measurable_planeContinuous planeContinuous_cont measurable_const

theorem strictAbsoluteRead_eq {e : PlaneRay} (he : e∈planeCont) {q s : ℝ} (hq : q ≤ s) :
    strictAbsoluteRead q (e.absolute s)=e.absolute q := by
  have hc : e.absolute s∈planeCont := ⟨⟨he.1.1.comp (continuous_const.min continuous_id),
    he.1.2.comp (continuous_const.min continuous_id)⟩,he.2.comp (continuous_const.min continuous_id)⟩
  rw [strictAbsoluteRead,planeContinuous,if_pos hc,absolute_absolute,min_eq_right hq]

end IGBlueprint.Lib.N24_3
