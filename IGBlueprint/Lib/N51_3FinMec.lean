import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 51.3: the beginning of a curve up to a time is measurable in both
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable IGBlueprint.Lib.N4_3Rep

variable {α : Type*} [MeasurableSpace α] {f : α → Curve} {s : α → ℝ}

/-- The beginning up to a measurable time. -/
theorem meas_part (hf : Measurable f) (hs : Measurable s) : Measurable fun a => (f a).part 0 (s a) := by
  have e : (fun a => (f a).part 0 (s a)) = (Curve.ofRaw ∘ N37_3.cutRaw) ∘ fun a => ((f a).rep, s a) := funext fun a => N1_1.part_eq_cutRaw _ _
  rw [e]
  exact (continuous_ofRaw.comp N37_3.continuous_cutRaw).measurable.comp ((measurable_rep.comp hf).prodMk hs)

end IGBlueprint.Lib.N51_3Fin
