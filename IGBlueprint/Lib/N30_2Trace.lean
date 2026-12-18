import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N1_2Mark

/-!
# Traces of curves given by functions, and of mapped curves

Light restatements (same proofs) of `Lib.N5_2.trace_ofFun`, `Lib.N7_1C.trace_map` and
`Lib.N5_2P.continuous_translate`, whose files import modules above `S30Marked`. This file stays
below the survey modules, so the 30.x helper files can import it without a cycle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2Trace

open IGBlueprint IGBlueprint.Lib

theorem trace_ofFun {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    (Curve.ofFun f).trace = f '' unitInterval := by
  unfold Curve.ofFun
  rw [N4_7Dim.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, (N1_2.ofFun_spec hf u).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, N1_2.ofFun_spec hf ⟨u, hu⟩⟩

theorem trace_map (c : Curve) {f : Sph → Sph} (hf : Continuous f) :
    (c.map f).trace = f '' c.trace := by
  show (Curve.ofFun (f ∘ c.run)).trace = _
  rw [trace_ofFun (hf.comp_continuousOn (N1_2.continuousOn_run c)), image_comp]
  rfl

theorem continuous_translate (a : ℂ) : Continuous (translate a) :=
  (Homeomorph.addRight a).onePointCongr.continuous

end IGBlueprint.Lib.N30_2Trace
