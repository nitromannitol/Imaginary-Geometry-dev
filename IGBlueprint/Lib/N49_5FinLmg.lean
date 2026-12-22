import IGBlueprint.Lib.CurveBorel

/-!
# Node 49.5: limits of random curves are measurable

This file imports no statement file, so that the topology of `Curve` is the one of the distance `fd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint

theorem lim_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → Ω → Curve} {a : Ω → Curve} (hc : ∀ n, AEMeasurable (c n) P)
    (h : ∀ᵐ g ∂P, Tendsto (fun n => (c n g).fd (a g)) atTop (𝓝 0)) : AEMeasurable a P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop hc ?_
  filter_upwards [h] with g hg
  exact tendsto_iff_dist_tendsto_zero.2 hg

end IGBlueprint.Lib.N49_5Fin
