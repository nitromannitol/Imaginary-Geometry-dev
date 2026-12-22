import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N27_4FinEarly
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 44.1: a random curve which misses almost every point has area zero

`nullStep`: **the step `NullStep`**, by Fubini. The set of pairs (point, curve) with the point on the curve is a Borel set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint

/-- **A random curve which misses almost every point of the half-plane has area zero there.** -/
theorem nullStep : NullStep := by
  intro Ω _ P _ c hc v h
  obtain ⟨d, hd, hcd⟩ := hc
  have hH : MeasurableSet H := (hWin.isOpen : IsOpen H).measurableSet
  have hS : MeasurableSet {q : Ω × ℂ | ¬ (q.2 ∈ H ∧ pt q.2 ∈ (d q.1).trace)} := by
    refine ((measurable_snd hH).inter ?_).compl
    exact ((PathMeasurable.measurable_pt.comp measurable_snd).prodMk (hd.comp measurable_fst)) N27_4Fin.measurableSet_mem_trace
  have h1 : ∀ᵐ u : ℂ, ∀ᵐ x ∂P, ¬ (u ∈ H ∧ pt u ∈ (d x).trace) := by
    filter_upwards [(measure_singleton v : (volume : Measure ℂ) {v} = 0) |> measure_eq_zero_iff_ae_notMem.1] with u hu
    by_cases h2 : u ∈ H
    · filter_upwards [h u h2 hu, hcd] with x h3 h4 h5
      exact h3 (by rw [h4]; exact h5.2)
    · exact ae_of_all _ fun x h3 => h2 h3.1
  filter_upwards [(Measure.ae_ae_comm (p := fun x u => ¬ (u ∈ H ∧ pt u ∈ (d x).trace)) hS).2 h1, hcd] with x h2 h3
  rw [h3]
  exact measure_eq_zero_iff_ae_notMem.2 h2

end IGBlueprint.Lib.N44_1Fin
