import IGBlueprint.Lib.N14_1Truncation
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.N1_1Prefix

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- Summing the comparison over the longer labels gives domination on their union.
The finiteness factor is the number of reference short-label restrictions. -/
theorem map_restrict_label_union_le {α β ι : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype ι] {μ ν : Measure α} {E F : ι → Set α} {R : α → β} (hR : Measurable R)
    {K : ℝ≥0∞}
    (hcomp : ∀ i, (μ.restrict (E i)).map R ≤ K • (ν.restrict (F i)).map R) :
    (μ.restrict (⋃ i, E i)).map R ≤ ((Fintype.card ι : ℝ≥0∞) * K) • ν.map R := by
  refine Measure.le_iff.2 fun A hA => ?_
  calc
    (μ.restrict (⋃ i, E i)).map R A ≤ (Measure.sum fun i => μ.restrict (E i)).map R A :=
      Measure.map_mono Measure.restrict_iUnion_le hR A
    _ = ∑ i, (μ.restrict (E i)).map R A := by
      rw [Measure.map_sum hR.aemeasurable, Measure.sum_apply _ hA, tsum_fintype]
    _ ≤ ∑ _ : ι, (K • ν.map R) A := by
      refine Finset.sum_le_sum fun i _ => (hcomp i A).trans ?_
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' le_rfl (Measure.map_mono Measure.restrict_le_self hR A)
    _ = (((Fintype.card ι : ℝ≥0∞) * K) • ν.map R) A := by
      simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- Postcomposing an ordered record comparison with the common reconstruction of its curve
preserves the same bound. -/
theorem map_record_comparison {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ ν : Measure α} {read : α → β} {draw : β → γ}
    (hread : Measurable read) (hdraw : Measurable draw) {K : ℝ≥0∞} {E F : Set α}
    (hcomp : (μ.restrict E).map read ≤ K • (ν.restrict F).map read) :
    (μ.restrict E).map (draw ∘ read) ≤ K • (ν.restrict F).map (draw ∘ read) := by
  rw [← Measure.map_map hdraw hread, ← Measure.map_map hdraw hread, ← Measure.map_smul K hdraw.aemeasurable]
  exact Measure.map_mono hcomp hdraw

/-- Omitting initial and terminal pieces whose cut times tend to the endpoints gives
convergence in the directed Fréchet metric. -/
theorem tendsto_part_full (c : Curve) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 1)) :
    Tendsto (fun n => c.part (a n) (b n)) atTop (𝓝 c) := by
  have hc := CurveBorel.continuous_ofRaw.comp CurveMeas.continuous_partOf
  have ht := (hc.tendsto (c.rep, (0 : ℝ), (1 : ℝ))).comp
    (tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb))
  change Tendsto (fun n => Curve.ofRaw (CurveMeas.partOf c.rep (a n) (b n))) atTop
    (𝓝 (Curve.ofRaw (CurveMeas.partOf c.rep 0 1))) at ht
  simpa only [← CurveMeas.part_eq_partOf, N1_1.part_zero_one] using ht

end IGBlueprint.Lib.N14_1
