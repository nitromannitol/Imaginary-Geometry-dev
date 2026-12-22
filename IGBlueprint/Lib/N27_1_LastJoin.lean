import IGBlueprint.Lib.N59_2ParametricArc
import IGBlueprint.Lib.N59_2SimpleJoin
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4ActualCorridor

/-! 27.1: the last visit of the second curve to the first one. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N59_2

theorem LastJoin {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hj : a.finish = b.start)
    (he : b.finish ∉ a.trace) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, a.run t = b.run u ∧
      a.trace ∩ (b.run '' Icc u 1) = {a.run t} := by

  have hcl : IsClosed a.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed
  have hk : IsCompact (Icc (0 : ℝ) 1 ∩ b.run ⁻¹' a.trace) :=
    isCompact_Icc.inter_right (hcl.preimage (N17_2Window.continuous_run b))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ b.run ⁻¹' a.trace := by
    refine ⟨left_mem_Icc.2 zero_le_one, ?_⟩
    show b.run 0 ∈ a.trace
    have e : a.run 1 = b.run 0 := hj
    exact e ▸ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  obtain ⟨u, hu, hmax⟩ := hk.exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have hu1 : u < 1 := by
    rcases hu.1.2.eq_or_lt with h | h
    · exfalso
      apply he
      show b.run 1 ∈ a.trace
      rw [← h]
      exact hu.2
    · exact h
  have hmem : b.run u ∈ a.trace := hu.2
  obtain ⟨t, ht, htu⟩ := hmem
  refine ⟨u, ⟨hu.1.1, hu1⟩, t, ht, htu, Subset.antisymm ?_ ?_⟩
  · rintro q ⟨hqa, v, hv, rfl⟩
    have hvK : v ∈ Icc (0 : ℝ) 1 ∩ b.run ⁻¹' a.trace := ⟨⟨hu.1.1.trans hv.1, hv.2⟩, hqa⟩
    have hvu : v ≤ u := hmax hvK
    rw [mem_singleton_iff, le_antisymm hvu hv.1, htu]
  · rintro q rfl
    exact ⟨⟨t, ht, rfl⟩, u, ⟨le_rfl, hu.1.2⟩, htu.symm⟩

end IGBlueprint.Lib.N27_1
