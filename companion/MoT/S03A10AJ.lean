import Mathlib

/-!
# A10a, part J: the mass of a moving ball is jointly measurable in the measure and the centre
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A10A

theorem ball_sup (μ : Measure ℂ) (w : ℂ) (ε : ℝ) : μ (Metric.ball w ε) =
    ⨆ (n : ℕ) (i : ℕ), if dist w (TopologicalSpace.denseSeq ℂ i) ≤ 1 / (2 * ((n : ℝ) + 1)) then
      μ (Metric.ball (TopologicalSpace.denseSeq ℂ i) (ε - 1 / (2 * ((n : ℝ) + 1)))) else 0 := by
  apply le_antisymm
  · have hmono : Monotone fun n : ℕ => Metric.ball w (ε - 1 / ((n : ℝ) + 1)) := fun a b hab => by
      refine Metric.ball_subset_ball (sub_le_sub_left ?_ _)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    have hU : Metric.ball w ε = ⋃ n : ℕ, Metric.ball w (ε - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_iUnion, Metric.mem_ball]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU, hmono.measure_iUnion]
    refine iSup_mono fun n => ?_
    have hp : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w hp
    refine le_iSup_of_le i ?_
    rw [ite_eq_left hi.le]
    refine measure_mono (Metric.ball_subset_ball' ?_)
    have e : 1 / ((n : ℝ) + 1) = 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by field_simp; norm_num
    linarith
  · refine iSup_le fun n => iSup_le fun i => ?_
    split_ifs with h
    · refine measure_mono (Metric.ball_subset_ball' ?_)
      rw [dist_comm]; linarith
    · exact zero_le

theorem meas_ball (ε : ℝ) : Measurable fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 ε) := by
  rw [show (fun p : Measure ℂ × ℂ => p.1 (Metric.ball p.2 ε)) = _ from funext fun p => ball_sup p.1 p.2 ε]
  refine Measurable.iSup fun n => Measurable.iSup fun i => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (measurable_snd.dist measurable_const) measurable_const
  · exact (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp measurable_fst

end MoT.S03A10A
