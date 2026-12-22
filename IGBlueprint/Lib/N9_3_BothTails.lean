import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_TailSubset

/-! Card 9.3/08: both tails from one approach estimate. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem BothTails (k : ℝ) (hk : ordinary k) (n : ℕ) (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (he : 0 < ε) {q C a : ℝ} (hq : q ∈ Ioo (0 : ℝ) (1/4)) (hsmall : C * q^a < ε) (h : ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        μ.real (N9_2.approaches x (q^3)) ≤ C * q^a) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ p : Profile, p.valid → p.one = none → p.bounded n B →
      ∀ μ, p.stationary k μ → ∀ x : ℝ, x ≠ 0 →
        (∀ r ∈ Ioo 0 δ, μ.real (N9_2.approaches x r) < ε) ∧
        μ.real {c | M < sideD c x} < ε := by
  have hδ : 0 < q ^ 3 := pow_pos hq.1 3
  have hδ1 : q ^ 3 < 1 := pow_lt_one₀ hq.1.le (hq.2.trans (by norm_num)) (by norm_num)
  refine ⟨q ^ 3, 48 / q ^ 3, hδ, div_pos (by norm_num) hδ, ?_⟩
  intro p hv hone hbd μ hst x hx
  have hbound : μ.real (N9_2.approaches x (q ^ 3)) < ε :=
    (h p hv hone hbd μ hst x hx).trans_lt hsmall
  obtain ⟨J, hstep, hnew⟩ := hst
  obtain ⟨hJ, hold, hmid, hgiven, -⟩ := hstep
  have hμ : IsProbabilityMeasure μ := by
    rw [← hold]
    haveI := hJ
    exact (Measure.isProbabilityMeasure_map_iff hgiven.1).2 inferInstance
  have hfin : μ (N9_2.approaches x (q ^ 3)) ≠ ⊤ := measure_ne_top _ _
  refine ⟨fun r hr => lt_of_le_of_lt ?_ hbound, lt_of_le_of_lt ?_ hbound⟩
  · refine ENNReal.toReal_mono hfin (measure_mono fun c hc => ?_)
    obtain ⟨z, hz1, hz2⟩ := hc
    exact ⟨z, hz1, Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hr.2.le (abs_nonneg x)) hz2⟩
  · exact TailSubset hone hmid hx ⟨hδ, hδ1⟩

end IGBlueprint.Lib.N9_3
