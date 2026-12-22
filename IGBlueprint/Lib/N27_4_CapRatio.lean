import IGBlueprint.Lib.N27_4_CoverDefs
import QuantumZipper.Proofs.Complex.KoebeCovering
import QuantumZipper.Proofs.Complex.KoebeDistortion

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary
open QuantumZipper.CA.Koebe

theorem capRatio_bounds : 0 < capRatio ∧ capRatio ≤ 1/2 := by
  refine ⟨lt_min (by norm_num) (div_pos (div_pos koebeCovConst_pos (by norm_num))
    (Real.rpow_pos_of_pos (by norm_num) _)), min_le_left _ _⟩

theorem cap_scale {ε : ℝ} (he : 0 < ε) {J : ℂ → ℂ}
    (hd : DifferentiableOn ℂ J (ball 0 (2*ε))) (hi : InjOn J (ball 0 (2*ε))) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧
      ball (J 0) (4*(q : ℝ)) ⊆ J '' ball 0 ε ∧
      MapsTo J (ball 0 (capRatio*ε)) (ball (J 0) ((q : ℝ)/4)) := by
  have hC : (0:ℝ) < koebeCovConst := koebeCovConst_pos
  have hA : (0:ℝ) < (1/2 : ℝ) ^ (-koebeDistExp) := Real.rpow_pos_of_pos (by norm_num) _
  have hcA : capRatio * (1/2 : ℝ) ^ (-koebeDistExp) ≤ koebeCovConst / 64 :=
    (le_div_iff₀ hA).mp (min_le_right _ _)
  have h0 : (0:ℂ) ∈ ball (0:ℂ) (2*ε) := mem_ball_self (by linarith)
  have hD : 0 < ‖deriv J 0‖ :=
    norm_pos_iff.2 (deriv_ne_zero_of_injOn isOpen_ball hd hi h0)
  have hCeD : 0 < koebeCovConst * ε * ‖deriv J 0‖ := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show koebeCovConst * ε * ‖deriv J 0‖ / 16 < koebeCovConst * ε * ‖deriv J 0‖ / 8 by linarith)
  have hsub : ball (0:ℂ) ε ⊆ ball 0 (2*ε) := ball_subset_ball (by linarith)
  have hd' := hd.mono hsub
  have hi' := hi.mono hsub
  have hq0 : 0 < (q : ℝ) := lt_trans (by positivity) hq1
  refine ⟨q, hq0, ?_, ?_⟩
  · refine (ball_subset_ball ?_).trans (ball_subset_image_koebe hd' hi')
    linarith
  · intro z hz
    have hzn : ‖z‖ < capRatio * ε := by simpa using mem_ball_zero_iff.1 hz
    have hz2 : ‖z‖ < ε/2 := by
      have := mul_le_mul_of_nonneg_right capRatio_bounds.2 he.le
      linarith
    have hzε : z ∈ ball (0:ℂ) ε := mem_ball_zero_iff.2 (by linarith)
    have hg := norm_sub_le_growth_global hd' hi' hzε
    rw [dist_zero_right] at hg
    have hs : ‖z‖ / ε ≤ 1/2 := (div_le_iff₀ he).2 (by linarith)
    have hp : (1 - ‖z‖ / ε) ^ (-koebeDistExp) ≤ (1/2 : ℝ) ^ (-koebeDistExp) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith)
        (neg_nonpos.2 koebeDistExp_pos.le)
    have h9 : ‖J z - J 0‖ ≤ capRatio * ε * (‖deriv J 0‖ * (1/2 : ℝ) ^ (-koebeDistExp)) := by
      refine hg.trans (mul_le_mul hzn.le (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) ?_
        (mul_nonneg capRatio_bounds.1.le he.le))
      exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have h10 : capRatio * ε * (‖deriv J 0‖ * (1/2 : ℝ) ^ (-koebeDistExp))
        ≤ koebeCovConst * ε * ‖deriv J 0‖ / 64 := by
      have := mul_le_mul_of_nonneg_right hcA (mul_nonneg he.le hD.le)
      nlinarith [this]
    rw [mem_ball, dist_eq_norm]
    linarith

end IGBlueprint.Lib.N27_4
