import IGBlueprint.Lib.N27_4_CapRatio
import IGBlueprint.Lib.N27_4_CapInverse

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary
open QuantumZipper.CA.Koebe

theorem cap_small {J G : ℂ → ℂ} {ε : ℝ} {q : ℚ} (he : 0 < ε) (hq : 0 < (q : ℝ))
    (h : CapInverse J G ε q) (hi : InjOn J (ball 0 (2*ε)))
    (hu : MapsTo J (halfDisk (2*ε)) H)
    (hr : ∀ z ∈ ball (0 : ℂ) (2*ε), z.im = 0 → (J z).im = 0)
    (hs : MapsTo J (ball 0 (capRatio*ε)) (ball (J 0) ((q : ℝ)/4)))
    {z : ℂ} (hz : z ∈ shoreDisk (capRatio*ε)) :
    ∃ y ∈ shoreDisk (1/4), G y = z ∧ (z.im = 0 → y.im = 0) := by
  have hqc : (q:ℂ) = ((q:ℝ):ℂ) := by norm_cast
  have hq0 : (q:ℂ) ≠ 0 := by
    rw [hqc]; exact_mod_cast hq.ne'
  have hzn : ‖z‖ < capRatio * ε := hz.2
  have hzb : z ∈ ball (0:ℂ) (capRatio*ε) := mem_ball_zero_iff.2 hzn
  set y := (J z - J 0)/(q:ℂ) with hy
  have hmul : (q:ℂ)*y + J 0 = J z := by rw [hy, mul_div_cancel₀ _ hq0]; ring
  have hyn : ‖y‖ < 1/4 := by
    have h1 := hs hzb
    rw [mem_ball, dist_eq_norm] at h1
    have hn : ‖(q:ℂ)‖ = (q:ℝ) := by
      rw [hqc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    rw [hy, norm_div, hn, div_lt_iff₀ hq]
    linarith
  have hy4 : y ∈ ball (0:ℂ) 4 := mem_ball_zero_iff.2 (by linarith)
  have hJ : J (G y) = J z := by rw [h.eq y hy4, hmul]
  have hcap : capRatio * ε ≤ ε/2 := by
    have := mul_le_mul_of_nonneg_right capRatio_bounds.2 he.le
    linarith
  have hGy : G y ∈ ball (0:ℂ) (2*ε) := ball_subset_ball (by linarith) (h.into hy4)
  have hz2 : z ∈ ball (0:ℂ) (2*ε) := ball_subset_ball (by linarith) hzb
  have hGz : G y = z := hi hGy hz2 hJ
  have h0 : (J 0).im = 0 := hr 0 (mem_ball_self (by linarith)) (by simp)
  have him : (J z).im = (q:ℝ) * y.im := by
    rw [← hmul, Complex.add_im, hqc, Complex.im_ofReal_mul, h0, add_zero]
  have hreal : z.im = 0 → y.im = 0 := by
    intro hz0
    have := hr z hz2 hz0
    rw [him] at this
    exact (mul_eq_zero.1 this).resolve_left hq.ne'
  have hnn : 0 ≤ y.im := by
    rcases (show 0 ≤ z.im from hz.1).lt_or_eq with hz0 | hz0
    · have hm : z ∈ halfDisk (2*ε) := ⟨hz0, hz2⟩
      have : 0 < (J z).im := hu hm
      rw [him] at this
      exact (pos_of_mul_pos_right this hq.le).le
    · exact (hreal hz0.symm).ge
  exact ⟨y, ⟨hnn, hyn⟩, hGz, hreal⟩

end IGBlueprint.Lib.N27_4
