import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail

/-! Card 9.3/07: a small radius. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem Radius {C a ε : ℝ} (hC : 0 < C) (ha : 0 < a) (he : 0 < ε) :
    ∃ q ∈ Ioo (0 : ℝ) (1/4), C * q^a < ε := by
  have hlim : Tendsto (fun t : ℝ => C * t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at h1
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ a < ε := hlim.eventually (Iio_mem_nhds he)
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1/4) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨q, hq, hq'⟩ := (h3.and h4).exists
  exact ⟨q, hq', hq⟩

end IGBlueprint.Lib.N9_3
