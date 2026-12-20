import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Summable expected consecutive differences imply almost sure
pointwise Cauchy convergence. -/
theorem ae_cauchy_of_summable_integral_dist {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {U : ℕ → Ω → E}
    (hi : ∀ n, Integrable (fun ω => U n ω-U (n+1) ω) P)
    (hs : Summable fun n => ∫ ω, ‖U n ω-U (n+1) ω‖ ∂P) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => U n ω) := by
  let f (n : ℕ) (ω : Ω) := U n ω-U (n+1) ω
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖f n ω‖ₑ) P := (hi n).1.enorm
  have he (n : ℕ) : ∫⁻ ω, ‖f n ω‖ₑ ∂P=‖∫ ω, ‖f n ω‖ ∂P‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi n).norm,ENNReal.coe_nnreal_eq,coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg (f n ω))]
    simp only [coe_nnnorm]
  have hsum : (∑' n, ∫⁻ ω, ‖f n ω‖ₑ ∂P) ≠ ∞ := by
    rw [funext he]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)
  rw [← lintegral_tsum hm] at hsum
  have hfin := ae_lt_top' (AEMeasurable.tsum hm) hsum
  filter_upwards [hfin] with ω hω
  have hco : Summable (fun n => (‖f n ω‖₊ : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hω.ne
  exact cauchySeq_of_summable_dist (by simpa only [coe_nnnorm,dist_eq_norm,f] using hco)

end IGBlueprint.Lib.N21_1Pair
