import IGBlueprint.Lib.N29_4VariationQV
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open InteractingSLE.Ito.GenCont MathFin MathFin.LevyQuadraticSums

/-- Mean-square convergence to zero of measurable square-integrable
variables implies convergence in measure. -/
theorem tendstoInMeasure_zero_of_integral_sq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ → Ω → ℝ} (hD : ∀ n, MemLp (D n) 2 P)
    (hlim : Tendsto (fun n => ∫ x, D n x^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P D atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n => (hD n).aestronglyMeasurable) aestronglyMeasurable_const ?_
  have he (n : ℕ) : eLpNorm (D n) 2 P = ENNReal.ofReal (Real.sqrt (∫ x, D n x^2 ∂P)) := by
    rw [(hD n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat,←one_div,←Real.sqrt_eq_rpow]
    congr 2
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ‖D n x‖ ^ (2:ℝ) = D n x^2
    rw [Real.norm_eq_abs,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,sq_abs]
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
  simp only [Real.sqrt_zero,ENNReal.ofReal_zero] at ht
  rw [show (fun _ : Ω => (0:ℝ)) = 0 from rfl]
  simp only [sub_zero]
  exact ht.congr fun n => (he n).symm

/-- Realized quadratic sums converge in measure to the bracket increment
for bounded continuous martingales and bounded continuous BV brackets. -/
theorem tendstoInMeasure_quadError_variation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ} {K L : ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hK : ∀ t x, |M t x| ≤ K) (hL : ∀ t x, |A t x| ≤ L)
    (hcM : ∀ x, Continuous (M · x)) (hcA : ∀ x, Continuous (A · x))
    (s t : ℝ≥0) {V : ℝ}
    (hvar : ∀ x n, (∑ k ∈ range n, |A (unifPartIcc s t n (k+1)) x-A (unifPartIcc s t n k) x|) ≤ V) :
    TendstoInMeasure P (fun n => quadError M A (unifPartIcc s t n) n) atTop (fun _ => 0) := by
  apply tendstoInMeasure_zero_of_integral_sq
  · intro n
    unfold quadError
    exact memLp_finsetSum _ fun k _ => memLp_centred hM hM2 hK hL _ _ 2
  · exact tendsto_integral_quadError_sq_variation hM hM2 hK hL hcM hcA s t hvar

/-- Predictable weights preserve convergence in measure of the centered
quadratic sums. The bracket only needs a deterministic variation bound. -/
theorem tendstoInMeasure_weighted_quadError {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {M A θ : ℝ≥0 → Ω → ℝ} {K L C : ℝ}
    (hM : Martingale M F P) (hM2 : Martingale (fun t x => M t x^2-A t x) F P)
    (hK : ∀ t x, |M t x| ≤ K) (hL : ∀ t x, |A t x| ≤ L)
    (hcM : ∀ x, Continuous (M · x)) (hcA : ∀ x, Continuous (A · x))
    (hθ : StronglyAdapted F θ) (hC : ∀ t x, |θ t x| ≤ C)
    (s t : ℝ≥0) {V : ℝ}
    (hvar : ∀ x n, (∑ k ∈ range n, |A (unifPartIcc s t n (k+1)) x-A (unifPartIcc s t n k) x|) ≤ V) :
    TendstoInMeasure P (fun n x => ∑ k ∈ range n,
      θ (unifPartIcc s t n k) x*((M (unifPartIcc s t n (k+1)) x-M (unifPartIcc s t n k) x)^2-
      (A (unifPartIcc s t n (k+1)) x-A (unifPartIcc s t n k) x))) atTop (fun _ => 0) := by
  apply tendstoInMeasure_zero_of_integral_sq
  · intro n
    apply memLp_finsetSum
    intro k _
    have h := memLp_centred hM hM2 hK hL (unifPartIcc s t n k) (unifPartIcc s t n (k+1)) 2
    apply memLp_of_abs_le (((hθ _).mono (F.le _)).aestronglyMeasurable.mul h.aestronglyMeasurable) (C := C*((2*K)^2+2*L)) _ 2
    intro x
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hC _ x) (abs_centred_le hK hL _ _ x) (abs_nonneg _) ((abs_nonneg (θ (unifPartIcc s t n k) x)).trans (hC (unifPartIcc s t n k) x))
  · have hlim := (tendsto_integral_quadError_sq_variation hM hM2 hK hL hcM hcA s t hvar).const_mul (C^2)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => integral_weighted_quadError_sq_le hM hM2 hK hL (unifPartIcc_mono s t n) n
        (fun k => hθ _) (fun k x => hC _ x)) hlim

end IGBlueprint.Lib.N29_4
