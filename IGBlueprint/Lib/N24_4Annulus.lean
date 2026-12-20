import IGBlueprint.Lib.N4_5P
import IGBlueprint.Lib.N24_4Ground
import IGBlueprint.Lib.N2_2Act

/-! Test integral controlled by energy when the grounded set crosses the annulus. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology QuantumZipper QuantumZipper.K3
open scoped RealInnerProductSpace ENNReal
namespace IGBlueprint.Lib.N24_4
open N4_5P Real

theorem compact_mem {f : ℂ → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((hf.pow 2).integrable_of_hasCompactSupport (by simp only [sq]; exact hk.mul_right))

theorem annulus_sq {a b : ℝ} (ha : 0 < a) {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ f z = 0) :
    (∫ z in ann 0 a b, f z ^ 2) ≤
      4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) := by
  have hd := (ground_space univ).smooth f hf
  have hi := (ground_space univ).energy f hf
  have hi' : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) := by simpa using hi
  have hl := (circle_poincare hd 0 ha (b := b) (by simpa only [sub_zero] using hz)).trans
    (mul_le_mul_right (lintegral_mono_set (subset_univ (ann 0 a b))) _)
  rw [Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((compact_mem hd.continuous hf.2.1).integrable_sq.integrableOn (s := ann 0 a b))
      (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hl
  rw [norm_gradFeat_sq hd hi,dirichletEnergyOn,Measure.restrict_univ,
    mul_inv_cancel_left₀ (by positivity : (2 : ℝ) * π ≠ 0)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _))).mp hl

theorem annulus_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℂ → ℝ} (hf : f ∈ zeroSpace univ)
    (hz : ∀ r ∈ Icc a b, ∃ z, ‖z‖ = r ∧ f z = 0)
    {w : ℂ → ℝ} (hw : MemLp w 2 volume) (hs : Function.support w ⊆ ann 0 a b) :
    |∫ z, f z * w z| ≤
      (Real.sqrt (4 * π ^ 2 * (2 * π)) * (b * Real.sqrt (∫ z, w z ^ 2))) *
        ‖gradFeat univ f‖ := by
  have he := N2_2Ito.abs_integral_mul_le
    ((compact_mem hf.1.continuous hf.2.1).restrict (s := ann 0 a b)) (hw.restrict _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := ann 0 a b) (fun z h => show f z * w z = 0 from mul_eq_zero_of_right _ (not_not.mp fun h' => h (hs h')))]
  refine he.trans ((mul_le_mul (Real.sqrt_le_sqrt (annulus_sq ha hf hz))
    (Real.sqrt_le_sqrt (setIntegral_le_integral hw.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))) (by positivity) (by positivity)).trans ?_)
  rw [show 4 * π ^ 2 * b ^ 2 * (2 * π * ‖gradFeat univ f‖ ^ 2) =
      4 * π ^ 2 * (2 * π) * (b * ‖gradFeat univ f‖) ^ 2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

end IGBlueprint.Lib.N24_4
