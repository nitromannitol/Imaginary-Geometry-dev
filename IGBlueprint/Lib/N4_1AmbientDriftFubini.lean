import IGBlueprint.Lib.N4_1AmbientPoissonL1
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial Fubini for the actual finite-variation correction, using
the initial height bound on the time integral of the Poisson kernel.
No uniform pointwise bound on that kernel is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex QuantumZipper
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green

theorem ambient_drift_poisson_fubini {Q : Measure ℂ} [IsFiniteMeasure Q]
    {W : ℝ → ℝ} (hW : Continuous W)
    (hH : ∀ᵐ z ∂Q, z ∈ H) (hheight : Integrable Complex.im Q)
    {b : ℝ → ℝ} (hb : Measurable b) {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ u, |b u| ≤ K)
    {T : ℝ≥0} :
    Integrable (fun p : ℝ × ℂ => b p.1 * (-pkP W p.1 p.2))
      ((volume.restrict (Ioc 0 (T:ℝ))).prod Q) ∧
      (∫ u in Ioc 0 (T:ℝ), b u * (∫ z, -pkP W u z ∂Q)) =
        ∫ z, (∫ u in Ioc 0 (T:ℝ), b u * (-pkP W u z)) ∂Q := by
  let μ := volume.restrict (Ioc 0 (T:ℝ))
  let g (p : ℝ × ℂ) := b p.1 * (-pkP W p.1 p.2)
  have hg : Measurable g := (hb.comp measurable_fst).mul (measurable_pkP hW).neg
  have hs (z : ℂ) (hz : z ∈ H) : Integrable (fun u => -pkP W u z) μ ∧
      ∫ u, |(-pkP W u z)| ∂μ ≤ z.im := by
    obtain ⟨hi,hb'⟩ := forward_poisson_time_L1 hW hz
    have he : (fun u => -pk W u z) =ᵐ[volume.restrict (Ioi 0)] (fun u => -pkP W u z) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by change -pk W u z = -pkP W u z; rw [pkP_eq hu.le hz]
    have hi' := hi.congr he
    have hn : ∀ᵐ u ∂(volume.restrict (Ioi 0)), 0 ≤ -pkP W u z :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [pkP_eq hu.le hz]
        exact neg_nonneg.2 (pk_nonpos hW hz hu.le)
    have hle : μ ≤ volume.restrict (Ioi 0) := Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
    refine ⟨hi'.mono_measure hle,?_⟩
    have ha : (∫ u, |-pkP W u z| ∂volume.restrict (Ioi 0)) ≤ z.im := by
      refine le_trans (le_of_eq (integral_congr_ae (hn.mono fun u hu => abs_of_nonneg hu))) ?_
      rw [← integral_congr_ae he]
      exact hb'
    exact (integral_mono_measure hle (ae_of_all _ fun u => abs_nonneg _) hi'.abs).trans ha
  have hgInt : Integrable g (μ.prod Q) := by
    refine (integrable_prod_iff' hg.aestronglyMeasurable).2 ⟨?_,?_⟩
    · filter_upwards [hH] with z hz
      exact (hs z hz).1.bdd_mul (hb.aestronglyMeasurable) (ae_of_all _ fun u => by
        simpa only [Real.norm_eq_abs] using hbound u) |>.congr (ae_of_all _ fun _ => rfl)
    · refine (hheight.const_mul K).mono (hg.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [hH] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
        Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hK hz.le)]
      calc
        (∫ u, ‖g (u,z)‖ ∂μ) ≤ ∫ u, K*|-pkP W u z| ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((hs z hz).1.abs.const_mul K) (ae_of_all _ fun u => ?_)
          change ‖g (u,z)‖ ≤ K*|-pkP W u z|
          rw [Real.norm_eq_abs,show g (u,z) = b u * (-pkP W u z) from rfl,abs_mul]
          exact mul_le_mul_of_nonneg_right (hbound u) (abs_nonneg _)
        _ ≤ K*z.im := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hs z hz).2 hK
  refine ⟨hgInt,?_⟩
  have h1 := integral_prod g hgInt
  have h2 := integral_prod_symm g hgInt
  simp only [g,integral_const_mul] at h1
  exact h1.symm.trans h2

end IGBlueprint.Lib.N4_1
