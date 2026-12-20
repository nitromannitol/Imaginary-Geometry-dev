import IGBlueprint.Lib.N4_1PairFieldCutRead
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The active Cameron--Martin mean shift must reproduce the difference
of the actual ambient means. A locally integrable difference supported
on the active part passes through the common smooth cutoffs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- The common active shift has the exact tested ambient mean difference
as its cutoff limit, if that difference is represented by the active
profile extended by zero. This includes lost sets of positive area. -/
theorem active_mean_cut_limit {U D S Ob : Window} {g : ℂ → ℂ}
    (hG : IsConformalBijection g D S) (hS : S ≤ Ob)
    (M N : Fld U) (d : ℂ → ℝ) (φ : Test U)
    {φn : ℕ → Test U} (hs : ∀ n, tsupport (φn n : ℂ → ℝ) ⊆ points D)
    {χ : ℕ → ℂ → ℝ} (hχ : ∀ n, Measurable (χ n))
    (hχ01 : ∀ n z, χ n z ∈ Icc 0 1) (hcut : ∀ n z, φn n z = χ n z * φ z)
    (hlim : ∀ z ∈ points D, ∀ᶠ n in atTop, χ n z = 1)
    (hInt : Integrable (fun z => (points D).indicator (d ∘ g) z * φ z))
    (hmean : N φ - M φ = ∫ z, (points D).indicator (d ∘ g) z * φ z) :
    Tendsto (fun n => against d (common_active_test hG hS (φn n) (hs n))) atTop
      (𝓝 (N φ - M φ)) := by
  let F (z : ℂ) := (points D).indicator (d ∘ g) z * φ z
  have hread (n : ℕ) : against d (common_active_test hG hS (φn n) (hs n)) =
      ∫ z, χ n z * F z := by
    let φD : Test D := ⟨φn n,(φn n).contDiff,(φn n).hasCompactSupport,hs n⟩
    have hχval : (common_active_test hG hS (φn n) (hs n) : ℂ → ℝ) =
        (confPushTest hG φD : ℂ → ℝ) := by
      unfold common_active_test
      rw [N2_3R.asTest_eq hS]
      simp [N2_3R.incl,TestFunction.monoCLM_apply,hS]
      rfl
    unfold against
    rw [hχval,integral_mul_confPushTest]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change d (g z) * φn n z = χ n z * ((points D).indicator (d ∘ g) z * φ z)
      by_cases hz : z ∈ points D
      · rw [hcut,indicator_of_mem hz]
        simp only [Function.comp_apply]
        ring
      · have hz' : φn n z = 0 := image_eq_zero_of_notMem_tsupport fun hh => hz (hs n hh)
        simp only [hz',indicator_of_notMem hz,mul_zero,zero_mul]
  simp_rw [hread]
  rw [hmean]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
    (fun n => (hχ n).aestronglyMeasurable.mul hInt.aestronglyMeasurable) hInt.norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hχ01 n z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 n z).2
  · by_cases hz : z ∈ points D
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim z hz] with n hn
      rw [hn,one_mul]
    · have hzero : F z = 0 := by unfold F; rw [indicator_of_notMem hz,zero_mul]
      change Tendsto (fun n => χ n z * F z) atTop (𝓝 (F z)); rw [hzero]; simpa only [mul_zero] using (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

end IGBlueprint.Lib.N4_1
