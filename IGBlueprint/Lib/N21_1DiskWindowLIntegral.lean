import IGBlueprint.Lib.N21_1DiskWindowSew

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SmallGammaGeodesics.CC

/-- Nonnegative integral substitution for the conformal pushforward of
a test. This retains infinite integrals, so it can be used before proving
integrability of singular Poisson factors. -/
theorem lintegral_ofReal_mul_confPushTest {U V : Window} {g : ℂ → ℂ} (hg : IsConformalBijection g U V)
    (φ : Test U) (f : ℂ → ℝ) :
    ∫⁻ y,ENNReal.ofReal (f y*confPushTest hg φ y) = ∫⁻ x,ENNReal.ofReal (f (g x)*φ x) := by
  let inv := invFunOn g (U:Set ℂ)
  have hIg : ∀ x∈(U:Set ℂ),inv (g x)=x := fun x hx => hg.2.injOn.leftInvOn_invFunOn hx
  have hgI : ∀ y∈(V:Set ℂ),g (inv y)=y := fun y hy => apply_leftInv hIg (hg.2.image_eq.symm ▸ hy)
  have hd : DifferentiableOn ℂ inv V := by
    have h := differentiableOn_leftInv U.isOpen hg.1 hg.2.injOn hIg
    rwa [hg.2.image_eq] at h
  have hi : InjOn inv V := by
    have h := injOn_leftInv hIg
    rwa [hg.2.image_eq] at h
  have himg : inv '' (V:Set ℂ)=(U:Set ℂ) := by
    rw [← hg.2.image_eq,image_leftInv_image hIg subset_rfl]
  have hder : ∀ y∈(V:Set ℂ),HasFDerivWithinAt inv (fderiv ℝ inv y) V y := fun y hy =>
    ((hd.differentiableAt (V.isOpen.mem_nhds hy)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hJ := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume V.isOpen.measurableSet hder hi
    (fun x => ENNReal.ofReal (f (g x)*φ x))
  rw [himg] at hJ
  have hL : (∫⁻ y,ENNReal.ofReal (f y * confPushTest hg φ y)) = ∫⁻ y in V,ENNReal.ofReal (f y * confPushTest hg φ y) := by
    rw [← lintegral_indicator V.isOpen.measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y∈(V:Set ℂ)
    · rw [indicator_of_mem hy]
    · simp [indicator_of_notMem hy,(confPushTest hg φ).zero_on_compl hy]
  have hR : (∫⁻ x,ENNReal.ofReal (f (g x)*φ x))=∫⁻ x in U,ENNReal.ofReal (f (g x)*φ x) := by
    rw [← lintegral_indicator U.isOpen.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x∈(U:Set ℂ)
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx,φ.zero_on_compl hx]
  rw [hL,hR,hJ]
  refine setLIntegral_congr_fun V.isOpen.measurableSet fun y hy => ?_
  change ENNReal.ofReal (f y*confPullFun inv V φ y) = _
  rw [confPullFun_of_mem hy,hgI y hy,QuantumZipper.abs_det_fderiv_eq_normSq (hd.differentiableAt (V.isOpen.mem_nhds hy))]
  rw [show f y*(‖deriv inv y‖^2*φ (inv y))=‖deriv inv y‖^2*(f y*φ (inv y)) by ring,
    ENNReal.ofReal_mul (sq_nonneg _)]

/-- Positive tests remain positive under conformal transport. -/
theorem confPushTest_nonneg {U V : Window} {g : ℂ → ℂ} (hg : IsConformalBijection g U V)
    (φ : Test U) (hφ : ∀ z,0≤φ z) : ∀ z,0≤confPushTest hg φ z := by
  intro z
  by_cases hz : z∈(V:Set ℂ)
  · change 0≤confPullFun (invFunOn g U) V φ z
    rw [confPullFun_of_mem hz]
    exact mul_nonneg (sq_nonneg _) (hφ _)
  · rw [(confPushTest hg φ).zero_on_compl hz]
    exact le_rfl

end IGBlueprint.Lib.N21_1Pair
