import IGBlueprint.Lib.N4_1NoiseLaunchTransport
import IGBlueprint.Lib.N2_3Restrict

/-! The common initial active test cut transports to the same tested
read through the two normalized unzipped charts. The covariance of the
original full active component is retained. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- The common pushed test of a compactly supported initial active cut. -/
def common_active_test {U D S Ob : Window} {g : ℂ → ℂ} (hG : IsConformalBijection g D S)
    (hS : S ≤ Ob) (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points D) : Test Ob :=
  asTest Ob (confPushTest hG ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩)

/-- Exact active Green covariance under the composite unzipping chart.
The common cut is supported in the common initial active region; the
original active domain may extend arbitrarily far outside the protected
observation. -/
theorem active_cut_covariance {U D E DA S Ob : Window} {fA gA g fI : ℂ → ℂ}
    (hFA : IsConformalBijection fA D E) (hED : E ≤ DA)
    (hGA : IsConformalBijection gA DA hWin) (hG : IsConformalBijection g D S) (hS : S ≤ Ob)
    (pA : Test U → HTest) (hAread : ∀ u φ, against u (pA φ) = against (u ∘ fA) φ)
    (pI : Test Ob → HTest) (hIread : ∀ u φ, against u (pI φ) = against (u ∘ fI) φ)
    (hcomm : ∀ z ∈ points D, gA (fA z) = fI (g z))
    (φ : Test U) (hφ : tsupport (φ : ℂ → ℝ) ⊆ points D) :
    let χ := common_active_test hG hS φ hφ
    greenCov (points DA) (pA φ) (pA φ) = greenCov H (pI χ) (pI χ) := by
  let φD : Test D := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  let qA := confPushTest hFA φD
  have hAeq : (pA φ : ℂ → ℝ) = (qA : ℂ → ℝ) := by
    apply test_eq_of_integral_pairings
    intro u
    exact (hAread u φ).trans (integral_mul_confPushTest hFA φD u).symm
  have hAs : tsupport (pA φ : ℂ → ℝ) ⊆ points DA := by
    rw [hAeq]
    exact qA.tsupport_subset.trans hED
  let φA : Test DA := ⟨pA φ,(pA φ).contDiff,(pA φ).hasCompactSupport,hAs⟩
  let χ := common_active_test hG hS φ hφ
  have hχval : (χ : ℂ → ℝ) = (confPushTest hG φD : ℂ → ℝ) := by
    unfold χ common_active_test
    rw [N2_3R.asTest_eq hS]
    simp [N2_3R.incl,TestFunction.monoCLM_apply,hS]
    rfl
  have hIeq : (pI χ : ℂ → ℝ) = (confPushTest hGA φA : ℂ → ℝ) := by
    apply test_eq_of_integral_pairings
    intro u
    calc
      ∫ y, u y * pI χ y = ∫ z, u (fI z) * χ z := hIread u χ
      _ = ∫ z, u (fI z) * confPushTest hG φD z := by rw [hχval]
      _ = ∫ z, u (fI (g z)) * φD z := integral_mul_confPushTest hG φD (u ∘ fI)
      _ = ∫ z, u (gA (fA z)) * φ z := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change u (fI (g z)) * φ z = u (gA (fA z)) * φ z
          by_cases hz : z ∈ points D
          · rw [hcomm z hz]
          · rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) (fun hs => hz (hφ hs)),mul_zero,mul_zero]
      _ = ∫ z, u (gA z) * pA φ z := (hAread (u ∘ gA) φ).symm
      _ = ∫ y, u y * confPushTest hGA φA y := (integral_mul_confPushTest hGA φA u).symm
  change greenCov (points DA) (pA φ) (pA φ) = greenCov H (pI χ) (pI χ)
  rw [hIeq]
  exact (zeroGFFTestCov_conformal hGA φA φA).symm

end IGBlueprint.Lib.N4_1
