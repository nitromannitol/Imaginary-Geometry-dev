import IGBlueprint.Lib.N4_1NoiseLaunchTransport
import IGBlueprint.Lib.N4_1NoiseHalfL2

/-! Transfer a common initial smooth cutoff sequence to the actual ambient
launch coordinate. It converges in the full active Green energy, even
if the removed trace has positive area. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped RealInnerProductSpace
open SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.LocalSets InteractingSLE.LocalExt QuantumZipper.Thm11Asm

/-- A common initial cutoff, eventually one at surviving points, converges
in the Green covariance norm in the original launch coordinate. -/
theorem active_pushed_cut_tendsto {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {DA : Set ℂ} (hDA : IsOpen DA) (hDAH : DA ⊆ H)
    (p : Test U →ₗ[ℝ] HTest) (hread : ∀ u φ, against u (p φ) = against (u ∘ f) φ)
    (φ : Test U) {φn : ℕ → Test U} {χ : ℕ → ℂ → ℝ}
    (hcut : ∀ n z, φn n z = χ n z * φ z) (h01 : ∀ n z, χ n z ∈ Icc 0 1)
    (hlim : ∀ z ∈ points U, f z ∈ DA → ∀ᶠ n in atTop, χ n z = 1) :
    Tendsto (fun n => covVec DA (p (φn n))) atTop (𝓝 (covVec DA (p φ))) := by
  have hpzero (ψ : Test U) {z : ℂ} (hz : z ∉ points V) : p ψ z = 0 := by
    have he := launch_push_eq_confPush hf p hread ψ
    rw [show p ψ z = confPushTest hf ψ z from congrFun he z]
    exact image_eq_zero_of_notMem_tsupport (fun hs => hz ((confPushTest hf ψ).tsupport_subset hs))
  have hpval (n : ℕ) (z : ℂ) (hz : z ∈ points V) :
      p (φn n) z = χ n (Function.invFunOn f (points U) z) * p φ z := by
    have e1 := congrFun (launch_push_eq_confPush hf p hread (φn n)) z
    have e2 := congrFun (launch_push_eq_confPush hf p hread φ) z
    rw [e1,e2]
    change ((points V).indicator (fun y => ‖deriv (Function.invFunOn f (points U)) y‖^2 *
      φn n (Function.invFunOn f (points U) y)) z) =
      χ n (Function.invFunOn f (points U) z) * ((points V).indicator (fun y =>
      ‖deriv (Function.invFunOn f (points U)) y‖^2 * φ (Function.invFunOn f (points U) y)) z)
    rw [indicator_of_mem hz,indicator_of_mem hz,hcut]
    ring
  let ψ (n : ℕ) := p φ - p (φn n)
  have hb (n : ℕ) (z : ℂ) : |ψ n z| ≤ |p φ z| := by
    change |p φ z - p (φn n) z| ≤ |p φ z|
    by_cases hz : z ∈ points V
    · rw [hpval n z hz,show p φ z-χ n (Function.invFunOn f (points U) z)*p φ z =
          (1-χ n (Function.invFunOn f (points U) z))*p φ z by ring,abs_mul,
        abs_of_nonneg (sub_nonneg.2 (h01 n _).2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(h01 n (Function.invFunOn f (points U) z)).1])
    · simp [hpzero φ hz,hpzero (φn n) hz]
  have hs (n : ℕ) : tsupport (ψ n : ℂ → ℝ) ⊆ tsupport (p φ : ℂ → ℝ) := by
    apply closure_mono
    intro z hz
    by_contra hn
    exact hz (abs_eq_zero.mp (le_antisymm (by simpa only [Function.notMem_support.1 hn,abs_zero] using hb n z) (abs_nonneg _)))
  obtain ⟨L,hL⟩ := (p φ).hasCompactSupport.exists_bound_of_continuous (p φ).continuous
  have hlimψ (z : ℂ) (hz : z ∈ DA) : Tendsto (fun n => ψ n z) atTop (𝓝 0) := by
    by_cases hzV : z ∈ points V
    · have hzV' : z ∈ (V : Set ℂ) := hzV
      have hzIm : z ∈ f '' (U : Set ℂ) := by rw [hf.2.image_eq]; exact hzV'
      obtain ⟨y,hy,rfl⟩ := hzIm
      have hInv : Function.invFunOn f (points U) (f y) = y := hf.2.injOn.leftInvOn_invFunOn hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim y hy hz] with n hn
      change 0 = p φ (f y) - p (φn n) (f y)
      rw [hpval n _ (hf.2.mapsTo hy),hInv,hn,one_mul,sub_self]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      change 0 = p φ z-p (φn n) z
      rw [hpzero φ hzV,hpzero (φn n) hzV,sub_self]
  have hv := greenCov_halfplane_cutoff_limit hDA hDAH (p φ).hasCompactSupport.isCompact hs
    (fun n z _ => (hb n z).trans (by simpa [Real.norm_eq_abs] using hL z)) (fun z hz => hlimψ z hz.2)
  have hv' : Tendsto (fun n => ‖covVec DA (p φ) - covVec DA (p (φn n))‖^2) atTop (𝓝 0) := by
    unfold greenCov at hv
    simp_rw [zeroGFFTestCov_self_eq_norm_sq hDA hDAH] at hv
    simpa only [ψ,covVec_sub hDA hDAH] using hv
  have hn := hv'.sqrt
  rw [Real.sqrt_zero] at hn
  simp_rw [Real.sqrt_sq (norm_nonneg _)] at hn
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [norm_sub_rev] using hn

end IGBlueprint.Lib.N4_1
