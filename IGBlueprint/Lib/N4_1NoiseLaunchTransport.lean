import IGBlueprint.Lib.N4_1NoiseTransport
import IGBlueprint.Couplings
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Identify the sealed covariance of the pushed tests used by the actual
launch conditional law with the Green covariance of the common initial
observation, even if the tests cross the sealed domain boundary. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
namespace IGBlueprint.Lib.N4_1

/-- Ambient smooth tests with equal distribution pairings are the same
function, even when they were defined on different windows. -/
theorem test_eq_of_integral_pairings {U V : Window} (φ : Test U) (ψ : Test V)
    (h : ∀ u : ℂ → ℝ, (∫ z, u z * φ z) = ∫ z, u z * ψ z) :
    (φ : ℂ → ℝ) = (ψ : ℂ → ℝ) := by
  let a : ℂ → ℝ := φ
  let b : ℂ → ℝ := ψ
  let d := a-b
  have ha : Continuous a := (φ).continuous
  have hb : Continuous b := (ψ).continuous
  have hd : Continuous d := ha.sub hb
  have hi : Integrable (fun z => d z * a z) := (hd.mul ha).integrable_of_hasCompactSupport
    ((φ).hasCompactSupport.mul_left)
  have hj : Integrable (fun z => d z * b z) := (hd.mul hb).integrable_of_hasCompactSupport
    ((ψ).hasCompactSupport.mul_left)
  have he : ∫ z, d z * a z = ∫ z, d z * b z :=
    h d
  have hsq : ∫ z, d z ^ 2 = 0 := by
    have h : (fun z => d z ^ 2) = fun z => d z * a z - d z * b z := by
      funext z
      change (a z-b z)^2 = (a z-b z)*a z-(a z-b z)*b z
      ring
    rw [h,integral_sub hi hj,he,sub_self]
  have hcompact : HasCompactSupport d := (φ).hasCompactSupport.sub (ψ).hasCompactSupport
  have hsqcompact : HasCompactSupport (fun z => d z ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (d*d)
    exact hcompact.mul_left (f := d)
  have hint : Integrable (fun z => d z ^ 2) := (hd.pow 2).integrable_of_hasCompactSupport hsqcompact
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg (d z)) hint).1 hsq
  exact Measure.eq_of_ae_eq (hae.mono fun z hz => by
    change d z ^ 2 = 0 at hz
    change a z = b z
    have hz' : d z = 0 := by simpa [pow_two] using hz
    exact sub_eq_zero.mp hz') ha hb

/-- The actual test push is uniquely determined by its conformal integral
identity. This identifies it with the conformal push on the image window. -/
theorem launch_push_eq_confPush {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (push : Test U → HTest)
    (hread : ∀ u φ, against u (push φ) = against (u ∘ f) φ) (φ : Test U) :
    (push φ : ℂ → ℝ) = (confPushTest hf φ : ℂ → ℝ) := by
  exact test_eq_of_integral_pairings (push φ) (confPushTest hf φ) (fun u =>
    (hread u φ).trans (integral_mul_confPushTest hf φ u).symm)

/-- Common sealed Green covariance, for the genuine pushed launch test
family, transported through its original conformal coordinate. -/
theorem greenCov_launch_sealed {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (push : Test U → HTest)
    (hread : ∀ u φ, against u (push φ) = against (u ∘ f) φ)
    {D E : Set ℂ} (hDU : D ⊆ points U) (hD : IsOpen D) (hE : IsOpen E)
    (hDE : f '' D = E) (φ ψ : Test U) :
    greenCov E (push φ) (push ψ) = greenCov D φ ψ := by
  rw [launch_push_eq_confPush hf push hread φ,launch_push_eq_confPush hf push hread ψ]
  exact greenCov_subdomain_transport hf hDU hD hE hDE φ ψ

end IGBlueprint.Lib.N4_1
