import InteractingSLE.Spec.Sec6.CircleAverageGreen
import LQGMetric.Papers.GM.S2.SpatialIndepMV

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H greenH zeroGFFTestCov)
open QuantumZipper.CA (cayley cayleyInv)

/-! # Node 21.3: the conformal-radius variance identity for radial tests

Leo's `InteractingSLE.Sec6.zeroGFFTestCov_sub_eq_log_confRadius` for an arbitrary nonnegative test
that is radial about `z` (not only the bump `bump_{z,δ}`). For an open `U ⊆ ℍ`, a conformal map
`ψ : U → 𝔻` with `ψ(z) = 0` and a radial test `a ≥ 0` supported in `B̄(z, δ) ⊆ U`,

  `Var_ℍ(a) − Var_U(a) = (∫ a)² (log(2 Im z) + log|ψ'(z)|)`

(`zeroGFFTestCov_sub_eq_log_confRadius_radial`). Radial tests supported in an annulus about `z`
are allowed, which is what the exterior charts of 21.3 need (the center is the pole of the plane
chart). The proof is Leo's: both covariances are Green integrals, their difference off the
diagonal is the regular part `greenDiff ψ`, harmonic in each variable, and the mean value property
against the radial test (`LQGMetric.GM.integral_mul_radial_of_harmonic`) evaluates the double
integral. -/

namespace IGBlueprint.Lib.N21_3

open InteractingSLE InteractingSLE.Sec6

/-- Mean value property against a test radial about `z`. -/
theorem integral_mul_radial {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g V) {z : ℂ} {δ : ℝ} (hB : closedBall z δ ⊆ V)
    {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (z + c * y) = a (z + y)) :
    ∫ y, g y * a y = g z * ∫ y, a y := by
  have hmv := LQGMetric.GM.integral_mul_radial_of_harmonic hV hg hB
    (ψ := fun x => a (z + x)) (hac.comp (continuous_const.add continuous_id))
    (fun y hy => hsupp _ (by rwa [add_sub_cancel_left]))
    (fun c y => hrad c y)
  rw [integral_add_left_eq_self (fun x => a x) z] at hmv
  rw [← hmv, ← integral_add_left_eq_self (fun y => g y * a y) z]

/-- **The variance identity for radial tests.** -/
theorem zeroGFFTestCov_sub_eq_log_confRadius_radial {U : Opens ℂ} (hUH : (U : Set ℂ) ⊆ H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1)) {z : ℂ} (hψz : ψ z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hB : closedBall z δ ⊆ U) (aU : LQGMetric.TestOn U)
    (ha0 : ∀ x, 0 ≤ aU x) (hsupp : ∀ x, δ < ‖x - z‖ → aU x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), aU (z + c * y) = aU (z + y)) :
    zeroGFFTestCov upperHalfPlaneOpens aU aU - zeroGFFTestCov U aU aU =
      (∫ x, aU x) ^ 2 * (Real.log (2 * z.im) + Real.log ‖deriv ψ z‖) := by
  set b : ℂ → ℝ := ⇑aU with hb
  set M := ∫ x, b x with hM
  have hzU : z ∈ (U : Set ℂ) := hB (mem_closedBall_self hδ)
  have hz : 0 < z.im := hUH hzU
  have hsuppU : ∀ x, b x ≠ 0 → x ∈ (U : Set ℂ) := fun x hx => hB (by
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hsupp x (not_le.1 h)))
  let bH : LQGMetric.TestOn upperHalfPlaneOpens :=
    ⟨aU, aU.contDiff, aU.hasCompactSupport, aU.tsupport_subset.trans hUH⟩
  have hbH : ⇑bH = b := rfl
  set m : ℂ → ℂ := cayleyInv ∘ ψ with hmdef
  have hmB : IsConformalBijection m U H :=
    isConformalBijection_comp isConformalBijection_cayleyInv hψ
  have hm : QuantumZipper.K3.IsConformalOnto m U H :=
    (isConformalBijection_iff_isConformalOnto U.isOpen).1 hmB
  have g1 := LQGMetric.zeroGFFTestCov_eq_green (V := upperHalfPlaneOpens) subset_rfl
    GFF.isConformalOnto_id_H bH bH
  have g2 := LQGMetric.zeroGFFTestCov_eq_green (V := U) hUH hm aU aU
  have i1 := GFF.integrable_green_mul (V := upperHalfPlaneOpens) subset_rfl
    GFF.isConformalOnto_id_H bH (fun x => ha0 x)
  have i2 := GFF.integrable_green_mul (V := U) hUH hm aU ha0
  rw [hbH] at g1 i1
  simp only [id] at g1 i1
  rw [show zeroGFFTestCov upperHalfPlaneOpens aU aU = zeroGFFTestCov upperHalfPlaneOpens bH bH
    from rfl, hbH, g1, g2, ← integral_sub i1 i2]
  have hae : (fun p : ℂ × ℂ => b p.1 * b p.2 * greenH p.1 p.2 -
      b p.1 * b p.2 * greenH (m p.1) (m p.2)) =ᵐ[(volume : Measure ℂ).prod volume]
      fun p => b p.1 * b p.2 * greenDiff ψ p.1 p.2 := by
    filter_upwards [LQGMetric.ae_ne_diag] with p hp
    by_cases h1 : b p.1 = 0
    · simp [h1]
    by_cases h2 : b p.2 = 0
    · simp [h2]
    rw [← mul_sub]
    congr 1
    exact greenH_sub_greenH_cayleyInv_eq_greenDiff hψ.2.injOn hψ.2.mapsTo (hsuppU _ h1)
      (hsuppU _ h2) hp
  have hint := (i1.sub i2).congr hae
  rw [integral_congr_ae hae, integral_prod _ hint]
  have hinner : ∀ x, ∫ y, b x * b y * greenDiff ψ x y = b x * (greenDiff ψ z x * M) := by
    intro x
    by_cases hx : b x = 0
    · simp [hx]
    have hxU := hsuppU x hx
    have hmv := integral_mul_radial U.isOpen
      (harmonicOnNhd_greenDiff U.isOpen hUH hψ.1 hψ.2.injOn hψ.2.mapsTo hxU) hB
      aU.continuous hsupp hrad
    rw [← hmv, ← integral_const_mul]
    congr 1; funext y
    rw [greenDiff_comm ψ x y]
    ring
  simp_rw [hinner]
  have hmv := integral_mul_radial U.isOpen
    (harmonicOnNhd_greenDiff U.isOpen hUH hψ.1 hψ.2.injOn hψ.2.mapsTo hzU) hB
    aU.continuous hsupp hrad
  have e : (fun x => b x * (greenDiff ψ z x * M)) = fun x => M * (greenDiff ψ x z * b x) := by
    funext x; rw [greenDiff_comm ψ z x]; ring
  rw [e, integral_const_mul, hmv, greenDiff_self hz hψz]
  ring

end IGBlueprint.Lib.N21_3
