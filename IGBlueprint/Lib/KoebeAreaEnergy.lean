import IGBlueprint.Lib.KoebeArea
import IGBlueprint.Lib.KoebeAreaFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The zeroth and second Fourier modes of the odd exterior derivative give the annular
energy lower bound. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex

namespace IGBlueprint.Lib.KoebeAreaEnergy

private def interiorDerivative (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h z - 2 * z * deriv h z

private theorem exterior_deriv_eq {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    deriv (fun w => w * h (w⁻¹ ^ 2)) z = interiorDerivative h (z⁻¹ ^ 2) := by
  have hz0 : z ≠ 0 := by intro e; rw [e, norm_zero] at hz; linarith
  have hsmall : z⁻¹ ^ 2 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow, norm_inv]
    nlinarith [inv_lt_one_of_one_lt₀ hz, inv_nonneg.mpr (norm_nonneg z)]
  have hinner := ((hasDerivAt_inv hz0).fun_pow 2)
  have houter := (hd.differentiableAt (isOpen_ball.mem_nhds hsmall)).hasDerivAt.comp z hinner
  have hf := (hasDerivAt_id z).mul houter
  have hf' : HasDerivAt (fun w => w * h (w⁻¹ ^ 2)) _ z := hf
  rw [hf'.deriv]
  simp only [interiorDerivative, id, Function.comp_apply, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hz0]
  ring

/-- The Fourier coefficients at 0 and 2 account for the constant and first inverse-power
terms of the exterior map. -/
theorem circle_derivative_energy {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (h0 : h 0 = 1) {r : ℝ} (hr : 1 < r) :
    2 * Real.pi * (1 + ‖deriv h 0‖ ^ 2 / r ^ 4) ≤
      ∫ θ in -Real.pi..Real.pi, ‖deriv (fun w => w * h (w⁻¹ ^ 2)) (circleMap 0 r θ)‖ ^ 2 := by
  let D := ball (0 : ℂ) 1
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hn : D ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0D
  have hp : 0 < 2 * Real.pi := by positivity
  have hrp : 0 < r := by linarith
  let k := interiorDerivative h
  let H : ℂ → ℂ := fun w => k (w ^ 2)
  have hkd : DifferentiableOn ℂ k D := by
    unfold k interiorDerivative
    exact hd.sub (((differentiable_id.const_mul (2 : ℂ)).differentiableOn).mul (hd.deriv isOpen_ball))
  have hpow : MapsTo (fun w : ℂ => w ^ 2) D D := by
    intro w hw
    rw [mem_ball_zero_iff, norm_pow]
    have hw' := mem_ball_zero_iff.mp hw
    nlinarith [norm_nonneg w]
  have hHd : DifferentiableOn ℂ H D := hkd.comp (differentiable_id.pow 2).differentiableOn hpow
  have hH0 : H 0 = 1 := by simp [H, k, interiorDerivative, h0]
  have hK1 : deriv k 0 = -deriv h 0 := by
    have hh := (hd.differentiableAt hn).hasDerivAt
    have hhd := ((hd.deriv isOpen_ball).differentiableAt hn).hasDerivAt
    have hm := ((hasDerivAt_id (0 : ℂ)).const_mul 2).mul hhd
    have hk := hh.sub hm
    change HasDerivAt k _ 0 at hk
    rw [hk.deriv]
    simp [id]
    ring
  have hder : ∀ w ∈ D, deriv H w = deriv k (w ^ 2) * (2 * w) := by
    intro w hw
    have hk := (hkd.differentiableAt (isOpen_ball.mem_nhds (hpow hw))).hasDerivAt
    have hh := hk.comp w ((hasDerivAt_id w).fun_pow 2)
    change HasDerivAt H _ w at hh
    simpa using hh.deriv
  have hH2 : iteratedDeriv 2 H 0 = -2 * deriv h 0 := by
    have he : deriv H =ᶠ[𝓝 0] fun w => deriv k (w ^ 2) * (2 * w) := by
      filter_upwards [hn] with w hw using hder w hw
    have hk' : DifferentiableAt ℂ (fun w : ℂ => deriv k (w ^ 2)) 0 := by
      have hkAt : DifferentiableAt ℂ (deriv k) ((0 : ℂ) ^ 2) := by
        simpa using (hkd.deriv isOpen_ball).differentiableAt hn
      exact DifferentiableAt.comp (f := fun w : ℂ => w ^ 2) (g := deriv k) 0
        hkAt (differentiable_id.pow 2).differentiableAt
    have hm := hk'.hasDerivAt.mul ((hasDerivAt_id (0 : ℂ)).const_mul 2)
    rw [show iteratedDeriv 2 H = deriv (deriv H) by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one], he.deriv_eq]
    have hd' : deriv (fun w : ℂ => deriv k (w ^ 2) * (2 * w)) 0 = _ := hm.deriv
    rw [hd']
    simp [id, hK1]
    ring
  let J : ℝ → ℂ := fun θ => H (circleMap 0 r⁻¹ θ)
  have hsmall : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hJmem : ∀ θ : ℝ, circleMap 0 r⁻¹ θ ∈ D := by
    intro θ
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (inv_pos.mpr hrp)]
    exact hsmall
  have hJc : Continuous J := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact ContinuousAt.comp (f := circleMap 0 r⁻¹) (g := H)
      (hHd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hJmem θ)))
      (by unfold circleMap; fun_prop)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hp.le⟩ hJc.norm.continuousOn
  have hjLp : MemLp J 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound hJc.aestronglyMeasurable ‖J a‖
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ h => ha (Ioc_subset_Icc_self h))
  have hfclosed : DiffContOnCl ℂ H (ball 0 r⁻¹) :=
    (hHd.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hsmall))).diffContOnCl
  have hmode0 : fourierCoeffOn hp J 0 = 1 := by
    simpa [J, hH0] using KoebeAreaFourier.fourierCoeffOn_circleMap (inv_pos.mpr hrp) hfclosed 0
  have hmode2 : fourierCoeffOn hp J 2 = -((r : ℂ)⁻¹ ^ 2) * deriv h 0 := by
    have h := KoebeAreaFourier.fourierCoeffOn_circleMap (inv_pos.mpr hrp) hfclosed 2
    norm_num [J, hH2, Nat.factorial] at h
    rw [h]
    ring
  have hlower := KoebeArea.two_modes_le_integral hp hjLp (show (0 : ℤ) ≠ 2 by decide)
  rw [hmode0, hmode2, norm_one, norm_mul, norm_neg, norm_pow, norm_inv, norm_real,
    Real.norm_of_nonneg hrp.le, one_pow, ← div_eq_inv_mul, sub_zero, le_div_iff₀ hp] at hlower
  have hlower' : 2 * Real.pi * (1 + ‖deriv h 0‖ ^ 2 / r ^ 4) ≤
      ∫ θ in 0..2 * Real.pi, ‖J θ‖ ^ 2 := by
    calc
      _ = (1 + (r⁻¹ ^ 2 * ‖deriv h 0‖) ^ 2) * (2 * Real.pi) := by
        simp only [div_eq_mul_inv, ← inv_pow]
        ring
      _ ≤ _ := hlower
  have hper : Function.Periodic (fun θ => ‖J θ‖ ^ 2) (2 * Real.pi) :=
    fun θ => congrArg (fun w => ‖H w‖ ^ 2) (periodic_circleMap 0 r⁻¹ θ)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  have hparam : ∀ θ, deriv (fun w => w * h (w⁻¹ ^ 2)) (circleMap 0 r θ) = J (-θ) := by
    intro θ
    have hn' : 1 < ‖circleMap 0 r θ‖ := by
      rwa [norm_circleMap_zero, abs_of_pos hrp]
    rw [exterior_deriv_eq hd hn']
    simp only [J, H, k, circleMap_zero_inv]
  have hneg : (∫ θ in -Real.pi..Real.pi, ‖J (-θ)‖ ^ 2) =
      ∫ θ in -Real.pi..Real.pi, ‖J θ‖ ^ 2 := by
    simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg (f := fun θ => ‖J θ‖ ^ 2) (a := -Real.pi) (b := Real.pi))
  simp_rw [hparam]
  rw [hneg, hshift]
  exact hlower'

end IGBlueprint.Lib.KoebeAreaEnergy
