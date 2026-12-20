import IGBlueprint.Lib.N59_2MobiusSphere
import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N14_1Region
import IGBlueprint.Lib.N6_4FieldMob
import IGBlueprint.Lib.N17_2Chart

/-! Node 6.4, the principal power `u ↦ u ^ γ` with `0 < γ < 1` on the closed
upper half-plane: polar form, arguments, injectivity, continuity up to the
real line, the derivative with its argument, and the sphere map continuous on
the closed half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

/-- The principal power. -/
def pw (γ : ℝ) (u : ℂ) : ℂ := u ^ (γ : ℂ)

variable {γ : ℝ}

theorem norm_pw (u : ℂ) : ‖pw γ u‖ = ‖u‖ ^ γ := Complex.norm_cpow_real u γ

theorem pw_ofReal {x : ℝ} (hx : 0 ≤ x) : pw γ (x : ℂ) = ((x ^ γ : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hx γ).symm

theorem pw_zero (hγ : 0 < γ) : pw γ 0 = 0 :=
  Complex.zero_cpow (by exact_mod_cast hγ.ne')

/-- Polar form of the principal power. -/
theorem pw_polar {u : ℂ} (hu : u ≠ 0) :
    pw γ u = ((‖u‖ ^ γ : ℝ) : ℂ) * exp (((γ * arg u : ℝ) : ℂ) * I) := by
  unfold pw
  rw [Complex.cpow_def_of_ne_zero hu, Complex.log, add_mul, Complex.exp_add,
    Real.rpow_def_of_pos (norm_pos_iff.2 hu)]
  push_cast
  ring_nf

theorem arg_pw {u : ℂ} (hu : u ≠ 0) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (harg : 0 ≤ arg u) :
    arg (pw γ u) = γ * arg u := by
  rw [pw_polar hu, Complex.arg_real_mul _ (Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _),
    Complex.exp_mul_I]
  apply Complex.arg_cos_add_sin_mul_I
  constructor
  · have : 0 ≤ γ * arg u := mul_nonneg hγ0.le harg
    linarith [Real.pi_pos]
  · calc γ * arg u ≤ 1 * π := mul_le_mul hγ1 (Complex.arg_le_pi u) harg zero_le_one
      _ = π := one_mul π

theorem im_pw {u : ℂ} (hu : u ≠ 0) : (pw γ u).im = ‖u‖ ^ γ * Real.sin (γ * arg u) := by
  rw [pw_polar hu, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem re_pw {u : ℂ} (hu : u ≠ 0) : (pw γ u).re = ‖u‖ ^ γ * Real.cos (γ * arg u) := by
  rw [pw_polar hu, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem arg_pos_of_mem_H {u : ℂ} (hu : u ∈ QuantumZipper.H) : 0 < arg u := by
  have hu' : (0 : ℝ) < u.im := hu
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hu'.le) fun h => ?_
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  linarith

theorem arg_nonneg_of_Hbar {u : ℂ} (hu : 0 ≤ u.im) : 0 ≤ arg u := Complex.arg_nonneg_iff.2 hu

theorem ne_zero_of_mem_H {u : ℂ} (hu : u ∈ QuantumZipper.H) : u ≠ 0 := fun h => by
  have : (0 : ℝ) < u.im := hu
  rw [h] at this
  simp at this

theorem pw_mem_H (hγ0 : 0 < γ) (hγ1 : γ < 1) {u : ℂ} (hu : u ∈ QuantumZipper.H) :
    pw γ u ∈ QuantumZipper.H := by
  show 0 < (pw γ u).im
  have hu0 := ne_zero_of_mem_H hu
  rw [im_pw hu0]
  refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hu0) _) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos hγ0 (arg_pos_of_mem_H hu)) ?_)
  calc γ * arg u ≤ γ * π := mul_le_mul_of_nonneg_left (Complex.arg_le_pi u) hγ0.le
    _ < 1 * π := mul_lt_mul_of_pos_right hγ1 Real.pi_pos
    _ = π := one_mul π

theorem im_pw_nonneg (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {u : ℂ} (hu : 0 ≤ u.im) : 0 ≤ (pw γ u).im := by
  by_cases hu0 : u = 0
  · rw [hu0, pw_zero hγ0]; simp
  rw [im_pw hu0]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hγ0.le (arg_nonneg_of_Hbar hu)) ?_)
  calc γ * arg u ≤ 1 * π := mul_le_mul hγ1 (Complex.arg_le_pi u) (arg_nonneg_of_Hbar hu) zero_le_one
    _ = π := one_mul π

/-- **The power is injective on the closed half-plane.** -/
theorem injOn_pw (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : InjOn (pw γ) {u : ℂ | 0 ≤ u.im} := by
  intro u hu v hv he
  have hn : ‖u‖ ^ γ = ‖v‖ ^ γ := by rw [← norm_pw, ← norm_pw, he]
  have hnorm : ‖u‖ = ‖v‖ :=
    (Real.rpow_left_injOn hγ0.ne').eq_iff (norm_nonneg u) (norm_nonneg v) |>.1 hn
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero] at hnorm
    rw [hu0, norm_eq_zero.1 hnorm.symm]
  have hv0 : v ≠ 0 := fun h => hu0 (norm_eq_zero.1 (by rw [hnorm, h, norm_zero]))
  refine Complex.ext_norm_arg hnorm ?_
  have ha := arg_pw hu0 hγ0 hγ1 (arg_nonneg_of_Hbar hu)
  have hb := arg_pw hv0 hγ0 hγ1 (arg_nonneg_of_Hbar hv)
  rw [he, hb] at ha
  exact (mul_left_cancel₀ hγ0.ne' ha).symm

/-- **Continuity of the power up to the real line.** -/
theorem continuousWithinAt_pw (hγ0 : 0 < γ) (u : ℂ) :
    ContinuousWithinAt (pw γ) {u : ℂ | 0 ≤ u.im} u := by
  by_cases hu0 : u = 0
  · subst hu0
    have h := continuousAt_cpow_const_of_re_pos (z := 0) (w := (γ : ℂ)) (Or.inl le_rfl)
      (by simpa using hγ0)
    exact h.continuousWithinAt
  by_cases hs : u ∈ slitPlane
  · exact (continuousAt_cpow_const hs).continuousWithinAt
  have hs' : u.re ≤ 0 ∧ u.im = 0 := by
    rw [Complex.mem_slitPlane_iff] at hs
    push Not at hs
    exact hs
  have hre : u.re < 0 := lt_of_le_of_ne hs'.1 fun h => hu0 (Complex.ext (by simpa using h) (by simpa using hs'.2))
  have hlog := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre hs'.2
  have hexp : ContinuousWithinAt (fun x : ℂ => exp (log x * (γ : ℂ))) {u : ℂ | 0 ≤ u.im} u :=
    Complex.continuous_exp.continuousAt.comp_continuousWithinAt (hlog.mul continuousWithinAt_const)
  refine hexp.congr_of_eventuallyEq ?_ (Complex.cpow_def_of_ne_zero hu0 _)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hu0)] with x hx
  exact Complex.cpow_def_of_ne_zero hx _

theorem continuousOn_pw (hγ0 : 0 < γ) : ContinuousOn (pw γ) {u : ℂ | 0 ≤ u.im} :=
  fun u _ => continuousWithinAt_pw hγ0 u

theorem hasDerivAt_pw {u : ℂ} (hu : u ∈ QuantumZipper.H) :
    HasDerivAt (pw γ) ((γ : ℂ) * u ^ ((γ : ℂ) - 1)) u := by
  have hs : u ∈ slitPlane := Or.inr (ne_of_gt (show (0 : ℝ) < u.im from hu))
  exact (Complex.hasStrictDerivAt_cpow_const hs).hasDerivAt

theorem differentiableOn_pw : DifferentiableOn ℂ (pw γ) QuantumZipper.H := fun _ hu =>
  (hasDerivAt_pw hu).differentiableAt.differentiableWithinAt

/-- The argument of the derivative of the power. -/
theorem argOf_deriv_pw (hγ0 : 0 < γ) {u : ℂ} (hu : u ∈ QuantumZipper.H) :
    ArgOf ((γ - 1) * arg u) (deriv (pw γ) u) := by
  rw [(hasDerivAt_pw hu).deriv]
  have hu0 := ne_zero_of_mem_H hu
  have h1 : ArgOf 0 (γ : ℂ) := by
    have h := N6_4.argOf_arg (z := (γ : ℂ)) (by exact_mod_cast hγ0.ne')
    rwa [Complex.arg_ofReal_of_nonneg hγ0.le] at h
  have h2 : ArgOf ((γ - 1) * arg u) (u ^ ((γ : ℂ) - 1)) := by
    rw [Complex.cpow_def_of_ne_zero hu0]
    have h := N4_5X.argOf_exp (log u * ((γ : ℂ) - 1))
    have e : (log u * ((γ : ℂ) - 1)).im = (γ - 1) * arg u := by
      rw [Complex.mul_im, Complex.log_re, Complex.log_im]
      simp
      ring
    rwa [e] at h
  have h := N4_5X.argOf_mul h1 h2
  rwa [zero_add] at h

theorem continuousOn_argPw : ContinuousOn (fun u : ℂ => (γ - 1) * arg u) QuantumZipper.H :=
  continuousOn_const.mul fun u hu =>
    (Complex.continuousAt_arg (Or.inr (ne_of_gt (show (0 : ℝ) < u.im from hu)))).continuousWithinAt

theorem lift_pw (hγ0 : 0 < γ) : Lift QuantumZipper.H (pw γ) (fun u => (γ - 1) * arg u) :=
  ⟨continuousOn_argPw, fun _ hu => argOf_deriv_pw hγ0 hu⟩

/-! ### The power on the sphere -/

/-- The power extended to the sphere. -/
def powSph (γ : ℝ) : SphereMap := OnePoint.map (pw γ)

theorem powSph_pt (u : ℂ) : powSph γ (pt u) = pt (pw γ u) := rfl

theorem powSph_pole : powSph γ pole = pole := rfl

theorem coe_preimage_closure_half :
    ((↑) : ℂ → Sph) ⁻¹' closure half = {u : ℂ | 0 ≤ u.im} :=
  Set.ext fun _ => ⟨N1_1.mem_closure_half, N14_1.mem_closure_half_of_im⟩

theorem continuousAt_powSph_pole (hγ0 : 0 < γ) : ContinuousAt (powSph γ) pole := by
  show Tendsto (OnePoint.map (pw γ)) (𝓝 OnePoint.infty) (𝓝 (OnePoint.map (pw γ) OnePoint.infty))
  rw [OnePoint.tendsto_nhds_infty']
  refine ⟨tendsto_pure_nhds _ _, ?_⟩
  have hc : Tendsto (pw γ) (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have e : (norm ∘ pw γ) = fun u : ℂ => ‖u‖ ^ γ := funext norm_pw
    rw [e]
    exact (tendsto_rpow_atTop hγ0).comp tendsto_comap
  have hinf : Tendsto ((↑) : ℂ → Sph) (cocompact ℂ) (𝓝 OnePoint.infty) := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact]
  exact hinf.comp hc

/-- **The sphere power is continuous on the closed half-plane.** -/
theorem continuousOn_powSph (hγ0 : 0 < γ) : ContinuousOn (powSph γ) (closure half) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact (continuousAt_powSph_pole hγ0).continuousWithinAt
  | coe u =>
    have h := (OnePoint.continuous_coe.continuousAt (x := pw γ u)).comp_continuousWithinAt
      (continuousWithinAt_pw hγ0 u)
    show Tendsto (powSph γ) (𝓝[closure half] (u : Sph)) (𝓝 (powSph γ (u : Sph)))
    rw [← OnePoint.isOpenEmbedding_coe.map_nhdsWithin_preimage_eq (closure half) u,
      coe_preimage_closure_half, tendsto_map'_iff]
    exact h

theorem injOn_powSph (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : InjOn (powSph γ) (closure half) := by
  intro x hx y hy he
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe v => exact absurd he.symm (OnePoint.coe_ne_infty _)
  | coe u =>
    induction y using OnePoint.rec with
    | infty => exact absurd he (OnePoint.coe_ne_infty _)
    | coe v =>
      exact congrArg _ (injOn_pw hγ0 hγ1 (N1_1.mem_closure_half hx) (N1_1.mem_closure_half hy)
        (OnePoint.coe_injective he))

theorem mapsTo_powSph (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : MapsTo (powSph γ) (closure half) (closure half) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact N17_2Chart.pole_mem
  | coe u => exact N14_1.mem_closure_half_of_im (im_pw_nonneg hγ0 hγ1 (N1_1.mem_closure_half hx))

theorem mapsTo_powSph_half (hγ0 : 0 < γ) (hγ1 : γ < 1) : MapsTo (powSph γ) half half := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨pw γ u, pw_mem_H hγ0 hγ1 hu, rfl⟩

end IGBlueprint.Lib.N6_4
