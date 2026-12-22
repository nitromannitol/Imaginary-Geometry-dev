import IGBlueprint.Lib.N30_2FinC1Mom
import IGBlueprint.Lib.N26_2V

/-!
# Node 30.2, step C1: the variance of a normalized bump in the plane

`bump_var`: for `‖y‖ ≤ e^T` and `e^{-T} ≤ δ ≤ e^T` the normalized bump of radius `δ` about `y`, minus the unit test,
has variance at most `C T`. The bump is compared with the bump of radius `e^T` about `y`, the one of the same radius
about `0`, and the one of radius `1` about `0`, by the scale and translation estimates of node 26.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_2FinC1
open IGBlueprint IGBlueprint.Lib.N25_1Fin LQGMetric LQGMetric.MarkovZB N26_2 N22_1PDict
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)
open LQGMetric.GM (radProf contDiff_radProf radProf_eq_zero radProf_nonneg radProf_le)

/-- The normalized bump of radius `δ` about `y`. -/
def nbp (y : ℂ) {δ : ℝ} (hδ : 0 < δ) : TestC := (δ ^ 2 * bumpMass)⁻¹ • (bumpTest y hδ (subset_univ _) : TestC)

/-- The average against the bump of radius `s` about `c`. -/
def av (f : ℂ → ℝ) (c : ℂ) (s : ℝ) : ℝ := ∫ w, f (c + s • w) * radProf 1 w

theorem nbp_int (f : ℂ → ℝ) (y : ℂ) {δ : ℝ} (hδ : 0 < δ) : ∫ z, f z * nbp y hδ z = av f y δ / bumpMass := by
  have h : ∀ z, f z * nbp y hδ z = (δ ^ 2 * bumpMass)⁻¹ * (f z * bumpFun y δ z) := fun z => by
    show f z * ((δ ^ 2 * bumpMass)⁻¹ * bumpFun y δ z) = _
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_mul_bumpFun f y hδ]
  have := bumpMass_pos
  unfold av; field_simp

theorem mass_nbp (y : ℂ) {δ : ℝ} (hδ : 0 < δ) : mass (nbp y hδ) = 1 := by
  have h := nbp_int (fun _ => 1) y hδ
  simp only [one_mul, av] at h
  exact h.trans (div_self bumpMass_pos.ne')

theorem ctr_int {f : ℂ → ℝ} (hf : Continuous f) (φ : TestC) :
    ∫ z, f z * (ctr φ).1 z = (∫ z, f z * φ z) - mass φ * ∫ z, f z * unitTest ⊤ z := by
  have hi : ∀ ψ : TestC, Integrable fun z => f z * ψ z := fun ψ =>
    (hf.mul ψ.continuous).integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
  rw [← integral_const_mul, ← integral_sub (hi φ) ((hi (unitTest ⊤)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show f z * (φ z - mass φ * unitTest ⊤ z) = _
  ring

/-- The unit bump against the unit test. -/
theorem unit_step : ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ ZT, (av f 0 1 - bumpMass * ∫ z, f z * unitTest ⊤ z) ^ 2 ≤ C * gradEnergy f := by
  obtain ⟨C, hC, hC'⟩ := local_sub (unitTest ⊤) (N25_2Pin.mass_unitTest top_ne) 1
  set V := ∫ z in closedBall (0 : ℂ) 1, radProf 1 z ^ 2 with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  refine ⟨C * V, by positivity, fun f hf => ?_⟩
  set c := ∫ z, f z * unitTest ⊤ z with hc
  have hfc : Continuous f := hf.1.continuous
  have hrc : Continuous (radProf 1) := (contDiff_radProf 1).continuous
  have e1 : av f 0 1 - bumpMass * c = ∫ z in closedBall (0 : ℂ) 1, radProf 1 z * (f z - c) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [radProf_one_eq_zero hz, zero_mul]]
    have h1 : ∀ z, radProf 1 z * (f z - c) = f z * radProf 1 z - c * radProf 1 z := fun z => by ring
    simp_rw [h1]
    rw [integral_sub (integrable_mul_radProf hfc) (integrable_radProf_one.const_mul c), integral_const_mul,
      integral_radProf_one]
    unfold av; simp only [zero_add, one_smul]; ring
  have hcp := isCompact_closedBall (0 : ℂ) 1
  have hg : Continuous fun z => f z - c := hfc.sub continuous_const
  have h2 := MarkovVer2.sq_integral_mul_le (μ := volume.restrict (closedBall (0 : ℂ) 1)) (f := fun z => f z - c)
    (ρ := radProf 1) ((show Continuous fun z => radProf 1 z ^ 2 from hrc.pow 2).continuousOn.integrableOn_compact hcp)
    ((show Continuous fun z => (f z - c) ^ 2 from hg.pow 2).continuousOn.integrableOn_compact hcp)
    ((show Continuous fun z => radProf 1 z * (f z - c) from hrc.mul hg).continuousOn.integrableOn_compact hcp)
  rw [e1]
  refine h2.trans ((mul_le_mul_of_nonneg_left (hC' f hf) hV0).trans_eq ?_)
  ring

/-- **The variance of a normalized bump.** -/
theorem bump_var : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ (y : ℂ) (δ : ℝ) (hδ : 0 < δ), ‖y‖ ≤ Real.exp T →
    Real.exp (-T) ≤ δ → δ ≤ Real.exp T → planeCov (ctr (nbp y hδ)).1 (ctr (nbp y hδ)).1 ≤ C * T := by
  obtain ⟨C₂, hC₂, hu⟩ := unit_step
  set m := bumpMass with hm
  set e := expNegInvGlue 1 with he
  have hm0 : 0 < m := bumpMass_pos
  have he0 : 0 ≤ e := expNegInvGlue.nonneg _
  have hπ := Real.pi_pos
  refine ⟨4 * (14 * π * m * e + C₂) / m ^ 2, by positivity, fun T hT y δ hδ hy h1 h2 => ?_⟩
  refine planeCov_le (ctr (nbp y hδ)).2 (by positivity) fun f hf => ?_
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hfs : HasCompactSupport f := hf.2.1
  set E := gradEnergy f with hE
  have hE0 : 0 ≤ E := by
    rw [hE]; unfold gradEnergy; positivity
  have hD : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * E := by
    rw [hE]; unfold gradEnergy; field_simp
  set R := Real.exp T with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hR1 : 1 ≤ R := Real.one_le_exp (by linarith)
  set c := ∫ z, f z * unitTest ⊤ z with hc
  have hmeE : 0 ≤ m * e * (2 * π * E) := by positivity
  have x1 := scale_est hf1 hfs y hδ h2
  have x2 := shift_est hf1 hfs 0 y hR0
  have x3 := scale_est hf1 hfs 0 one_pos hR1
  have x4 := hu f hf
  rw [hD] at x1 x2 x3
  have s1 : ∀ w : ℂ, 0 + R • w + y = y + R • w := fun w => by ring
  simp only [s1] at x2
  have l1 : Real.log (R / δ) ≤ 2 * T := by
    rw [Real.log_div hR0.ne' hδ.ne', hR, Real.log_exp]
    have := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at this; linarith
  have l3 : Real.log (R / 1) = T := by rw [div_one, hR, Real.log_exp]
  have b1 : (av f y R - av f y δ) ^ 2 ≤ 4 * T * (m * e * (2 * π * E)) := by
    refine x1.trans ?_
    calc 4 * (m * Real.log (R / δ) / 2) * (e * (2 * π * E))
        = 2 * Real.log (R / δ) * (m * e * (2 * π * E)) := by ring
      _ ≤ 2 * (2 * T) * (m * e * (2 * π * E)) := by gcongr
      _ = _ := by ring
  have b2 : (av f y R - av f 0 R) ^ 2 ≤ T * (m * e * (2 * π * E)) := by
    refine x2.trans ?_
    have hv : ‖y‖ ^ 2 * (R ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    calc 4 * (m / 2) * (‖y‖ ^ 2 * e * (R ^ 2)⁻¹ * (2 * π * E) / 2)
        = ‖y‖ ^ 2 * (R ^ 2)⁻¹ * (m * e * (2 * π * E)) := by ring
      _ ≤ T * (m * e * (2 * π * E)) := by gcongr; exact hv.trans hT
  have b3 : (av f 0 R - av f 0 1) ^ 2 ≤ 2 * T * (m * e * (2 * π * E)) := by
    refine x3.trans (le_of_eq ?_)
    rw [l3]; ring
  have b4 : (av f 0 1 - m * c) ^ 2 ≤ T * (C₂ * E) :=
    x4.trans (le_mul_of_one_le_left (by positivity) hT)
  have hi : ∫ z, f z * (ctr (nbp y hδ)).1 z = (av f y δ - m * c) / m := by
    rw [ctr_int hf.1.continuous, nbp_int, mass_nbp, ← hm, ← hc, one_mul, sub_div, mul_div_cancel_left₀ _ hm0.ne']
  rw [hi, div_pow, div_le_iff₀ (by positivity)]
  have hs : (av f y δ - m * c) ^ 2 ≤ 4 * ((av f y R - av f y δ) ^ 2 + (av f y R - av f 0 R) ^ 2 +
      (av f 0 R - av f 0 1) ^ 2 + (av f 0 1 - m * c) ^ 2) := by
    set a := av f y R - av f y δ
    set b := av f y R - av f 0 R
    set d := av f 0 R - av f 0 1
    set g := av f 0 1 - m * c
    have : av f y δ - m * c = -a + b + d + g := by ring
    rw [this]
    nlinarith [sq_nonneg (-a - b), sq_nonneg (-a - d), sq_nonneg (-a - g), sq_nonneg (b - d), sq_nonneg (b - g),
      sq_nonneg (d - g)]
  refine hs.trans ?_
  have e2 : 4 * (14 * π * m * e + C₂) / m ^ 2 * T * E * m ^ 2 =
      4 * (4 * T * (m * e * (2 * π * E)) + T * (m * e * (2 * π * E)) + 2 * T * (m * e * (2 * π * E)) + T * (C₂ * E)) := by
    field_simp; ring
  rw [e2]
  linarith

end IGBlueprint.Lib.N30_2FinC1
