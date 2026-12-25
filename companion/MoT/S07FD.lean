import IGBlueprint.Lib.N20_0Density
import MoT.S07FA

/-! # S07F, file D: symmetry of the generator for the stationary density, and density of the polynomials of `cos (x/2)` -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0
open scoped Real ENNReal

namespace MoT.S07F

/-- The polynomial `p` read at `cos (y/2)`. -/
def obs (p : Polynomial ℝ) (y : ℝ) : ℝ := p.eval (Real.cos (y / 2))

theorem continuous_obs (p : Polynomial ℝ) : Continuous (obs p) := by unfold obs; fun_prop

theorem obs_bdd (p : Polynomial ℝ) : ∃ C, 0 ≤ C ∧ ∀ y, |obs p y| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) p.continuous.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 (by norm_num)), fun y => hC _ (Real.cos_mem_Icc _)⟩

/-- Its derivative. -/
def obs' (p : Polynomial ℝ) (y : ℝ) : ℝ := p.derivative.eval (Real.cos (y / 2)) * (-Real.sin (y / 2) / 2)

theorem hasDerivAt_obs (p : Polynomial ℝ) (y : ℝ) : HasDerivAt (obs p) (obs' p y) y := by
  have h1 : HasDerivAt (fun y : ℝ => Real.cos (y / 2)) (-Real.sin (y / 2) / 2) y :=
    (((hasDerivAt_id y).div_const 2).cos).congr_deriv (by simp only [id]; ring)
  exact (p.hasDerivAt _).comp y h1

/-- Its second derivative. -/
def obs'' (p : Polynomial ℝ) (y : ℝ) : ℝ :=
  p.derivative.derivative.eval (Real.cos (y / 2)) * (-Real.sin (y / 2) / 2) * (-Real.sin (y / 2) / 2) +
    p.derivative.eval (Real.cos (y / 2)) * (-Real.cos (y / 2) / 4)

theorem hasDerivAt_obs' (p : Polynomial ℝ) (y : ℝ) : HasDerivAt (obs' p) (obs'' p y) y :=
  ((hasDerivAt_obs p.derivative y).mul ((((hasDerivAt_id y).div_const 2).sin).neg.div_const 2)).congr_deriv
    (by simp only [obs'', obs', obs, id, Pi.neg_apply]; ring)

theorem gen_obs {k w : ℝ} (p : Polynomial ℝ) {y : ℝ} (hy : Real.sin (y / 2) ≠ 0) :
    k / 2 * obs'' p y + w / 2 * Real.cot (y / 2) * obs' p y = obs (gen k w p) y := by
  have h := Real.sin_sq_add_cos_sq (y / 2)
  have h1 : Real.cot (y / 2) * Real.sin (y / 2) = Real.cos (y / 2) := by
    rw [Real.cot_eq_cos_div_sin]; field_simp
  simp only [obs, obs', obs'', gen_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_one]
  linear_combination (-w / 4 * p.derivative.eval (Real.cos (y / 2))) * h1 +
    (k / 8 * p.derivative.derivative.eval (Real.cos (y / 2))) * h

/-- The generator is symmetric for the stationary density. -/
theorem symm_density {k w : ℝ} (hk : 0 < k) (hw : 0 < w) (p q : Polynomial ℝ) :
    ∫ x in Ioo 0 (2 * π), gapDensity k (w - 2) 0 x * (obs (gen k w p) x * obs q x - obs p x * obs (gen k w q) x) = 0 := by
  have hρ : -2 < w - 2 := by linarith
  have hD := continuous_gapDensity (μ := 0) hk hρ
  let H (x : ℝ) := gapDensity k (w - 2) 0 x * (k / 2 * (obs' p x * obs q x - obs p x * obs' q x))
  have hc' (p : Polynomial ℝ) : Continuous (obs' p) := by unfold obs'; fun_prop
  have hHc : Continuous H := hD.mul (continuous_const.mul (((hc' p).mul (continuous_obs q)).sub ((continuous_obs p).mul (hc' q))))
  have hder (x : ℝ) (hx : x ∈ Ioo 0 (2 * π)) : HasDerivAt H
      (gapDensity k (w - 2) 0 x * (obs (gen k w p) x * obs q x - obs p x * obs (gen k w q) x)) x := by
    have hs : Real.sin (x / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'
    refine ((hasDerivAt_gapDensity hk hx).mul ((((hasDerivAt_obs' p x).mul (hasDerivAt_obs q x)).sub
      ((hasDerivAt_obs p x).mul (hasDerivAt_obs' q x))).const_mul (k / 2))).congr_deriv ?_
    rw [← gen_obs p hs, ← gen_obs q hs]
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  have hcont : Continuous fun x => gapDensity k (w - 2) 0 x * (obs (gen k w p) x * obs q x - obs p x * obs (gen k w q) x) :=
    hD.mul (((continuous_obs _).mul (continuous_obs _)).sub ((continuous_obs _).mul (continuous_obs _)))
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2π hHc.continuousOn hder (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le h2π, integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  have h0 (p : Polynomial ℝ) : obs' p 0 = 0 := by simp [obs']
  have h1 (p : Polynomial ℝ) : obs' p (2 * π) = 0 := by simp [obs']
  simp [H, h0, h1]

/-- Integrals against the stationary law. -/
theorem integral_gapLaw {k w : ℝ} (hk : 0 < k) (hw : 0 < w) :
    ∃ c : ℝ, ∀ f : ℝ → ℝ, ∫ x, f x ∂gapLaw k (w - 2) 0 = c * ∫ x in Ioo 0 (2 * π), gapDensity k (w - 2) 0 x * f x := by
  have hD := continuous_gapDensity (μ := 0) hk (show -2 < w - 2 by linarith)
  refine ⟨((weight (volume.restrict (Ioo 0 (2 * π))) (gapDensity k (w - 2) 0) univ)⁻¹).toReal, fun f => ?_⟩
  unfold gapLaw IGBlueprint.normalize
  rw [integral_smul_measure, smul_eq_mul]
  congr 1
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul hD.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (gapDensity_pos k (w - 2) 0 hx).le, smul_eq_mul]

/-- Eigenvectors with different eigenvalues are orthogonal. -/
theorem orthogonal {k w : ℝ} (hk : 0 < k) (hw : 0 < w) {p q : Polynomial ℝ} {a b : ℝ} (hp : gen k w p = -a • p)
    (hq : gen k w q = -b • q) (hab : a ≠ b) : ∫ x, obs p x * obs q x ∂gapLaw k (w - 2) 0 = 0 := by
  obtain ⟨c, hc⟩ := integral_gapLaw hk hw
  have h := symm_density hk hw p q
  have e : ∀ x, gapDensity k (w - 2) 0 x * (obs (gen k w p) x * obs q x - obs p x * obs (gen k w q) x) =
      (b - a) * (gapDensity k (w - 2) 0 x * (obs p x * obs q x)) := fun x => by
    rw [hp, hq]; simp only [obs, Polynomial.eval_smul, smul_eq_mul]; ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  rw [hc, (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab.symm), mul_zero]

/-- Polynomials of `cos (y/2)` suffice to test an integral with a bounded weight. -/
theorem dens {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h1 h2 Z1 Z2 : Ω → ℝ}
    (hm1 : Measurable h1) (hm2 : Measurable h2) (hZ1 : Measurable Z1) (hZ2 : Measurable Z2) {M : ℝ}
    (hb1 : ∀ ω, |h1 ω| ≤ M) (hb2 : ∀ ω, |h2 ω| ≤ M) (hI1 : ∀ᵐ ω ∂P, Z1 ω ∈ Icc 0 (2 * π)) (hI2 : ∀ᵐ ω ∂P, Z2 ω ∈ Icc 0 (2 * π))
    (h : ∀ p, ∫ ω, h1 ω * obs p (Z1 ω) ∂P = ∫ ω, h2 ω * obs p (Z2 ω) ∂P) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hfb : ∀ y, |f y| ≤ C) :
    ∫ ω, h1 ω * f (Z1 ω) ∂P = ∫ ω, h2 ω * f (Z2 ω) ∂P := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb1 ω₀)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun z => f (2 * Real.arccos z))
    (hf.comp (continuous_const.mul Real.continuous_arccos)).continuousOn (ε / (2 * (M + 1))) (by positivity)
  have hp' (y : ℝ) (hy : y ∈ Icc 0 (2 * π)) : |f y - obs p y| ≤ ε / (2 * (M + 1)) := by
    have h := hp (Real.cos (y / 2)) (Real.cos_mem_Icc _)
    rw [Real.arccos_cos (by linarith [hy.1]) (by linarith [hy.2]), show 2 * (y / 2) = y by ring] at h
    rw [abs_sub_comm]
    exact h.le
  obtain ⟨Cp, -, hCp⟩ := obs_bdd p
  have key {g Z : Ω → ℝ} (hg : Measurable g) (hZ : Measurable Z) (hgb : ∀ ω, |g ω| ≤ M) (hI : ∀ᵐ ω ∂P, Z ω ∈ Icc 0 (2 * π)) :
      |∫ ω, g ω * f (Z ω) ∂P - ∫ ω, g ω * obs p (Z ω) ∂P| ≤ ε / 2 := by
    have i1 : Integrable (fun ω => g ω * f (Z ω)) P := Integrable.of_bound (hg.mul (hf.measurable.comp hZ)).aestronglyMeasurable
      (M * C) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hgb ω) (hfb _) (abs_nonneg _) hM)
    have i2 : Integrable (fun ω => g ω * obs p (Z ω)) P := Integrable.of_bound
      (hg.mul ((continuous_obs p).measurable.comp hZ)).aestronglyMeasurable (M * Cp) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hgb ω) (hCp _) (abs_nonneg _) hM)
    rw [← integral_sub i1 i2]
    have h3 := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => g ω * f (Z ω) - g ω * obs p (Z ω)) (C := M * (ε / (2 * (M + 1)))) (by
      filter_upwards [hI] with ω hω
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hgb ω) (hp' _ hω) (abs_nonneg _) hM)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h3
    refine h3.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have k1 := abs_le.1 (key hm1 hZ1 hb1 hI1)
  have k2 := abs_le.1 (key hm2 hZ2 hb2 hI2)
  rw [h p] at k1
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

end MoT.S07F
