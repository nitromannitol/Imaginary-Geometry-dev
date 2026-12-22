import IGBlueprint.Lib.N21_3FinCalc
import IGBlueprint.Lib.N21_3FinExt

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # Node 21.3: generators along the ray and the Itô identities of `sg` -/

namespace IGBlueprint.Lib.N21_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.Semimart

/-- The generator of `F` along the ray. -/
def gen (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (v : ℝ) (e : PlaneRay) : ℝ :=
  fderiv ℝ F (Yv p v e) (dY p v e) +
    (1 / 2) * fderiv ℝ (fderiv ℝ F) (Yv p v e) (uY v e) (uY v e)

/-- The derivative of `F` in the bracket direction along the ray. -/
def dir (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (v : ℝ) (e : PlaneRay) : ℝ :=
  fderiv ℝ F (Yv p v e) (uY v e)

theorem continuous_Yv (p : Seed) (e : PlaneRay) : Continuous fun v => Yv p v e := by
  refine continuous_pi fun i => ?_
  have h := continuous_sg p e
  fin_cases i
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem continuous_dY (p : Seed) (e : PlaneRay) : Continuous fun v => dY p v e := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun v => sg p v e + Kco p * cis (rU v e) :=
    (continuous_sg p e).add (continuous_const.mul (continuous_cis.comp (continuous_rU e)))
  fin_cases i
  · exact (Complex.continuous_re.comp h).neg
  · exact (Complex.continuous_im.comp h).neg

theorem continuous_uY (e : PlaneRay) : Continuous fun v => uY v e := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (Real.continuous_sin.comp (continuous_rU e)).neg
  · exact Real.continuous_cos.comp (continuous_rU e)

theorem continuous_gen (p : Seed) {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (e : PlaneRay) :
    Continuous fun v => gen p F v e := by
  have h1 : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (show 2 + 1 ≤ (3 : WithTop ℕ∞) by norm_num)).continuous_fderiv (by norm_num)
  have hY := continuous_Yv p e
  exact ((h1.comp hY).clm_apply (continuous_dY p e)).add (continuous_const.mul
    (((h2.comp hY).clm_apply (continuous_uY e)).clm_apply (continuous_uY e)))

theorem continuous_dir (p : Seed) {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (e : PlaneRay) :
    Continuous fun v => dir p F v e :=
  ((hF.continuous_fderiv (by norm_num)).comp (continuous_Yv p e)).clm_apply (continuous_uY e)

/-- Path integrals of the generator in real time. -/
theorem integral_itoGen_path (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (S : ℝ) {T r : ℝ≥0} (hr : r ≤ T)
    (e : PlaneRay) :
    ∫ u in (0 : ℝ)..r, itoGen F (Yv p (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) e)
        (fun i => trunc T (fun v => dY p (pt S v) e i) u)
        (fun i j => trunc T (fun v => uY (pt S v) e i * uY (pt S v) e j) u) =
      ∫ v in S..(S + r), gen p F v e := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := (r : ℝ))
    (fun v => gen p F v e) S
  rw [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le r.coe_nonneg] at hu
  have huT : u ≤ T := hu.2.trans (NNReal.coe_le_coe.2 hr)
  rw [itoGen_trunc _ _ (fun v => dY p (pt S v) e) (fun v => uY (pt S v) e)]
  unfold trunc
  rw [ite_eq_left huT, Real.coe_toNNReal _ hu.1, min_eq_left huT]
  beta_reduce
  rw [pt_of_nonneg S hu.1]
  rfl

theorem integral_brGen_path (p : Seed) (F : (Fin 2 → ℝ) → ℝ) (S : ℝ) {T r : ℝ≥0} (hr : r ≤ T)
    (e : PlaneRay) :
    ∫ u in (0 : ℝ)..r, brGen F F (Yv p (S + min ((u.toNNReal : ℝ≥0) : ℝ) T) e)
        (fun i j => trunc T (fun v => uY (pt S v) e i * uY (pt S v) e j) u) =
      ∫ v in S..(S + r), dir p F v e ^ 2 := by
  have h := intervalIntegral.integral_comp_add_left (a := 0) (b := (r : ℝ))
    (fun v => dir p F v e ^ 2) S
  rw [add_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le r.coe_nonneg] at hu
  have huT : u ≤ T := hu.2.trans (NNReal.coe_le_coe.2 hr)
  rw [brGen_trunc _ _ _ (fun v => uY (pt S v) e)]
  unfold trunc
  rw [ite_eq_left huT, Real.coe_toNNReal _ hu.1, min_eq_left huT, sq]
  beta_reduce
  rw [pt_of_nonneg S hu.1]
  rfl

section Ito

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
include hJ

/-- **Itô's formula in mean.** -/
theorem ito_mean {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (S : ℝ) (T : ℝ≥0) :
    ∫ x : PlanePair p, (F (Yv p (S + T) x.1) - F (Yv p S x.1) -
      ∫ v in S..(S + T), gen p F v x.1) ∂J = 0 := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨M, K, h⟩ := ito_sg hJ S T
  have key := h.integral_mul_ito_eq_zero_smooth hF (zero_le : (0 : ℝ≥0) ≤ T)
    (ξ := fun _ => 1) stronglyMeasurable_const (fun _ => by simp)
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [one_mul, NNReal.coe_zero]
  rw [integral_itoGen_path p F S le_rfl x.1, min_self, min_eq_left T.coe_nonneg, add_zero]

/-- **The isometry up to a stopping time.** -/
theorem ito_l2 {F : (Fin 2 → ℝ) → ℝ} (hF : ContDiff ℝ 3 F) (S : ℝ) (T : ℝ≥0)
    {τ : PlanePair p → ℝ≥0}
    (hτ : IsStoppingTime (recFrom J p.ρ S) (fun x => ((τ x : ℝ≥0) : WithTop ℝ≥0)))
    (hτT : ∀ x, τ x ≤ T) :
    ∫ x : PlanePair p, (F (Yv p (S + τ x) x.1) - F (Yv p S x.1) -
      ∫ v in S..(S + τ x), gen p F v x.1) ^ 2 ∂J =
        ∫ x : PlanePair p, (∫ v in S..(S + τ x), dir p F v x.1 ^ 2) ∂J := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨M, K, h⟩ := ito_sg hJ S T
  have key := l2_stop h hτ hτT (fun u x y => psd_rank (fun r => uY (pt S r) x.1) T u y) hF
  have e1 : ∀ x : PlanePair p, min ((τ x : ℝ≥0) : ℝ) T = τ x := fun x =>
    min_eq_left (NNReal.coe_le_coe.2 (hτT x))
  have e2 := fun x : PlanePair p => integral_itoGen_path p F S (hτT x) x.1
  have e3 := fun x : PlanePair p => integral_brGen_path p F S (hτT x) x.1
  simp only [e1, e2, e3, NNReal.coe_zero, min_eq_left T.coe_nonneg, add_zero] at key
  exact key

end Ito

/-! ### The drift of the squared half-gap -/

/-- The half-gap sine. -/
def hs (v : ℝ) (e : PlaneRay) : ℝ := Real.sin (rX v e / 2)

theorem hs_nonneg (v : ℝ) (e : PlaneRay) : 0 ≤ hs v e :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(rX_mem v e).1]) (by linarith [(rX_mem v e).2])

theorem hs_le_one (v : ℝ) (e : PlaneRay) : hs v e ≤ 1 := Real.sin_le_one _

theorem continuous_hs (e : PlaneRay) : Continuous fun v => hs v e :=
  Real.continuous_sin.comp ((continuous_rX e).div_const 2)

theorem sin_eq (v : ℝ) (e : PlaneRay) :
    Real.sin (rX v e) = 2 * hs v e * Real.cos (rX v e / 2) := by
  have := Real.sin_two_mul (rX v e / 2)
  rwa [show 2 * (rX v e / 2) = rX v e by ring] at this

theorem cco_pos {p : Seed} (hp : p.good) : 0 < cco p := by
  have := Real.sqrt_pos.2 hp.1
  unfold cco; positivity

theorem A_eq {p : Seed} (hp : p.good) : p.A = dco p - 2 * cco p + 1 / (2 * cco p) := by
  have hq := Real.sqrt_pos.2 hp.1
  have h2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hp.1.le
  have hpi := Real.pi_pos
  unfold Seed.A Seed.σ Seed.r chi lam fullTurn QuantumZipper.chiC InteractingSLE.sleLambda dco cco
  field_simp
  ring

/-- **The drift of `sin² (X/2)`.** -/
theorem bet_eq {p : Seed} (hp : p.good) (hk : kap p ≠ 0) (v : ℝ) (e : PlaneRay) :
    bet p v e = dco p / cco p + 1 / (4 * cco p ^ 2) - (2 + p.A / cco p) * hs v e ^ 2 +
      p.b / (2 * cco p) * Real.sin (rX v e) := by
  have hc := (cco_pos hp).ne'
  have hu : uco p ≠ 0 := by
    intro h; exact hk (by simp [kap, h])
  have hr : ∀ w : ℝ, (cis w).re = Real.cos w := fun w => Complex.exp_ofReal_mul_I_re w
  have him : ∀ w : ℝ, (cis w).im = Real.sin w := fun w => Complex.exp_ofReal_mul_I_im w
  have hK : (Kco p).re = p.A ∧ (Kco p).im = p.b := by simp [Kco]
  have h0 : dY p v e 0 = -(Yv p v e 0 + (p.A * Real.cos (rU v e) - p.b * Real.sin (rU v e))) := by
    show -(sg p v e + Kco p * cis (rU v e)).re = _
    rw [Complex.add_re, Complex.mul_re, hK.1, hK.2, hr, him]; rfl
  have h1 : dY p v e 1 = -(Yv p v e 1 + (p.A * Real.sin (rU v e) + p.b * Real.cos (rU v e))) := by
    show -(sg p v e + Kco p * cis (rU v e)).im = _
    rw [Complex.add_im, Complex.mul_im, hK.1, hK.2, hr, him]; rfl
  have hn := normSq_Yv p v e
  have hd : dt2 (Yv p v e) (dY p v e) = -(dco p ^ 2 - kap p * hs v e ^ 2) -
      p.A * (dco p - 2 * uco p * hs v e ^ 2) - p.b * uco p * Real.sin (rX v e) := by
    have h2 : Real.cos (rX v e) = 1 - 2 * hs v e ^ 2 := by
      have h3 := Real.cos_sq (rX v e / 2)
      rw [show 2 * (rX v e / 2) = rX v e by ring] at h3
      have h4 := Real.sin_sq_add_cos_sq (rX v e / 2)
      unfold hs; linarith
    have h5 := Real.sin_sq_add_cos_sq (rU v e)
    have e1 : Yv p v e 0 * Real.cos (rU v e) + Yv p v e 1 * Real.sin (rU v e) =
        dco p - 2 * uco p * hs v e ^ 2 := by
      have : dco p - 2 * uco p * hs v e ^ 2 = cco p + uco p * Real.cos (rX v e) := by
        rw [h2, dco_eq]; ring
      rw [this, Yv_zero, Yv_one, Real.cos_add, Real.sin_add]
      linear_combination (cco p + uco p * Real.cos (rX v e)) * h5
    have e2 := dt2_uY (p := p) v e
    have e2' : -(Yv p v e 0 * Real.sin (rU v e)) + Yv p v e 1 * Real.cos (rU v e) =
        uco p * Real.sin (rX v e) := by
      rw [← e2]; simp [dt2, uY]
    unfold dt2
    rw [h0, h1]
    unfold hs at *
    linear_combination -hn - p.A * e1 - p.b * e2'
  have hd1 := dco_eq p
  unfold bet
  rw [hd, A_eq hp, hd1]
  unfold kap
  field_simp
  ring

end IGBlueprint.Lib.N21_3Fin
