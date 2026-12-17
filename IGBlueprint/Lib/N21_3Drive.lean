import IGBlueprint.Lib.N21_3LoewCoef

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory Complex
open scoped NNReal Real

/-! # Node 21.3: the coefficient equation in the plane driver (IG.tex (first))

The inward driver at base time `s` is `W_u = w_s − (U_{s+u} − U_s)` with `w_s = −fracTurn U_s`, so
`cis(−W_u) = cis U_{s+u}`. With `kCoef_add_integral` this gives, along a ray generated up to `T`,
`k_t − k_s = ∫_s^t 2 eᵛ cis U_v dv` for `s ≤ t ≤ T` (`kCoef_sub_eq_integral`), i.e.
`k̇_t = 2 eᵗ W_t` with `W = cis U`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

theorem cis_fracTurn' (x : ℝ) : cis (fracTurn x) = cis x := by
  have h := Complex.norm_mul_exp_arg_mul_I (cis x)
  rw [Lib.norm_cis, Complex.ofReal_one, one_mul] at h
  exact h

/-- **The inward driver in the plane driver.** -/
theorem cis_neg_inward (a : PlaneRay) (s : ℝ) (u : ℝ≥0) :
    cis (-(a.inward s).W u) = cis (a.U (s + u)) := by
  have hW : (a.inward s).W u = -fracTurn (a.U s) - (a.U (s + u) - a.U s) := rfl
  have h1 := cis_fracTurn' (a.U s)
  simp only [cis] at h1 ⊢
  rw [hW, show ((-(-fracTurn (a.U s) - (a.U (s + u) - a.U s)) : ℝ) : ℂ) * I =
    (fracTurn (a.U s) : ℂ) * I + ((a.U (s + u) : ℂ) * I - (a.U s : ℂ) * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_sub, h1]
  field_simp [Complex.exp_ne_zero]

/-- **The Loewner equation of the coefficient** (IG.tex (first)): `k̇ = 2 eᵗ cis U`. -/
theorem kCoef_sub_eq_integral {a : PlaneRay} {T : ℝ} (hg : a.geometricTo T) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) :
    kCoef a t = kCoef a s + ∫ v in s..t, 2 * (Real.exp v : ℂ) * cis (a.U v) := by
  obtain ⟨-, hU, -, hgen⟩ := hg
  set τ : ℝ≥0 := (t - s).toNNReal with hτ
  have hτt : s + (τ : ℝ) = t := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hs : a.atTip s := (hgen s (hst.trans htT)).2.1
  have hgen' : ∀ u : ℝ≥0, u ≤ τ → a.atTip (s + u) ∧ a.step s u := by
    intro u hu
    have hsu : s + (u : ℝ) ≤ T := by
      have : (u : ℝ) ≤ τ := hu
      linarith
    exact ⟨(hgen _ hsu).2.1, (hgen s (hst.trans htT)).2.2.2 u hsu⟩
  have hW : ContinuousOn (fun r : ℝ => (a.inward s).W r.toNNReal) (Icc 0 (τ : ℝ)) := by
    have hc : ContinuousOn (fun r : ℝ => a.U (s + (r.toNNReal : ℝ))) (Icc 0 (τ : ℝ)) := by
      refine hU.comp (continuous_const.add (continuous_subtype_val.comp
        continuous_real_toNNReal)).continuousOn fun r hr => ?_
      show s + (r.toNNReal : ℝ) ≤ T
      rw [Real.coe_toNNReal _ hr.1]; linarith [hr.2]
    exact continuousOn_const.sub (hc.sub continuousOn_const)
  have h := kCoef_add_integral hs hgen' hW (le_refl τ)
  rw [hτt] at h
  have e : (Real.exp s : ℂ) * (∫ u in (0 : ℝ)..τ, 2 * (Real.exp u : ℂ) *
      cis (-(a.inward s).W u.toNNReal)) = ∫ v in s..t, 2 * (Real.exp v : ℂ) * cis (a.U v) := by
    have hc := intervalIntegral.integral_comp_add_left
      (fun v => 2 * (Real.exp v : ℂ) * cis (a.U v)) s (a := 0) (b := (τ : ℝ))
    rw [add_zero, hτt] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le τ.coe_nonneg] at hu
    rw [cis_neg_inward, Real.coe_toNNReal _ hu.1, Real.exp_add]
    push_cast; ring
  rw [h, e]

/-- **The coefficient grows at most like `2eᵗ`.** -/
theorem norm_kCoef_sub_le {a : PlaneRay} {T : ℝ} (hg : a.geometricTo T) {s t : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) : ‖kCoef a t - kCoef a s‖ ≤ 2 * (Real.exp t - Real.exp s) := by
  rw [kCoef_sub_eq_integral hg hst htT, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le hst (g := fun v => 2 * Real.exp v)
    (Eventually.of_forall fun v _ => ?_)
    ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)).trans (le_of_eq ?_)
  · rw [norm_mul, norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos v)]
  · rw [intervalIntegral.integral_const_mul, integral_exp]

/-- **The linear coefficient is bounded by the driver terms and `k`.** -/
theorem norm_first_le {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (p : Seed) :
    ‖deriv (firstH e p s) 0 * deriv (cInv e s) 0‖ ≤
      2 * Real.exp s * (|1 / Real.sqrt p.q| + |p.ρ / (2 * Real.sqrt p.q)|) +
        ‖(p.A : ℂ) + I * p.b‖ * ‖kCoef e s‖ := by
  have h := first_eq hf p
  have hI : ‖deriv (firstH e p s) 0 * deriv (cInv e s) 0‖ =
      ‖I * (deriv (firstH e p s) 0 * deriv (cInv e s) 0)‖ := by
    rw [norm_mul I, Complex.norm_I, one_mul]
  rw [hI, h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
  rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos s)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · rw [norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]

end IGBlueprint.Lib.N21_3
