import IGBlueprint.Lib.N21_1PairVector

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Two solutions of the same one-sided vector window with arbitrary
initial states are Lipschitz in those states, as long as they use the
same driving path. The constant is deterministic and independent of
how often the smaller gap touches zero. -/
theorem bessel_vector_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ≥0} {p : ℝ} (hp : 0 ≤ p) (a : E)
    {G : ℝ × E → ℝ} {H : ℝ × E → E} {L₁ L₂ : ℝ≥0}
    (hG : LipschitzWith L₁ G) (hH : LipschitzWith L₂ H)
    {U V : ℝ≥0 → ℝ × E} (hU : Continuous U) (hV : Continuous V)
    {B : ℝ≥0 → ℝ} {N : ℝ≥0 → E}
    (hUi : IntervalIntegrable (fun u : ℝ => ((U u.toNNReal).1)⁻¹) volume 0 T)
    (hVi : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T)
    (hUp : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < (U u.toNNReal).1)
    (hVp : ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), 0 < (V u.toNNReal).1)
    (hU₁ : ∀ t ≤ T, (U t).1 = (U 0).1 + B t +
      p * (∫ u in (0 : ℝ)..t, ((U u.toNNReal).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (U u.toNNReal))
    (hV₁ : ∀ t ≤ T, (V t).1 = (V 0).1 + B t +
      p * (∫ u in (0 : ℝ)..t, ((V u.toNNReal).1)⁻¹) + ∫ u in (0 : ℝ)..t, G (V u.toNNReal))
    (hU₂ : ∀ t ≤ T, (U t).2 = (U 0).2 + N t + ((U t).1-(U 0).1) • a +
      ∫ u in (0 : ℝ)..t, H (U u.toNNReal))
    (hV₂ : ∀ t ≤ T, (V t).2 = (V 0).2 + N t + ((V t).1-(V 0).1) • a +
      ∫ u in (0 : ℝ)..t, H (V u.toNNReal)) :
    ∀ t ≤ T, ‖U t-V t‖ ≤ (1+2*‖a‖)*‖U 0-V 0‖ *
      Real.exp ((1+(1+‖a‖)*(L₁:ℝ)+(L₂:ℝ))*(t:ℝ)) := by
  let D (t : ℝ) := ‖U t.toNNReal-V t.toNNReal‖
  let K : ℝ := 1+(1+‖a‖)*(L₁:ℝ)+(L₂:ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hDc : Continuous D := ((hU.comp continuous_real_toNNReal).sub
    (hV.comp continuous_real_toNNReal)).norm
  have hD0 : 0 ≤ D 0 := norm_nonneg _
  have hdx (t : ℝ≥0) (ht : t ≤ T) : |(U t).1-(V t).1| ≤ |(U 0).1-(V 0).1| +
      (L₁:ℝ) * ∫ u in (0 : ℝ)..t, D u := by
    have hcmp := forced_bessel_comparison hp hU.fst hV.fst (hG.continuous.comp hU)
      (hG.continuous.comp hV) hUi hVi hUp hVp hU₁ hV₁ t ht
    refine hcmp.trans (add_le_add_right ?_ _)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on t.2
      (((hG.continuous.comp hU).comp continuous_real_toNNReal |>.sub
        ((hG.continuous.comp hV).comp continuous_real_toNNReal)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hDc).intervalIntegrable _ _)
    intro u _
    simpa only [D,dist_eq_norm,Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply,Pi.mul_apply] using hG.dist_le_mul (U u.toNNReal) (V u.toNNReal)
  have hb (t : ℝ≥0) (ht : t ≤ T) : ‖U t-V t‖ ≤ (1+2*‖a‖)*‖U 0-V 0‖ +
      K * ∫ u in (0 : ℝ)..t, D u := by
    let I := ∫ u in (0 : ℝ)..t, D u
    have hI : 0 ≤ I := intervalIntegral.integral_nonneg t.2 fun _ _ => norm_nonneg _
    have hx := hdx t ht
    have hinit := (norm_prod_le_iff.1 (le_refl ‖U 0-V 0‖))
    change |(U 0).1-(V 0).1| ≤ ‖U 0-V 0‖ ∧ ‖(U 0).2-(V 0).2‖ ≤ ‖U 0-V 0‖ at hinit
    have he : (U t).2-(V t).2 =
        ((U 0).2-(V 0).2) + (((U t).1-(V t).1)-((U 0).1-(V 0).1)) • a +
        ((∫ u in (0 : ℝ)..t, H (U u.toNNReal))-(∫ u in (0 : ℝ)..t, H (V u.toNNReal))) := by
      rw [show (U t).2 = _ from hU₂ t ht,show (V t).2 = _ from hV₂ t ht]
      simp only [sub_smul]
      abel
    have hHI := integral_lipschitz_norm hH (hU.comp continuous_real_toNNReal)
      (hV.comp continuous_real_toNNReal) (show 0 ≤ (t:ℝ) from t.2)
    have hY : ‖(U t).2-(V t).2‖ ≤ (1+2*‖a‖)*‖U 0-V 0‖ +
        (‖a‖*(L₁:ℝ)+(L₂:ℝ))*I := by
      rw [he]
      refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hsub := abs_sub ((U t).1-(V t).1) ((U 0).1-(V 0).1)
      have hmul := mul_le_mul_of_nonneg_right hsub (norm_nonneg a)
      have hmul₂ := mul_le_mul_of_nonneg_right hx (norm_nonneg a)
      have hmul₀ := mul_le_mul_of_nonneg_right hinit.1 (norm_nonneg a)
      change ‖(∫ u in (0 : ℝ)..t, H (U u.toNNReal))-(∫ u in (0 : ℝ)..t, H (V u.toNNReal))‖ ≤ (L₂:ℝ)*I at hHI
      change |(U t).1-(V t).1| ≤ |(U 0).1-(V 0).1|+(L₁:ℝ)*I at hx
      nlinarith [hinit.2]
    rw [norm_prod_le_iff]
    constructor
    · change |(U t).1-(V t).1| ≤ _
      have hcoef : (L₁:ℝ) ≤ K := by
        change (L₁:ℝ) ≤ 1+(1+‖a‖)*(L₁:ℝ)+(L₂:ℝ)
        have h1 : 0 ≤ (L₁:ℝ) := L₁.2
        have h2 : 0 ≤ (L₂:ℝ) := L₂.2
        have h3 : 0 ≤ ‖a‖*(L₁:ℝ) := mul_nonneg (norm_nonneg a) h1
        linarith
      have hinit' : |(U 0).1-(V 0).1| ≤ (1+2*‖a‖)*‖U 0-V 0‖ :=
        hinit.1.trans (by nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (U 0-V 0))])
      exact hx.trans (add_le_add hinit' (mul_le_mul_of_nonneg_right hcoef hI))
    · change ‖(U t).2-(V t).2‖ ≤ _
      have hcoef : ‖a‖*(L₁:ℝ)+(L₂:ℝ) ≤ K := by
        change ‖a‖*(L₁:ℝ)+(L₂:ℝ) ≤ 1+(1+‖a‖)*(L₁:ℝ)+(L₂:ℝ)
        linarith [L₁.2]
      exact hY.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoef hI) _)
  intro t ht
  have h := N20_1V.gronwall_int hDc hK t.2 (fun _ _ => norm_nonneg _)
    (fun u hu => by
      have hh := hb u.toNNReal (Real.toNNReal_le_iff_le_coe.2 (hu.2.trans (NNReal.coe_le_coe.2 ht)))
      simpa only [D,Real.coe_toNNReal _ hu.1,Real.toNNReal_zero] using hh)
  have he : (t:ℝ).toNNReal = t := Real.toNNReal_coe
  have hd : D (t:ℝ) = ‖U t-V t‖ := congrArg (fun s : ℝ≥0 => ‖U s-V s‖) he
  calc
    ‖U t-V t‖ = D (t:ℝ) := hd.symm
    _ ≤ _ := h

end IGBlueprint.Lib.N21_1Pair
