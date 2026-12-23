import IGBlueprint.Lib.N72_3FinNulEsb
import IGBlueprint.Lib.N21_3Rec

/-!
# Node 72.3, `NullStep`: the length of the image of a short interval under the flow

`deriv_Ys`: the flow is differentiable in the start on the curves which keep away from the ends, with the derivative `exp (Dl …)`. `vol_img`: so the
length of the image is at most the integral of the derivative.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε : ℝ} {w w' : ℝ → ℝ}

/-- Two curves do not move apart. -/
theorem Ys_contr (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) : |Ys ε x w t - Ys ε y w t| ≤ |x - y| := by
  have hb := adm1 hε hεπ
  have h := N21_3.abs_sub_le_exp (b := gDrift 1 0 ε) (continuous_gDrift zero_le_one hε hεπ) (κ := 0) (T := t) (x := x) (y := y) le_rfl
    (continuousOn_pathSol (x := x) hb hw ht) (continuousOn_pathSol (x := y) hb hw ht) (fun r hr => pathSol_eq hb hw hr.1)
    (fun r hr => pathSol_eq hb hw hr.1) (fun r _ => N21_3.antitone_mul_le (antitone_gDrift zero_le_one hε hεπ.le) _ _) t ⟨ht, le_rfl⟩
  simpa [Ys] using h

theorem deriv_g {v : ℝ} (hε : 0 < ε) (hv : v ∈ Icc ε (2 * π - ε)) :
    HasDerivAt (fun v => Real.cot (v / 2)) (-(1 + gDrift 1 0 ε v ^ 2) / 2) v := by
  have hs : Real.sin (v / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1]) (by linarith [hv.2])).ne'
  refine (GapContraction.hasDerivAt_cot_half hs).congr_deriv ?_
  rw [gDrift_of_mem hv, Real.cot_eq_cos_div_sin]
  have := Real.sin_sq_add_cos_sq (v / 2)
  field_simp
  linear_combination this

/-- The second order bound for the drift. -/
theorem taylor_g (hε : 0 < ε) (hεπ : ε < π) : ∃ C, 0 ≤ C ∧ ∀ u ∈ Icc ε (2 * π - ε), ∀ v ∈ Icc ε (2 * π - ε),
    |gDrift 1 0 ε v - gDrift 1 0 ε u - -(1 + gDrift 1 0 ε u ^ 2) / 2 * (v - u)| ≤ C * |v - u| ^ 2 := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := adm1 hε hεπ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨M * K, by positivity, fun u hu v hv => ?_⟩
  set m := -(1 + gDrift 1 0 ε u ^ 2) / 2 with hm
  have hsub : uIcc u v ⊆ Icc ε (2 * π - ε) := uIcc_subset_Icc hu hv
  have h1 : ∀ z ∈ uIcc u v, HasDerivWithinAt (fun z => Real.cot (z / 2) - m * z) (-(1 + gDrift 1 0 ε z ^ 2) / 2 - m) (uIcc u v) z := fun z hz =>
    ((deriv_g hε (hsub hz)).sub (by simpa using (hasDerivAt_id z).const_mul m)).hasDerivWithinAt
  have h2 : ∀ z ∈ uIcc u v, ‖-(1 + gDrift 1 0 ε z ^ 2) / 2 - m‖ ≤ M * K * |v - u| := fun z hz => by
    have a1 := hK.dist_le_mul z u
    rw [Real.dist_eq, Real.dist_eq] at a1
    have a2 : |z - u| ≤ |v - u| := abs_sub_left_of_mem_uIcc hz
    have a3 := abs_le.1 (hM z)
    have a4 := abs_le.1 (hM u)
    rw [Real.norm_eq_abs, hm, show -(1 + gDrift 1 0 ε z ^ 2) / 2 - -(1 + gDrift 1 0 ε u ^ 2) / 2 =
      -((gDrift 1 0 ε z + gDrift 1 0 ε u) / 2) * (gDrift 1 0 ε z - gDrift 1 0 ε u) by ring, abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (a1.trans (mul_le_mul_of_nonneg_left a2 K.2)) (abs_nonneg _) hM0
  have h3 := (convex_uIcc u v).norm_image_sub_le_of_norm_hasDerivWithin_le h1 h2 left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3
  rw [gDrift_of_mem hu, gDrift_of_mem hv]
  calc |1 * Real.cot (v / 2) - 0 - (1 * Real.cot (u / 2) - 0) - m * (v - u)| = |Real.cot (v / 2) - m * v - (Real.cot (u / 2) - m * u)| := by
        congr 1; ring
    _ ≤ M * K * |v - u| * |v - u| := h3
    _ = _ := by ring

theorem Dl_low (hε : 0 < ε) (hεπ : ε < π) : ∃ L, 0 ≤ L ∧ ∀ (w : ℝ → ℝ), Continuous w → ∀ (x : ℝ) {t : ℝ}, 0 ≤ t → -(L * t) ≤ Dl ε x w t := by
  obtain ⟨-, M, hM⟩ := adm1 hε hεπ
  refine ⟨(1 + M ^ 2) / 2, by positivity, fun w hw x t ht => ?_⟩
  have hc : ContinuousOn (fun r => -(1 + gDrift 1 0 ε (Ys ε x w r) ^ 2) / 2) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    have h1 := (continuous_gDrift (a := 1) (m := 0) zero_le_one hε hεπ).comp_continuousOn ((Ys_cont hε hεπ x hw).mono (fun r hr => hr.1 : Icc 0 t ⊆ Ici 0))
    exact ((continuousOn_const.add (h1.pow 2)).neg).div_const 2
  have h2 := intervalIntegral.integral_mono_on (μ := volume) ht (f := fun _ => -((1 + M ^ 2) / 2)) intervalIntegrable_const hc.intervalIntegrable fun r _ => by
    have : gDrift 1 0 ε (Ys ε x w r) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
    show _ ≤ -(1 + gDrift 1 0 ε (Ys ε x w r) ^ 2) / 2
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  unfold Dl
  linarith

/-- **The derivative of the flow in the start.** -/
theorem deriv_Ys (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) {S : Set ℝ}
    (hS : ∀ x ∈ S, ∀ t ∈ Icc 0 T, Ys ε x w t ∈ Icc ε (2 * π - ε)) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (fun x => Ys ε x w T) (Real.exp (Dl ε x w T)) S x := by
  have hb := adm1 hε hεπ
  have hgc : Continuous (gDrift 1 0 ε) := continuous_gDrift zero_le_one hε hεπ
  obtain ⟨C, hC0, hC⟩ := taylor_g hε hεπ
  obtain ⟨L, hL0, hL⟩ := Dl_low hε hεπ
  have hcY : ∀ x, ContinuousOn (fun t => gDrift 1 0 ε (Ys ε x w t)) (Icc 0 T) := fun x =>
    hgc.comp_continuousOn ((Ys_cont hε hεπ x hw).mono Icc_subset_Ici_self)
  have key : ∀ x' ∈ S, |Ys ε x' w T - Ys ε x w T - (x' - x) * Real.exp (Dl ε x w T)| ≤ Real.exp (L * T) * C * T * |x' - x| ^ 2 := by
    intro x' hx'
    set D : ℝ → ℝ := fun t => (x' - x) + ∫ r in (0 : ℝ)..t, (gDrift 1 0 ε (Ys ε x' w r) - gDrift 1 0 ε (Ys ε x w r)) with hD
    have hDe : ∀ t ∈ Icc 0 T, D t = Ys ε x' w t - Ys ε x w t := fun t ht => by
      have i1 : ∀ z, IntervalIntegrable (fun r => gDrift 1 0 ε (Ys ε z w r)) volume 0 t := fun z =>
        ((hcY z).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      show _ = pathSol _ x' w t - pathSol _ x w t
      rw [pathSol_eq hb hw ht.1, pathSol_eq hb hw ht.1, hD]
      simp only
      rw [intervalIntegral.integral_sub (i1 x') (i1 x)]
      simp only [Ys]; ring
    have d1 : ∀ t ∈ Icc 0 T, HasDerivWithinAt D (gDrift 1 0 ε (Ys ε x' w t) - gDrift 1 0 ε (Ys ε x w t)) (Icc 0 T) t := fun t ht =>
      (hasDerivWithinAt_integral_Icc ((hcY x').sub (hcY x)) ht).const_add _
    have d2 : ∀ t ∈ Icc 0 T, HasDerivWithinAt (Dl ε x w) (-(1 + gDrift 1 0 ε (Ys ε x w t) ^ 2) / 2) (Icc 0 T) t := fun t ht =>
      hasDerivWithinAt_integral_Icc (((continuousOn_const.add ((hcY x).pow 2)).neg).div_const 2) ht
    have d3 := fun t ht => (d1 t ht).mul (d2 t ht).neg.exp
    have hbd : ∀ t ∈ Ico 0 T, ‖(gDrift 1 0 ε (Ys ε x' w t) - gDrift 1 0 ε (Ys ε x w t)) * Real.exp (-Dl ε x w t) +
        D t * (Real.exp (-Dl ε x w t) * -(-(1 + gDrift 1 0 ε (Ys ε x w t) ^ 2) / 2))‖ ≤ Real.exp (L * T) * C * |x' - x| ^ 2 := fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [hDe t ht', show (gDrift 1 0 ε (Ys ε x' w t) - gDrift 1 0 ε (Ys ε x w t)) * Real.exp (-Dl ε x w t) +
        (Ys ε x' w t - Ys ε x w t) * (Real.exp (-Dl ε x w t) * -(-(1 + gDrift 1 0 ε (Ys ε x w t) ^ 2) / 2)) =
        Real.exp (-Dl ε x w t) * (gDrift 1 0 ε (Ys ε x' w t) - gDrift 1 0 ε (Ys ε x w t) -
          -(1 + gDrift 1 0 ε (Ys ε x w t) ^ 2) / 2 * (Ys ε x' w t - Ys ε x w t)) by ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) ((hC _ (hS x hx t ht') _ (hS x' hx' t ht')).trans ?_) (abs_nonneg _) (Real.exp_pos _).le
      · have := hL w hw x ht'.1
        have := mul_le_mul_of_nonneg_left ht'.2 hL0
        linarith
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Ys_contr hε hεπ hw _ _ ht'.1) 2) hC0
    have h4 := norm_image_sub_le_of_norm_deriv_le_segment' d3 hbd T ⟨hT, le_rfl⟩
    have e0 : Dl ε x w 0 = 0 := intervalIntegral.integral_same
    have e1 : D 0 = x' - x := by simp [hD]
    simp only [Pi.mul_apply, Pi.neg_apply, e0, e1, neg_zero, Real.exp_zero, mul_one, sub_zero, Real.norm_eq_abs, hDe T ⟨hT, le_rfl⟩] at h4
    have h5 : Real.exp (Dl ε x w T) ≤ 1 := Real.exp_le_one_iff.2 (Dl_nonpos x w hT)
    have h6 : Ys ε x' w T - Ys ε x w T - (x' - x) * Real.exp (Dl ε x w T) =
        Real.exp (Dl ε x w T) * ((Ys ε x' w T - Ys ε x w T) * Real.exp (-Dl ε x w T) - (x' - x)) := by
      have : Real.exp (Dl ε x w T) * Real.exp (-Dl ε x w T) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -(Ys ε x' w T - Ys ε x w T) * this
    rw [h6, abs_mul, Real.abs_exp]
    calc _ ≤ 1 * (Real.exp (L * T) * C * |x' - x| ^ 2 * T) := mul_le_mul h5 h4 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun x' => |x' - x| ^ 2) (Asymptotics.IsBigO.of_bound (Real.exp (L * T) * C * T) ?_) ?_
  · refine eventually_nhdsWithin_of_forall fun x' hx' => ?_
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_abs]
    exact key x' hx'
  · have h7 : (fun x' : ℝ => |x' - x| ^ 2) = fun x' => (fun u : ℝ => u ^ 2) (x' - x) := funext fun x' => sq_abs _
    rw [h7]
    have h8 : (fun u : ℝ => u ^ 2) =o[𝓝 0] fun u : ℝ => u := Asymptotics.isLittleO_pow_id one_lt_two
    exact (h8.comp_tendsto (by simpa using (continuous_sub_right x).tendsto x : Tendsto (fun x' : ℝ => x' - x) (𝓝 x) (𝓝 0))).mono nhdsWithin_le_nhds

/-- **The length of the image.** -/
theorem vol_img (hε : 0 < ε) (hεπ : ε < π) (hw : Continuous w) {T : ℝ} (hT : 0 ≤ T) {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : ∀ x ∈ S, ∀ t ∈ Icc 0 T, Ys ε x w t ∈ Icc ε (2 * π - ε)) :
    volume ((fun x => Ys ε x w T) '' S) ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp (Dl ε x w T)) := by
  have h := addHaar_image_le_lintegral_abs_det_fderiv volume hSm fun x hx => (deriv_Ys hε hεπ hw hT hS hx).hasFDerivWithinAt
  simpa only [ContinuousLinearMap.det_toSpanSingleton, Real.abs_exp] using h

end IGBlueprint.Lib.N72_3Fin
