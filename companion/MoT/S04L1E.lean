import MoT.S04L1D

/-!
# L1, part E: the Markov property of `R^{v,d}` and its finite-dimensional laws
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S04L1

theorem dirInt_lintegral {f : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    dirInt (fun e => ∫⁻ y, f (e, y)) = ∫⁻ y, dirInt fun e => f (e, y) := by
  unfold dirInt
  have h : ∀ a : ℝ × ℝ, ENNReal.ofReal (Real.sin a.1) * ∫⁻ y, f (dir a, y) =
      ∫⁻ y, ENNReal.ofReal (Real.sin a.1) * f (dir a, y) := fun a =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp only [h]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact (by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ × ℝ) => ENNReal.ofReal (Real.sin q.1.1)).mul
    (hf.comp ((continuous_dir.measurable.comp measurable_fst).prodMk measurable_snd))

theorem markov' {v d : ℝ} (hv : 0 < v) {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t)
    {Φ : ℝ × HalfPath → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ (w t, shiftPath t w) ∂condPosFrom v d x =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (qKer v d t x y) * ∫⁻ w, Φ (y, w) ∂condPosFrom v d y := by
  have hpi := Real.pi_pos
  have ht' : (0 : ℝ) < t := ht
  have hG : Measurable fun w : HalfPath => Φ (w t, shiftPath t w) :=
    hΦ.comp ((measurable_eval t).prodMk (measurable_shiftPath t))
  set K : ℝ × ℝ × ℝ → ℝ≥0∞ := fun y => En v d y fun w => Φ (nrm y, w) with hK
  have hKm : Measurable K := measurable_En v d measurable_id (G := fun p => Φ (nrm p.1, p.2))
    (hΦ.comp ((measurable_nrm.comp measurable_fst).prodMk measurable_snd))
  set f : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ≥0∞ := fun q =>
    K q.2 * (ENNReal.ofReal (Real.exp (d * x / v * q.1.1)) * ENNReal.ofReal (heat v d t (q.2 - x • q.1))) with hf
  have hfm : Measurable f := (hKm.comp measurable_snd).mul ((by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    ENNReal.ofReal (Real.exp (d * x / v * q.1.1))).mul
      ((measurable_heat v d t).comp (measurable_snd.sub (measurable_fst.const_smul x))).ennreal_ofReal)
  rw [lintegral_condPosFrom v d x hG]
  have h1 : dirInt (fun e => ENNReal.ofReal (Real.exp (d * x / v * e.1)) *
      En v d (x • e) fun w => Φ (w t, shiftPath t w)) = ∫⁻ y, K y *
        ENNReal.ofReal (cKer v d t x (nrm y) * Real.exp (d / v * y.1) * (4 * π * shc (x * nrm y / (v * t)))) := by
    have h2 : (fun e : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (d * x / v * e.1)) *
        En v d (x • e) fun w => Φ (w t, shiftPath t w)) = fun e => ∫⁻ y, f (e, y) := by
      funext e
      rw [En_markov hv d ht (x • e) hΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      simp only [hf, hK]; ring
    rw [h2, dirInt_lintegral hfm]
    refine lintegral_congr fun y => ?_
    rw [← dirInt_heat hv ht' d hx y]
    simp only [hf, dirInt]
    by_cases hKt : K y = ∞
    · have hm : Measurable fun a : ℝ × ℝ => ENNReal.ofReal (Real.sin a.1) *
          (ENNReal.ofReal (Real.exp (d * x / v * (dir a).1)) * ENNReal.ofReal (heat v d t (y - x • dir a))) :=
        (by fun_prop : Measurable fun a : ℝ × ℝ => ENNReal.ofReal (Real.sin a.1)).mul
          (((measurable_fst.comp continuous_dir.measurable).const_mul _).exp.ennreal_ofReal.mul
            ((measurable_heat v d t).comp (measurable_const.sub (continuous_dir.measurable.const_smul x))).ennreal_ofReal)
      rw [← lintegral_const_mul _ hm]
      exact lintegral_congr fun a => mul_left_comm _ _ _
    · rw [← lintegral_const_mul' _ _ hKt]
      exact lintegral_congr fun a => mul_left_comm _ _ _
  have hint : Measurable fun y : ℝ × ℝ × ℝ => K y *
      ENNReal.ofReal (cKer v d t x (nrm y) * Real.exp (d / v * y.1) * (4 * π * shc (x * nrm y / (v * t)))) := by
    have hc : Measurable fun r : ℝ => cKer v d t x r := by unfold cKer; fun_prop
    exact hKm.mul (((hc.comp measurable_nrm).mul (by fun_prop)).mul
      ((continuous_shc.measurable.comp ((measurable_nrm.const_mul x).div_const _)).const_mul _)).ennreal_ofReal
  rw [h1, lintegral_spherical hint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have hΦy : Measurable fun w : HalfPath => Φ (y, w) := hΦ.comp measurable_prodMk_left
  have hsx := shc_pos (d * x / v)
  have hsy := shc_pos (d * y / v)
  have hsxy := shc_pos (x * y / (v * t))
  have hcp : 0 ≤ cKer v d t x y := by unfold cKer; positivity
  have h3 : dirInt (fun e => K (y • e) * ENNReal.ofReal (cKer v d t x (nrm (y • e)) * Real.exp (d / v * (y • e).1) *
      (4 * π * shc (x * nrm (y • e) / (v * t))))) =
      ENNReal.ofReal (cKer v d t x y * (4 * π * shc (x * y / (v * t)))) * dirInt fun e =>
        ENNReal.ofReal (Real.exp (d * y / v * e.1)) * En v d (y • e) fun w => Φ (y, w) := by
    rw [← dirInt_const_mul ENNReal.ofReal_ne_top]
    refine dirInt_congr fun a => ?_
    simp only [hK, nrm_smul_dir hy.le]
    rw [mul_comm (En _ _ _ _)]
    conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [show d / v * (y • dir a).1 = d * y / v * (dir a).1 by simp only [Prod.smul_fst, smul_eq_mul]; ring]
    ring
  rw [h3, lintegral_condPosFrom v d y hΦy, qKer_eq hv ht' d hx hy]
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- The motion started at `x` starts at `x`. -/
theorem ae_zero' (v d : ℝ) {x : ℝ} (hx : 0 ≤ x) : ∀ᵐ w ∂condPosFrom v d x, w 0 = x := by
  have hm : MeasurableSet {w : HalfPath | ¬ w 0 = x} := (measurable_eval 0 (measurableSet_singleton x)).compl
  rw [ae_iff, ← lintegral_indicator_one hm, lintegral_condPosFrom v d x (measurable_one.indicator hm)]
  have h : dirInt (fun e => ENNReal.ofReal (Real.exp (d * x / v * e.1)) *
      En v d (x • e) ({w : HalfPath | ¬ w 0 = x}.indicator 1)) = dirInt fun _ => 0 := by
    refine dirInt_congr fun a => ?_
    have : En v d (x • dir a) ({w : HalfPath | ¬ w 0 = x}.indicator 1) = 0 := by
      unfold En
      have h0 : ∀ᵐ w ∂W3, w.1 0 = 0 ∧ w.2.1 0 = 0 ∧ w.2.2 0 = 0 := by
        have hz : MeasurableSet {w : HalfPath | w 0 = 0} := measurable_eval 0 (measurableSet_singleton 0)
        have a1 := Measure.quasiMeasurePreserving_fst (μ := Lev.wiener) (ν := Lev.wiener.prod Lev.wiener) |>.ae ae_wiener_zero
        have a2 := Measure.quasiMeasurePreserving_fst (μ := Lev.wiener) (ν := Lev.wiener) |>.ae ae_wiener_zero
        have a3 := Measure.quasiMeasurePreserving_snd (μ := Lev.wiener) (ν := Lev.wiener) |>.ae ae_wiener_zero
        have b2 := Measure.quasiMeasurePreserving_snd (μ := Lev.wiener) (ν := Lev.wiener.prod Lev.wiener) |>.ae (a2.and a3)
        exact a1.and b2
      rw [← lintegral_zero (μ := W3)]
      refine lintegral_congr_ae ?_
      filter_upwards [h0] with w hw
      refine indicator_of_notMem (not_not.2 ?_) _
      simp only [pth, ContinuousMap.coe_mk, hw.1, hw.2.1, hw.2.2, mul_zero, add_zero, NNReal.coe_zero]
      exact nrm_smul_dir hx a
    rw [this, mul_zero]
  rw [h]
  simp [dirInt]

end MoT.S04L1
