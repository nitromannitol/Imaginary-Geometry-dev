import MoT.S03F5E

/-!
# 3.F5, part F: the modes of a field on the strip beyond the cut `x = 0`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff

namespace MoT.S03F5
open Anc6 S03F3 S03F1

/-- The modes at the cut grow at most like `n²`. -/
theorem cut_growth {H : Fld quantumStrip} (hH : GoodModes H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, |mode (m + 1) H 0| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C₀, h⟩ := hH.growth
  set D : ℝ≥0∞ := ENNReal.ofReal (C₀ * (1 + |((0 : ℤ) : ℝ)|) ^ 3) with hD
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun m => ?_⟩
  have h1 : (⨆ x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1), ‖mode (m + 1) H x‖ₑ) / ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 ≤ D :=
    ((ENNReal.le_tsum (f := fun n : ℕ => (⨆ x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1), ‖mode (n + 1) H x‖ₑ) /
      ((n + 1 : ℕ) : ℝ≥0∞) ^ 2) m).trans le_add_self).trans (h 0)
  have h2 : ‖mode (m + 1) H 0‖ₑ ≤ ⨆ x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1), ‖mode (m + 1) H x‖ₑ :=
    le_iSup₂_of_le (f := fun x (_ : x ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1)) => ‖mode (m + 1) H x‖ₑ) 0 (by simp) le_rfl
  have hne : ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ 0 := by positivity
  have hnt : ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  have h3 : ‖mode (m + 1) H 0‖ₑ ≤ D * ((m + 1 : ℕ) : ℝ≥0∞) ^ 2 :=
    h2.trans ((ENNReal.div_le_iff hne hnt).1 h1)
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, toReal_enorm, Real.norm_eq_abs] at h4
  exact h4

/-- A term of `P_0`. -/
def dec (H : Fld quantumStrip) (m : ℕ) (x : ℝ) : ℝ := mode (m + 1) H 0 * Real.exp (-((m + 1 : ℕ) : ℝ) * x)

theorem dec_cont (H : Fld quantumStrip) (m : ℕ) : Continuous (dec H m) := by unfold dec; fun_prop

theorem decay_eq (H : Fld quantumStrip) (z : ℂ) :
    decay H 0 z = ∑' m : ℕ, dec H m z.re * Real.cos (((m + 1 : ℕ) : ℝ) * z.im) := by
  unfold Anc6.decay dec; simp only [sub_zero]

/-- The bound of the terms for `x ≥ δ`. -/
def bdC (C δ : ℝ) (m : ℕ) : ℝ := C * (((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-δ * ((m + 1 : ℕ) : ℝ)))

theorem bdC_sum (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : Summable (bdC C δ) :=
  ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 hδ)).mul_left C

theorem dec_le {H : Fld quantumStrip} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, |mode (m + 1) H 0| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2) {δ x : ℝ} (hx : δ ≤ x) (m : ℕ) :
    |dec H m x| ≤ bdC C δ m := by
  unfold dec bdC
  rw [abs_mul, Real.abs_exp, ← mul_assoc]
  refine mul_le_mul (hC m) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem term_le {H : Fld quantumStrip} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ m : ℕ, |mode (m + 1) H 0| ≤ C * ((m + 1 : ℕ) : ℝ) ^ 2) {δ : ℝ} {z : ℂ} (hz : δ ≤ z.re) (m : ℕ) :
    ‖dec H m z.re * Real.cos (((m + 1 : ℕ) : ℝ) * z.im)‖ ≤ bdC C δ m := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (dec_le hC0 hC hz m)

theorem term_cont (H : Fld quantumStrip) (m : ℕ) :
    Continuous fun z : ℂ => dec H m z.re * Real.cos (((m + 1 : ℕ) : ℝ) * z.im) :=
  ((dec_cont H m).comp Complex.continuous_re).mul
    (Real.continuous_cos.comp (continuous_const.mul Complex.continuous_im))

theorem decay_cont {H : Fld quantumStrip} (hH : GoodModes H) : ContinuousOn (decay H 0) {z | 0 < z.re} := by
  obtain ⟨C, hC0, hC⟩ := cut_growth hH
  intro z hz
  have hz' : 0 < z.re := hz
  have h : ContinuousOn (decay H 0) {w : ℂ | z.re / 2 < w.re} := by
    simp only [funext (decay_eq H)]
    exact continuousOn_tsum (fun m => (term_cont H m).continuousOn) (bdC_sum C (half_pos hz'))
      fun m w hw => term_le hC0 hC (le_of_lt hw) m
  exact (h.continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show z.re / 2 < z.re by linarith))).continuousWithinAt

theorem known_loc {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) :
    LocallyIntegrableOn (known d H) (points rightStrip) := by
  have h : ContinuousOn (known d H) (points rightStrip) := by
    unfold known
    refine ContinuousOn.add (by fun_prop) ((decay_cont hH).mono ?_)
    rw [points_right]; exact fun z hz => hz.2
  exact h.locallyIntegrableOn rightStrip.2.measurableSet

theorem modeTest_ne {n l : ℕ} {ψ : ℝ → ℝ} {z : ℂ} (h : modeTest n l ψ z ≠ 0) : ψ z.re ≠ 0 := fun h0 =>
  h (by unfold modeTest; rw [h0]; ring)

/-- The pairing of the known part with the test. -/
theorem known_test {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) {ψ : ℝ → ℝ} (hψ : HT ψ) (n l : ℕ) :
    ∫ z, known d H z * modeTest n l ψ z = (if n = 0 then 1 / π else 2 / π) *
      ((∫ x, (mode 0 H 0 + d * x) * ψ x) * J l 0 n + ∑' m, (∫ x, dec H m x * ψ x) * J l (m + 1) n) := by
  obtain ⟨C, hC0, hC⟩ := cut_growth hH
  obtain ⟨δ, hδ, hl⟩ := hψ.left
  have hT := modeTest_smooth n l hψ
  have hTc := (modeTest_supp n l hψ).1
  have hTi : Integrable (modeTest n l ψ) := hT.continuous.integrable_of_hasCompactSupport hTc
  have h1 := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun m z => dec H m z.re * Real.cos (((m + 1 : ℕ) : ℝ) * z.im) * modeTest n l ψ z)
    (f := fun z => decay H 0 z * modeTest n l ψ z) (fun m z => bdC C δ m * |modeTest n l ψ z|)
    (fun m => ((term_cont H m).mul hT.continuous).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun z => by
      by_cases hz : modeTest n l ψ z = 0
      · simp [hz]
      · rw [norm_mul, Real.norm_eq_abs (modeTest n l ψ z)]
        exact mul_le_mul_of_nonneg_right (term_le hC0 hC (hl _ (modeTest_ne hz)) m) (abs_nonneg _))
    (Eventually.of_forall fun z => (bdC_sum C hδ).mul_right _)
    (by simp only [tsum_mul_right]; exact hTi.abs.const_mul _)
    (Eventually.of_forall fun z => by
      by_cases hz : modeTest n l ψ z = 0
      · simp only [hz, mul_zero]; exact hasSum_zero
      · rw [decay_eq]
        exact ((bdC_sum C hδ).of_norm_bounded fun m => term_le hC0 hC (hl _ (modeTest_ne hz)) m).hasSum.mul_right _)
  have i1 : Integrable fun z : ℂ => (mode 0 H 0 + d * z.re) * modeTest n l ψ z :=
    ((by fun_prop : Continuous fun z : ℂ => mode 0 H 0 + d * z.re).mul
      hT.continuous).integrable_of_hasCompactSupport hTc.mul_left
  have i2 : Integrable fun z : ℂ => decay H 0 z * modeTest n l ψ z := by
    have hs := (modeTest_supp n l hψ).2
    have hc : Continuous fun z : ℂ => decay H 0 z * modeTest n l ψ z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (modeTest n l ψ)
      · exact ((decay_cont hH).continuousAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (hs hz).2)).mul hT.continuous.continuousAt
      · have h0 := notMem_tsupport_iff_eventuallyEq.1 hz
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [h0] with w hw
        rw [hw]; simp
    exact hc.integrable_of_hasCompactSupport hTc.mul_left
  have e1 : ∫ z, known d H z * modeTest n l ψ z =
      (∫ z : ℂ, (mode 0 H 0 + d * z.re) * modeTest n l ψ z) + ∫ z, decay H 0 z * modeTest n l ψ z := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by unfold known; ring)
  have e2 : ∫ z : ℂ, (mode 0 H 0 + d * z.re) * modeTest n l ψ z =
      (if n = 0 then 1 / π else 2 / π) * ((∫ x, (mode 0 H 0 + d * x) * ψ x) * J l 0 n) := by
    rw [← term_test (fun x => mode 0 H 0 + d * x)]; simp
  rw [e1, e2, ← h1.tsum_eq]
  simp only [term_test]
  rw [tsum_mul_left]; ring

theorem dec_sum {H : Fld quantumStrip} (hH : GoodModes H) {ψ : ℝ → ℝ} (hψ : HT ψ) :
    Summable fun m : ℕ => |∫ x, dec H m x * ψ x| / ((m : ℝ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := cut_growth hH
  obtain ⟨δ, hδ, hl⟩ := hψ.left
  have hψi : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.cpt
  refine ((bdC_sum C hδ).mul_right (∫ x, |ψ x|)).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  refine (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).trans ?_
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψi.abs.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx : ψ x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_right (dec_le hC0 hC (hl x hx) m) (abs_nonneg _)

/-- The pairings of `fresh d H` with the tests. -/
theorem fresh_test {H : Fld quantumStrip} (hH : GoodModes H) (d : ℝ) {ψ : ℝ → ℝ} (hψ : HT ψ) (n l : ℕ) :
    fresh d H (asTest rightStrip (modeTest n l ψ)) =
      H (asTest quantumStrip (modeTest n l ψ)) - ∫ z, known d H z * modeTest n l ψ z := by
  show restrictField rightStrip H (asTest rightStrip (modeTest n l ψ)) -
    regular rightStrip (known d H) (asTest rightStrip (modeTest n l ψ)) = _
  rw [Lib.N2_3R.restrictField_apply right_le, Lib.N25_2.regular_apply (known_loc hH d),
    funext (test_right n l hψ)]

theorem int_ht {ψ : ℝ → ℝ} (hψ : HT ψ) {f : ℝ → ℝ} (hf : Continuous f) : Integrable fun x => f x * ψ x :=
  (hf.mul hψ.smooth.continuous).integrable_of_hasCompactSupport hψ.cpt.mul_left

/-- **The modes beyond the cut.** -/
theorem beyond {H : Fld quantumStrip} (hH : GoodModes H) {d : ℝ} {b : HalfPath} {a : ℕ → HalfPath}
    (h : HalfSeries b a (fresh d H)) (t : ℝ≥0) :
    mode 0 H t - mode 0 H 0 - d * t = b t ∧
    ∀ n : ℕ, mode (n + 1) H t - Real.exp (-((n + 1 : ℕ) : ℝ) * t) * mode (n + 1) H 0 = a n t := by
  have key : ∀ (n : ℕ) (ψ : ℝ → ℝ), HT ψ → (if n = 0 then ∫ x, b x.toNNReal * ψ x else ∫ x, a (n - 1) x.toNNReal * ψ x) =
      (∫ x, mode n H x * ψ x) -
        if n = 0 then ∫ x, (mode 0 H 0 + d * x) * ψ x else ∫ x, dec H (n - 1) x * ψ x := fun n ψ hψ => by
    refine tendsto_nhds_unique (h.read hψ n) ?_
    simp only [fresh_test hH d hψ, known_test hH d hψ]
    exact ((hH.exist n).2 ψ hψ.smooth hψ.cpt).sub
      (read_limit _ (A := fun m => ∫ x, dec H m x * ψ x) (dec_sum hH hψ) n)
  have hc : ∀ n, Continuous (mode n H) := fun n => (hH.exist n).1
  refine ⟨?_, fun n => ?_⟩
  · have := eq_of_pairings (f := lift b) (g := fun x => mode 0 H x - (mode 0 H 0 + d * x)) (lift b).continuous
      ((hc 0).sub (by fun_prop)) (fun ψ hψ => by
        have h1 := key 0 ψ hψ
        simp only [ite_true] at h1
        rw [← integral_sub (int_ht hψ (hc 0)) (int_ht hψ (by fun_prop))] at h1
        refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        simp only; ring) t.coe_nonneg
    rw [lift_apply, Real.toNNReal_coe] at this
    rw [this]; ring
  · have := eq_of_pairings (f := lift (a n)) (g := fun x => mode (n + 1) H x - dec H n x) (lift (a n)).continuous
      ((hc _).sub (dec_cont H n)) (fun ψ hψ => by
        have h1 := key (n + 1) ψ hψ
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h1
        rw [← integral_sub (int_ht hψ (hc _)) (int_ht hψ (dec_cont H n))] at h1
        refine h1.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        simp only; ring) t.coe_nonneg
    rw [lift_apply, Real.toNNReal_coe] at this
    rw [this]; unfold dec; ring

end MoT.S03F5
