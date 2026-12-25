import MoT.S03F5C

/-!
# 3.F5, part D: the covariance of the series and its characters
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5
open Anc6 S03F3 S03F1

theorem right_re {z : ℂ} (h : z ∈ points rightStrip) : 0 < z.re :=
  (interior_subset (s := {z : ℂ | z ∈ stripArea ∧ 0 < z.re}) h).2

theorem right_im {z : ℂ} (h : z ∈ points rightStrip) : 0 < z.im ∧ z.im < π :=
  (interior_subset (s := {z : ℂ | z ∈ stripArea ∧ 0 < z.re}) h).1

theorem test_re (φ : Test rightStrip) {z : ℂ} (h : φ z ≠ 0) : 0 < z.re :=
  right_re (by by_contra hz; exact h (test_off φ hz))

theorem lint_strip {m : ℝ} (hm : 0 < m) (x B R : ℝ) (hB : 0 ≤ B) {φ : ℂ → ℝ} (h1 : ∀ z, |φ z| ≤ B)
    (h2 : ∀ z, R < ‖z‖ → φ z = 0) : ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (-(m * |w.re - x|)) * |φ w|) ≤
      ENNReal.ofReal (2 / m) * ENNReal.ofReal (B * (2 * R)) := by
  let g : ℝ → ℝ≥0∞ := (Icc (-R) R).indicator fun _ => ENNReal.ofReal B
  have gm : Measurable g := measurable_const.indicator measurableSet_Icc
  have fm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(m * |t - x|))) := by fun_prop
  have hle : ∀ w : ℂ, ENNReal.ofReal (Real.exp (-(m * |w.re - x|)) * |φ w|) ≤
      ENNReal.ofReal (Real.exp (-(m * |w.re - x|))) * g w.im := fun w => by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    by_cases hw : w.im ∈ Icc (-R) R
    · simp only [g, indicator_of_mem hw]; exact ENNReal.ofReal_le_ofReal (h1 w)
    · have : R < ‖w‖ := by
        refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm w)
        by_contra hc; exact hw (abs_le.1 (not_lt.1 hc))
      rw [h2 w this]; simp
  refine (lintegral_mono hle).trans ?_
  have e := (Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp
    (f := fun w : ℂ => ENNReal.ofReal (Real.exp (-(m * |w.re - x|))) * g w.im)
    ((fm.comp Complex.measurable_re).mul (gm.comp Complex.measurable_im))
  rw [← e]
  have e2 : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (-(m * |p.1 - x|))) * g p.2 =
      (∫⁻ t, ENNReal.ofReal (Real.exp (-(m * |t - x|)))) * ∫⁻ t, g t :=
    lintegral_prod_mul fm.aemeasurable gm.aemeasurable
  refine (le_of_eq (Eq.trans ?_ e2)).trans ?_
  · rfl
  refine mul_le_mul' (exp_abs_lint hm x) (le_of_eq ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul hB]
  congr 1; ring

/-! ## The covariances -/

/-- The covariance density of the mode `n + 1`. -/
def den (φ : ℂ → ℝ) (n : ℕ) (p : ℂ × ℂ) : ℝ := covM (n + 1) p.1.re p.2.re * cosT φ n p.1 * cosT φ n p.2

/-- That of the radial part. -/
def denR (φ : ℂ → ℝ) (p : ℂ × ℂ) : ℝ := covR p.1.re p.2.re * φ p.1 * φ p.2

theorem re_int (φ : Test rightStrip) {q : ℂ → ℝ} (hq : Measurable q) (hle : ∀ z, |q z| ≤ |φ z|) :
    Integrable fun z : ℂ => (1 + |z.re|) * |q z| := by
  have h := (int_mul φ (f := fun z => 1 + |z.re|) (by fun_prop)).abs
  refine h.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hle z) (abs_nonneg _)

theorem cosT_le (φ : ℂ → ℝ) (n : ℕ) (z : ℂ) : |cosT φ n z| ≤ |φ z| := by
  unfold cosT; rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (one_mul _).le

theorem den_int (φ : Test rightStrip) (n : ℕ) : Integrable (den φ n) (volume.prod volume) :=
  (gpath_start n.succ_pos).int_cov (ν := (volume : Measure ℂ)) Complex.measurable_re (cosT_meas (test_meas φ) n)
    (re_int φ (cosT_meas (test_meas φ) n) (cosT_le φ n))

theorem denR_int (φ : Test rightStrip) : Integrable (denR φ) (volume.prod volume) :=
  gpath_radial.int_cov (ν := (volume : Measure ℂ)) Complex.measurable_re (test_meas φ)
    (re_int φ (test_meas φ) fun _ => le_rfl)

theorem covM_le {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |covM n s t| ≤ 2 / n * Real.exp (-(n * |t - s|)) := by
  unfold covM
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [max_eq_left hs, max_eq_left ht, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / n), abs_sub_comm t s]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |s - t| ≤ s + t := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : Real.exp (-(n * (s + t))) ≤ Real.exp (-(n * |s - t|)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h1 hn'.le))
  rw [abs_of_nonneg (by linarith)]
  linarith [Real.exp_pos (-(n * (s + t)))]

theorem den_lint (φ : Test rightStrip) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ∫⁻ p, ‖den φ n p‖ₑ ∂(volume.prod volume) ≤ ENNReal.ofReal (C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨B, hB, h1⟩ := exists_bdd φ
  obtain ⟨R, hR, h2⟩ := exists_ball φ
  refine ⟨4 * (B * (2 * R)) * ∫ z, |φ z|, mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _), fun n => ?_⟩
  set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by positivity
  rw [lintegral_prod _ (den_int φ n).1.enorm]
  have hp : ∀ z w, ‖den φ n (z, w)‖ₑ ≤
      ENNReal.ofReal (2 / m * |φ z|) * ENNReal.ofReal (Real.exp (-(m * |w.re - z.re|)) * |φ w|) := fun z w => by
    rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold den
    simp only
    rw [abs_mul, abs_mul]
    by_cases hz : φ z = 0
    · simp [cosT, hz]
    by_cases hw : φ w = 0
    · simp [cosT, hw]
    calc _ ≤ 2 / m * Real.exp (-(m * |w.re - z.re|)) * |φ z| * |φ w| :=
          mul_le_mul (mul_le_mul (covM_le n.succ_pos (test_re φ hz).le (test_re φ hw).le) (cosT_le φ n z)
            (abs_nonneg _) (by positivity)) (cosT_le φ n w) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : ∀ z, ∫⁻ w, ‖den φ n (z, w)‖ₑ ≤
      ENNReal.ofReal (2 / m * |φ z|) * (ENNReal.ofReal (2 / m) * ENNReal.ofReal (B * (2 * R))) := fun z => by
    refine (lintegral_mono (hp z)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lint_strip hm0 z.re B R hB h1 h2) _
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ← ofReal_integral_eq_lintegral_ofReal (((integrable_test φ).abs).const_mul _)
      (Eventually.of_forall fun z => by positivity), integral_const_mul,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
      (integral_nonneg fun _ => abs_nonneg _))]
  congr 1; field_simp; ring

theorem ae_re_ne : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), p.1.re ≠ p.2.re := by
  have m : MeasurableSet {p : ℂ × ℂ | p.1.re ≠ p.2.re} :=
    (measurableSet_eq_fun (Complex.measurable_re.comp measurable_fst)
      (Complex.measurable_re.comp measurable_snd)).compl
  refine (Measure.ae_prod_iff_ae_ae m).2 (Eventually.of_forall fun z => ?_)
  have h := (Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving).ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae
      (Measure.ae_ne volume z.re))
  filter_upwards [h] with w hw
  exact fun h => hw h.symm

theorem measurable_mixKer : Measurable fun p : ℂ × ℂ => mixKer p.1 p.2 := by
  have hu : Measurable fun p : ℂ × ℂ => Complex.exp (-p.1) := Complex.measurable_exp.comp measurable_fst.neg
  have hv : Measurable fun p : ℂ × ℂ => Complex.exp (-p.2) := Complex.measurable_exp.comp measurable_snd.neg
  have hs : Measurable fun p : ℂ × ℂ => star (Complex.exp (-p.2)) := continuous_star.measurable.comp hv
  unfold mixKer
  exact (((Real.measurable_log.comp (measurable_const.sub (hu.mul hs)).norm).add
    (Real.measurable_log.comp (measurable_const.sub (hu.mul hv)).norm)).sub
    (Real.measurable_log.comp (hu.sub hv).norm)).sub (Real.measurable_log.comp (hu.sub hs).norm)

theorem mix_series (φ : Test rightStrip) :
    Integrable (fun p : ℂ × ℂ => mixKer p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) ∧
    HasSum (fun n => ∫ p, den φ n p ∂(volume.prod volume))
      (pair mixKer φ φ - ∫ p, denR φ p ∂(volume.prod volume)) := by
  obtain ⟨C, hC, hl⟩ := den_lint φ
  have sC : Summable fun n : ℕ => C * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  have hsum : Summable fun n => ∫ p, ‖den φ n p‖ ∂(volume.prod volume) := by
    refine sC.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    rw [integral_norm_eq_lintegral_enorm (den_int φ n).1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hl n)
  have hK : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume),
      HasSum (fun n => den φ n p) (mixKer p.1 p.2 * φ p.1 * φ p.2 - denR φ p) := by
    filter_upwards [ae_re_ne] with p hp
    by_cases hz : φ p.1 = 0
    · simp only [den, denR, cosT, hz, mul_zero, zero_mul, sub_zero]; exact hasSum_zero
    by_cases hw : φ p.2 = 0
    · simp only [den, denR, cosT, hw, mul_zero, sub_zero]; exact hasSum_zero
    have z0 := test_re φ hz
    have w0 := test_re φ hw
    have h := ((kernel_series z0 w0 hp).mul_right (φ p.1)).mul_right (φ p.2)
    have e : (mixKer p.1 p.2 - 2 * min p.1.re p.2.re) * φ p.1 * φ p.2 =
        mixKer p.1 p.2 * φ p.1 * φ p.2 - denR φ p := by
      unfold denR covR; rw [max_eq_left z0.le, max_eq_left w0.le]; ring
    rw [e] at h
    refine h.congr_fun fun n => ?_
    unfold den covM cosT
    rw [max_eq_left z0.le, max_eq_left w0.le]; push_cast; ring
  have h := hasSum_integral_of_summable_integral_norm (den_int φ) hsum
  have mK : Measurable fun p : ℂ × ℂ => mixKer p.1 p.2 * φ p.1 * φ p.2 :=
    (measurable_mixKer.mul ((test_meas φ).comp measurable_fst)).mul ((test_meas φ).comp measurable_snd)
  have iD : Integrable (fun p : ℂ × ℂ => mixKer p.1 p.2 * φ p.1 * φ p.2 - denR φ p) (volume.prod volume) := by
    refine ⟨mK.aestronglyMeasurable.sub (denR_int φ).1, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun p => ∑' n, ‖den φ n p‖ₑ) ?_) ?_
    · filter_upwards [hK] with p hp
      rw [← hp.tsum_eq]; exact enorm_tsum_le_tsum_enorm
    · rw [lintegral_tsum fun n => (den_int φ n).1.enorm]
      exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hl) (lt_top_iff_ne_top.2 sC.tsum_ofReal_ne_top)
  have iK : Integrable (fun p : ℂ × ℂ => mixKer p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) := by
    refine (iD.add (denR_int φ)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]; ring
  refine ⟨iK, ?_⟩
  have e2 : ∫ p, ∑' n, den φ n p ∂(volume.prod volume) =
      pair mixKer φ φ - ∫ p, denR φ p ∂(volume.prod volume) := by
    rw [integral_congr_ae (hK.mono fun p hp => hp.tsum_eq), integral_sub iK (denR_int φ), integral_prod _ iK]
    rfl
  rwa [e2] at h

/-! ## Characters -/

theorem char_cfR (φ : Test rightStrip) :
    ∫ b, cis (cfR φ b) ∂mixRad = charGaussian 0 (∫ p, denR φ p ∂(volume.prod volume)) := by
  have h := gpath_radial.char_int (ν := (volume : Measure ℂ)) Complex.measurable_re (test_meas φ)
    (re_int φ (test_meas φ) fun _ => le_rfl)
  have hF : Measurable fun X : C(ℝ, ℝ) => cis (∫ z : ℂ, X z.re * φ z) :=
    continuous_cis.measurable.comp (GPath.meas_int Complex.measurable_re (test_meas φ))
  rw [integral_map measurable_lift.aemeasurable hF.aestronglyMeasurable] at h
  rw [integral_prod _ (denR_int φ)]
  exact h

theorem char_cfM (φ : Test rightStrip) (n : ℕ) :
    ∫ X, cis (cfM φ n X) ∂mixMode (n + 1) = charGaussian 0 (∫ p, den φ n p ∂(volume.prod volume)) := by
  have hm := cosT_meas (test_meas φ) n
  have h := (gpath_start n.succ_pos).char_int (ν := (volume : Measure ℂ)) Complex.measurable_re hm
    (re_int φ hm (cosT_le φ n))
  have hF : Measurable fun X : C(ℝ, ℝ) => cis (∫ z : ℂ, X z.re * cosT φ n z) :=
    continuous_cis.measurable.comp (GPath.meas_int Complex.measurable_re hm)
  rw [integral_map measurable_lift.aemeasurable hF.aestronglyMeasurable] at h
  rw [integral_prod _ (den_int φ n)]
  simp only [cfM_eq]
  exact h

theorem char_modes (φ : Test rightStrip) {L : (ℕ → HalfPath) → ℝ}
    (hL : ∀ᵐ a ∂modesLaw, HasSum (fun n => cfM φ n (a n)) (L a)) :
    ∫ a, cis (L a) ∂modesLaw = charGaussian 0 (pair mixKer φ φ - ∫ p, denR φ p ∂(volume.prod volume)) := by
  set V : ℕ → ℝ := fun n => ∫ p, den φ n p ∂(volume.prod volume) with hV
  have mc : ∀ n, Measurable fun X : HalfPath => cis (cfM φ n X) := fun n =>
    continuous_cis.measurable.comp (measurable_cfM (test_meas φ) n)
  have hfin : ∀ s : Finset ℕ, ∫ a, cis (∑ n ∈ s, cfM φ n (a n)) ∂modesLaw = charGaussian 0 (∑ n ∈ s, V n) := by
    intro s
    have hind : iIndepFun (fun (n : ℕ) (a : ℕ → HalfPath) => cis (cfM φ n (a n))) modesLaw :=
      iIndepFun_infinitePi (P := fun n => mixMode (n + 1)) (X := fun n X => cis (cfM φ n X)) mc
    have h1 := (hind.precomp (g := ((↑) : s → ℕ)) Subtype.val_injective).integral_fun_prod_eq_prod_integral
      (fun i => ((mc i).comp (measurable_pi_apply (i : ℕ))).aestronglyMeasurable)
    have e1 : ∀ a : ℕ → HalfPath, cis (∑ n ∈ s, cfM φ n (a n)) = ∏ i : s, cis (cfM φ i (a i)) := fun a => by
      rw [Finset.prod_coe_sort s (fun i => cis (cfM φ i (a i))), cis_eq]
      simp only [cis_eq]
      rw [← Complex.exp_sum]; push_cast; rw [Finset.sum_mul]
    simp only [e1]
    rw [h1]
    have e2 : ∀ n : ℕ, ∫ a, cis (cfM φ n (a n)) ∂modesLaw = charGaussian 0 (V n) := fun n => by
      rw [hV, ← char_cfM φ n, ← (modes_eval n).map_eq,
        integral_map (measurable_pi_apply n).aemeasurable (mc n).aestronglyMeasurable]
    simp only [e2]
    rw [Finset.prod_coe_sort s (fun i => charGaussian 0 (V i))]
    simp only [charGaussian_zero]
    rw [← Complex.exp_sum]; push_cast; rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have l1 : Tendsto (fun s : Finset ℕ => ∫ a, cis (∑ n ∈ s, cfM φ n (a n)) ∂modesLaw) atTop
      (𝓝 (∫ a, cis (L a) ∂modesLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => Eventually.of_forall fun a => (norm_cis _).le) (integrable_const _) ?_
    · exact (continuous_cis.measurable.comp (Finset.measurable_sum s fun n _ =>
        (measurable_cfM (test_meas φ) n).comp (measurable_pi_apply n))).aestronglyMeasurable
    · filter_upwards [hL] with a ha
      exact (continuous_cis.tendsto _).comp ha
  have l2 : Tendsto (fun s : Finset ℕ => charGaussian 0 (∑ n ∈ s, V n)) atTop
      (𝓝 (charGaussian 0 (pair mixKer φ φ - ∫ p, denR φ p ∂(volume.prod volume)))) := by
    have hcg : Continuous fun x : ℝ => charGaussian 0 x := by
      simp only [charGaussian_zero]; fun_prop
    exact (hcg.tendsto _).comp (mix_series φ).2
  simp only [hfin] at l1
  exact tendsto_nhds_unique l1 l2

/-- **The field built from the paths is the mixed field.** -/
theorem gauss_of_series {S : HalfPath × (ℕ → HalfPath) → Fld rightStrip} (hS : AEMeasurable S mixPaths)
    (h : ∀ᵐ x ∂mixPaths, HalfSeries x.1 x.2 (S x)) : IsGauss rightStrip mixKer mixPaths S := by
  refine ⟨inferInstance, hS, fun φ => ?_⟩
  have h1 : ∀ᵐ x ∂mixPaths, cis (S x φ) = cis (cfR φ x.1) * cis (∑' n, cfM φ n (x.2 n)) := by
    filter_upwards [h] with x hx
    have e : ∑' n, cfM φ n (x.2 n) = S x φ - cfR φ x.1 := (hx.sum φ).tsum_eq
    rw [e, cis_eq, cis_eq, cis_eq, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [integral_congr_ae h1]
  have h2 : ∫ x : HalfPath × (ℕ → HalfPath), cis (cfR φ x.1) * cis (∑' n, cfM φ n (x.2 n)) ∂mixPaths =
      (∫ b, cis (cfR φ b) ∂mixRad) * ∫ a, cis (∑' n, cfM φ n (a n)) ∂modesLaw :=
    integral_prod_mul (μ := mixRad) (ν := modesLaw) (fun b => cis (cfR φ b)) fun a => cis (∑' n, cfM φ n (a n))
  rw [h2, char_cfR, char_modes φ (L := fun a => ∑' n, cfM φ n (a n)), charGaussian_zero, charGaussian_zero,
    charGaussian_zero, ← Complex.exp_add]
  · congr 1; push_cast; ring
  · filter_upwards [ae_tameH] with a ha
    obtain ⟨G, hG⟩ := exists_fld 0 ha
    exact (hG φ).summable.hasSum

end MoT.S03F5
