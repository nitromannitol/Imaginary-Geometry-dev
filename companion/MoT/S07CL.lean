import MoT.S07CK
import MoT.S03F1

/-!
# 7.3, part L: the tested variance (deterministic)

* `AA_eq`: `A_t` is the variance of `φ` for the kernel of `ℍ`, minus the variance for the kernel pulled back by the flow `f_t`;
* `AA_le_pair`: for a test of mass zero, `A_t ≤ ∬ φ kerH φ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.TwoPoint
open MoT.S03F1 (kerH pair Ker Model IsFree)

namespace MoT.S07C

variable {W : ℝ → ℝ} {δ t : ℝ}

/-- `log |f_t(z) - f_t(w)|`. -/
theorem same_eq (hW : Continuous W) (hδ : 0 < δ) (ht : 0 ≤ t) {z w : ℂ} (hz : δ ≤ z.im) (hw : δ ≤ w.im) (hzw : z ≠ w) :
    Real.log ‖revMap W t z - revMap W t w‖ = Real.log ‖z - w‖ +
      ∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹ * (fl W δ s w)⁻¹).re := by
  rw [norm_revMap_sub_eq hW (hδ.trans_le hz) (hδ.trans_le hw) ht, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw))
    (Real.exp_ne_zero _), Real.log_exp]
  congr 1
  have hc : Continuous fun s => 2 * ((fl W δ s z)⁻¹ * (fl W δ s w)⁻¹) :=
    continuous_const.mul (((fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z).mul
      ((fl_cont_time hW hδ w).inv₀ fun s => fl_ne hW hδ s w))
  have e : ∫ s in (0 : ℝ)..t, 2 / (revMap W s z * revMap W s w) =
      ∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹ * (fl W δ s w)⁻¹) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [fl_eq hs.1 hz, fl_eq hs.1 hw]; rw [← mul_inv, div_eq_mul_inv]
  rw [e, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [Complex.mul_re]

/-- `log |f_t(z) - conj f_t(w)|`. -/
theorem refl_eq (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t) {z w : ℂ} (hz : δ ≤ z.im) (hw : δ ≤ w.im) :
    Real.log ‖revMap W t z - star (revMap W t w)‖ = Real.log ‖z - star w‖ +
      ∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹ * star (fl W δ s w)⁻¹).re := by
  have f0 : ∀ {z : ℂ}, δ ≤ z.im → fl W δ 0 z = z := fun {z} hz => by
    rw [fl_eq le_rfl hz, OnePointExpansion.revMap_eq_sub_drift W hW (hδ.trans_le hz) le_rfl, hW0]; simp
  have ci : ∀ z, Continuous fun s => (fl W δ s z)⁻¹ := fun z =>
    (fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z
  have cs : Continuous fun s => star (fl W δ s w)⁻¹ := continuous_star.comp (ci w)
  have hc1 : Continuous fun s => 2 * (fl W δ s z)⁻¹ := continuous_const.mul (ci z)
  have hc2 : Continuous fun s => 2 * star (fl W δ s w)⁻¹ := continuous_const.mul cs
  have h := log_chain hδ (y := fun s => fl W δ s z - star (fl W δ s w))
    (lam := fun s => 2 * star (fl W δ s w)⁻¹ - 2 * (fl W δ s z)⁻¹)
    (g := fun s => 2 * ((fl W δ s z)⁻¹ * star (fl W δ s w)⁻¹).re) ht ((hc2.sub hc1).intervalIntegrable _ _)
    (fun s hs => ?_) (fun s _ => ?_) ?_ ?_
  · simpa only [f0 hz, f0 hw, fl_eq ht hz, fl_eq ht hw] using h
  · have e1 := fl_sub hW hδ z le_rfl hs.1
    have e2 := fl_sub hW hδ w le_rfl hs.1
    rw [intervalIntegral.integral_const_mul] at e1 e2
    replace e2 := congrArg star e2
    rw [intervalIntegral.integral_sub (hc2.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have e3 : ∫ x in (0 : ℝ)..s, star (fl W δ x w)⁻¹ = star (∫ x in (0 : ℝ)..s, (fl W δ x w)⁻¹) := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact integral_conj
    rw [e3]
    simp only [star_sub, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat] at e2 ⊢
    linear_combination e1 - e2
  · have := fl_im hW hδ s z
    have := fl_im hW hδ s w
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im]; linarith
  · exact (continuous_const.mul (Complex.continuous_re.comp ((ci z).mul cs))).intervalIntegrable _ _
  · refine Eventually.of_forall fun s _ => ?_
    have a := fl_im hW hδ s z
    have b := fl_im hW hδ s w
    have n1 := fl_ne hW hδ s z
    have n2 : star (fl W δ s w) ≠ 0 := star_ne_zero.2 (fl_ne hW hδ s w)
    have n3 : fl W δ s z - star (fl W δ s w) ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this; linarith
    have e : (2 * star (fl W δ s w)⁻¹ - 2 * (fl W δ s z)⁻¹) / (fl W δ s z - star (fl W δ s w)) =
        2 * ((fl W δ s z)⁻¹ * star (fl W δ s w)⁻¹) := by
      rw [star_inv₀]; field_simp
    simp only [e]
    simp [Complex.mul_re]

/-- The kernel along the flow. -/
theorem ker_eq (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t) {z w : ℂ} (hz : δ ≤ z.im) (hw : δ ≤ w.im)
    (hzw : z ≠ w) :
    kerH (revMap W t z) (revMap W t w) = kerH z w -
      ∫ s in (0 : ℝ)..t, 4 * ((fl W δ s z)⁻¹).re * ((fl W δ s w)⁻¹).re := by
  have ci : ∀ z, Continuous fun s => (fl W δ s z)⁻¹ := fun z =>
    (fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z
  have e : ∫ s in (0 : ℝ)..t, 4 * ((fl W δ s z)⁻¹).re * ((fl W δ s w)⁻¹).re =
      (∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹ * (fl W δ s w)⁻¹).re) +
        ∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹ * star (fl W δ s w)⁻¹).re := by
    rw [← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    · exact (continuous_const.mul (Complex.continuous_re.comp ((ci z).mul (ci w)))).intervalIntegrable _ _
    · exact (continuous_const.mul (Complex.continuous_re.comp ((ci z).mul
        (continuous_star.comp (ci w))))).intervalIntegrable _ _
  rw [kerH, kerH, same_eq hW hδ ht hz hw hzw, refl_eq hW hW0 hδ ht hz hw, e]
  ring

theorem kerH_int (φ : Test hWin) (z : ℂ) : Integrable fun w => φ w * kerH z w := by
  have h1 := S03F4.integrable_mul_test (S05M6.locInt_log z (points hWin)) φ
  have h2 := S03F4.integrable_mul_test (S05M6.locInt_log (star z) (points hWin)) φ
  refine (h1.neg.sub h2).congr (Eventually.of_forall fun w => ?_)
  have e : ‖w - star z‖ = ‖z - star w‖ := by rw [← norm_star, star_sub, star_star, norm_sub_rev]
  simp only [Pi.sub_apply, Pi.neg_apply, kerH, e, norm_sub_rev z w]
  ring

/-- **The tested variance.** -/
theorem AA_eq (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t) (φ : Test hWin)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) :
    pair (fun z w => kerH (revMap W t z) (revMap W t w)) φ φ = pair kerH φ φ - AA W δ φ t := by
  have hφ := φ.continuous
  have hc := φ.hasCompactSupport
  have cr : ∀ z, Continuous fun s => ((fl W δ s z)⁻¹).re := fun z =>
    Complex.continuous_re.comp ((fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z)
  have f1 := fun z => fub (ζ := fun s => 4 * ((fl W δ s z)⁻¹).re) hφ hc (c1 hW hδ) (b1 hW hδ) ht
    ((continuous_const.mul (cr z)).intervalIntegrable 0 t)
  have f2 := fub (ζ := fun s => 4 * h1 W δ φ s) hφ hc (c1 hW hδ) (b1 hW hδ) ht
    ((continuous_const.mul (h1_cont hW hδ hφ hc)).intervalIntegrable 0 t)
  simp only at f1 f2
  have g : ∀ z, φ z * ∫ w, φ w * ∫ s in (0 : ℝ)..t, 4 * ((fl W δ s z)⁻¹).re * ((fl W δ s w)⁻¹).re =
      φ z * ∫ s in (0 : ℝ)..t, 4 * h1 W δ φ s * ((fl W δ s z)⁻¹).re := fun z => by
    rw [(f1 z).2]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [h1]; ring
  have inn : ∀ z, ∫ w, kerH (revMap W t z) (revMap W t w) * φ z * φ w =
      (∫ w, kerH z w * φ z * φ w) - φ z * ∫ s in (0 : ℝ)..t, 4 * h1 W δ φ s * ((fl W δ s z)⁻¹).re := fun z => by
    have e1 : ∫ w, kerH z w * φ z * φ w = φ z * ∫ w, φ w * kerH z w := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
    by_cases hz : z ∈ tsupport φ
    · rw [← g z, e1, ← mul_sub, ← integral_sub (kerH_int φ z) (f1 z).1, ← integral_const_mul]
      have hne : ∀ᵐ w : ℂ, w ≠ z := by simp [ae_iff, measure_singleton]
      refine integral_congr_ae ?_
      filter_upwards [hne] with w hw
      by_cases hw' : w ∈ tsupport φ
      · rw [ker_eq hW hW0 hδ ht (hs z hz) (hs w hw') hw.symm]; ring
      · rw [image_eq_zero_of_notMem_tsupport hw']; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have o1 : Integrable fun z => ∫ w, kerH z w * φ z * φ w := (Model.half.ker.int φ φ).integral_prod_left
  unfold pair
  simp only [inn]
  rw [integral_sub o1 f2.1, f2.2, AA]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  show 4 * h1 W δ φ s * h1 W δ φ s = _
  ring

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

/-- The variance of a test of mass zero is not negative. -/
theorem pair_nonneg {U : Window} {K : ℂ → ℂ → ℝ} (hM : Model U K) (ψ : Test U) (h0 : ∫ z, ψ z = 0) : 0 ≤ pair K ψ ψ := by
  obtain ⟨P, hP⟩ := S03F1.exists_free hM
  have := hP.prob
  have h1 := hP.char ψ h0
  have h2 : ‖∫ ω : Fld U, cis ((id ω : Fld U) ψ) ∂P‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω => (norm_cis _).le)).trans ?_
    simp
  rw [h1, charGaussian, Complex.norm_exp] at h2
  have h3 := Real.exp_le_one_iff.1 h2
  simp at h3
  linarith

theorem revMap_conf (hW : Continuous W) (ht : 0 ≤ t) : Conf (revMap W t) hWin hWin where
  diff := differentiableOn_revMap W hW ht
  inj := injOn_revMap W hW ht
  maps := fun z hz => lt_of_lt_of_le hz (im_le_im_revMap W hW z hz ht)

theorem AA_le_pair (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t) (φ : Test hWin)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) (h0 : ∫ z, φ z = 0) : AA W δ φ t ≤ pair kerH φ φ := by
  have hf := revMap_conf hW ht
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have h1 := pair_nonneg Model.half ψ (by
    have := hψ.integral hf.diff hf.inj hf.maps fun _ => 1
    simp only [one_mul] at this
    exact this.trans h0)
  rw [S05M6.pair_comp kerH hf hψ, AA_eq hW hW0 hδ ht φ hs] at h1
  linarith

end MoT.S07C
