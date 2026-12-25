import MoT.S05M6F
import MoT.S07CD

/-!
# 7.3, part K: the tested mean and the tested variance in closed form (deterministic)

* `NN_eq`: `N_t = ∫ φ ((2/γ) log|f_t| - (r/γ) log|f_t - Z_t| + Q log|f_t'|) + (r/γ) ∫ φ log|z - Z₀|`;
* `AA_eq`: `A_t` is the variance of `φ` for the kernel of `ℍ`, minus that for the kernel pulled back by `f_t`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper QuantumZipper.TwoPoint
open MoT.S03F1 (kerH pair)

namespace MoT.S07C

/-! ### `log |y|` along an absolutely continuous path in `Im ≥ δ` -/

theorem log_chain {δ : ℝ} (hδ : 0 < δ) {y lam : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) (hl : IntervalIntegrable lam volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ x in (0 : ℝ)..s, lam x) (him : ∀ s ∈ Icc 0 t, δ ≤ (y s).im)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 t)
    (hgl : ∀ᵐ s, s ∈ Icc 0 t → (lam s / y s).re = g s) :
    Real.log ‖y t‖ = Real.log ‖y 0‖ + ∫ s in (0 : ℝ)..t, g s := by
  have hu : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have h0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have hyAC : AbsolutelyContinuousOnInterval y 0 t := by
    refine AbsolutelyContinuousOnInterval.congr (f := fun s => y 0 + ∫ x in (0 : ℝ)..s, lam x) ?_
      fun s hs => (hy s (hu ▸ hs)).symm
    refine InteractingSLE.Ito.absolutelyContinuousOnInterval_of_dist_le
      (InteractingSLE.Ito.absolutelyContinuousOnInterval_intervalIntegral' hl h0) fun a _ b _ => ?_
    rw [dist_add_left]
  have hsAC : AbsolutelyContinuousOnInterval (fun s => (δ⁻¹ : ℝ) • y s) 0 t :=
    ((lipschitzWith_smul (δ⁻¹ : ℝ)).comp_absolutelyContinuousOnInterval hyAC)
  have hLAC : AbsolutelyContinuousOnInterval (fun s => Real.log ‖y s‖) 0 t := by
    refine InteractingSLE.Ito.absolutelyContinuousOnInterval_of_dist_le hsAC fun a ha b hb => ?_
    have h := log_lip hδ (him b (hu ▸ hb)) (d := y a - y b) (by rw [add_sub_cancel]; exact him a (hu ▸ ha))
    rw [add_sub_cancel] at h
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ), inv_mul_eq_div]
    exact h
  have hψ := hLAC.sub (hg.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hder : ∀ᵐ x, x ∈ uIcc 0 t → HasDerivAt ((fun s => Real.log ‖y s‖) - fun s => ∫ x in (0 : ℝ)..s, g x) 0 x := by
    have hend : ∀ᵐ x : ℝ, x ≠ 0 ∧ x ≠ t := by
      have h1 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      have h2 : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [h1, h2] with x a1 a2 using ⟨a1, a2⟩
    filter_upwards [hl.ae_hasDerivAt_integral, hg.ae_hasDerivAt_integral, hend, hgl] with x a1 a2 a3 a4 hx
    have hx' : x ∈ Icc 0 t := hu ▸ hx
    have hnh : Icc 0 t ∈ 𝓝 x := Icc_mem_nhds (lt_of_le_of_ne hx'.1 (Ne.symm a3.1)) (lt_of_le_of_ne hx'.2 a3.2)
    have b1 : HasDerivAt y (lam x) x := ((a1 hx 0 h0).const_add (y 0)).congr_of_eventuallyEq
      (by filter_upwards [hnh] with s hs using hy s hs)
    have b2 := b1.clog_real (Or.inr (hδ.trans_le (him x hx')).ne')
    have b3 : HasDerivAt (fun s => Real.log ‖y s‖) (g x) x := by
      have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x b2
      rw [← a4 hx']
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp [Complex.log_re]
    exact (b3.sub (a2 hx 0 h0)).congr_deriv (sub_self _)
  obtain ⟨C, hC⟩ := hψ.const_of_ae_hasDerivAt_zero hder
  have h1 := hC t right_mem_uIcc
  have h2 := hC 0 h0
  simp only [Pi.sub_apply, intervalIntegral.integral_same] at h1 h2
  linarith

/-! ### Exchange of the integrals -/

section Fub

variable {φ : ℂ → ℝ} {ζ : ℝ → ℝ} {G : ℝ × ℂ → ℝ} {b t : ℝ}

theorem fub_aux (hφ : Continuous φ) (hc : HasCompactSupport φ) (hG : Continuous G) (hb : ∀ p, |G p| ≤ b)
    (ht : 0 ≤ t) (hζ : IntervalIntegrable ζ volume 0 t) :
    Integrable (fun p : ℂ × ℝ => φ p.1 * (ζ p.2 * G (p.2, p.1))) (volume.prod (volume.restrict (Ioc 0 t))) := by
  have h1 : Integrable (fun p : ℂ × ℝ => φ p.1 * ζ p.2) (volume.prod (volume.restrict (Ioc 0 t))) :=
    (hφ.integrable_of_hasCompactSupport hc).mul_prod ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hζ)
  refine (h1.mul_bdd (g := fun p => G (p.2, p.1)) (c := b) (by fun_prop) (Eventually.of_forall fun p => hb _)).congr
    (Eventually.of_forall fun p => ?_)
  simp only; ring

theorem fub (hφ : Continuous φ) (hc : HasCompactSupport φ) (hG : Continuous G) (hb : ∀ p, |G p| ≤ b)
    (ht : 0 ≤ t) (hζ : IntervalIntegrable ζ volume 0 t) :
    Integrable (fun z => φ z * ∫ s in (0 : ℝ)..t, ζ s * G (s, z)) ∧
    ∫ z, φ z * ∫ s in (0 : ℝ)..t, ζ s * G (s, z) = ∫ s in (0 : ℝ)..t, ζ s * ∫ z, φ z * G (s, z) := by
  have h := fub_aux hφ hc hG hb ht hζ
  have e : ∀ z, φ z * ∫ s in (0 : ℝ)..t, ζ s * G (s, z) = ∫ s in Ioc 0 t, φ z * (ζ s * G (s, z)) := fun z => by
    rw [intervalIntegral.integral_of_le ht, integral_const_mul]
  simp only [e]
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h, intervalIntegral.integral_of_le ht]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)

end Fub

variable {W : ℝ → ℝ} {δ t : ℝ} {φ : ℂ → ℝ}

theorem b1 (hW : Continuous W) (hδ : 0 < δ) (p : ℝ × ℂ) : |((fl W δ p.1 p.2)⁻¹).re| ≤ δ⁻¹ :=
  (Complex.abs_re_le_norm _).trans (fl_inv hW hδ _ _)

theorem b2 (hW : Continuous W) (hδ : 0 < δ) (p : ℝ × ℂ) : |(((fl W δ p.1 p.2)⁻¹) ^ 2).re| ≤ (δ⁻¹) ^ 2 :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (fl_inv hW hδ _ _) 2)

/-- `log |f_t'|` tested. -/
theorem deriv_eq (hW : Continuous W) (hδ : 0 < δ) (ht : 0 ≤ t) {z : ℂ} (hz : δ ≤ z.im) :
    Real.log ‖deriv (revMap W t) z‖ = ∫ s in (0 : ℝ)..t, 2 * (((fl W δ s z)⁻¹) ^ 2).re := by
  rw [log_norm_deriv_revMap W hW ht (hδ.trans_le hz)]
  have hc : Continuous fun s => 2 * ((fl W δ s z)⁻¹) ^ 2 :=
    continuous_const.mul (((fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z).pow 2)
  have e : ∫ s in (0 : ℝ)..t, 2 / revMap W s z ^ 2 = ∫ s in (0 : ℝ)..t, 2 * ((fl W δ s z)⁻¹) ^ 2 :=
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [fl_eq hs.1 hz]; rw [inv_pow, div_eq_mul_inv]
  rw [e, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [Complex.mul_re]

/-- `log |f_t - Z_t|`. -/
theorem force_eq {ζ Z : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hζ : IntervalIntegrable ζ volume 0 t) (hZ : ∀ s ∈ Icc 0 t, Z s = Z 0 - 2 * (∫ x in (0 : ℝ)..s, ζ x) - W s)
    (hZζ : ∀ᵐ s, s ∈ Icc 0 t → Z s ≠ 0 ∧ ζ s = (Z s)⁻¹) {z : ℂ} (hz : δ ≤ z.im) :
    Real.log ‖fl W δ t z - Z t‖ = Real.log ‖z - Z 0‖ + ∫ s in (0 : ℝ)..t, 2 * ζ s * ((fl W δ s z)⁻¹).re := by
  have hinv : Continuous fun s => (fl W δ s z)⁻¹ := (fl_cont_time hW hδ z).inv₀ fun s => fl_ne hW hδ s z
  have hf0 : fl W δ 0 z = z := by
    rw [fl_eq le_rfl hz, OnePointExpansion.revMap_eq_sub_drift W hW (hδ.trans_le hz) le_rfl, hW0]; simp
  have hc1 : IntervalIntegrable (fun s => 2 * (fl W δ s z)⁻¹) volume 0 t := (continuous_const.mul hinv).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun s => ((2 * ζ s : ℝ) : ℂ)) volume 0 t := ⟨(hζ.const_mul 2).1.ofReal, (hζ.const_mul 2).2.ofReal⟩
  have h := log_chain hδ (y := fun s => fl W δ s z - Z s) (lam := fun s => ((2 * ζ s : ℝ) : ℂ) - 2 * (fl W δ s z)⁻¹)
    (g := fun s => 2 * ζ s * ((fl W δ s z)⁻¹).re) ht (hc2.sub hc1) (fun s hs => ?_)
    (fun s _ => by simpa using fl_im hW hδ s z) ?_ ?_
  · simpa only [hf0] using h
  · have hsub : uIcc 0 s ⊆ uIcc 0 t := by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2
    have e1 := fl_sub hW hδ z le_rfl hs.1
    rw [intervalIntegral.integral_sub (hc2.mono_set hsub) (hc1.mono_set hsub), intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, hZ s hs]
    rw [hW0, sub_zero] at e1
    push_cast
    linear_combination e1
  · exact (hζ.const_mul 2).mul_continuousOn (Complex.continuous_re.comp hinv).continuousOn
  · filter_upwards [hZζ] with s a hs
    obtain ⟨a1, a2⟩ := a hs
    have hy : fl W δ s z - Z s ≠ 0 := fun h0 => by
      have := fl_im hW hδ s z
      rw [sub_eq_zero.1 h0] at this
      simp at this; linarith
    have hZc : (Z s : ℂ) ≠ 0 := by exact_mod_cast a1
    have e : (((2 * ζ s : ℝ) : ℂ) - 2 * (fl W δ s z)⁻¹) / (fl W δ s z - Z s) = ((2 * ζ s : ℝ) : ℂ) * (fl W δ s z)⁻¹ := by
      rw [a2]; push_cast
      have := fl_ne hW hδ s z
      field_simp
    simp only [e]
    rw [Complex.re_ofReal_mul]

/-- **The tested mean.** -/
theorem NN_eq {γ r : ℝ} {ζ Z : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hζ : IntervalIntegrable ζ volume 0 t) (hZ : ∀ s ∈ Icc 0 t, Z s = Z 0 - 2 * (∫ x in (0 : ℝ)..s, ζ x) - W s)
    (hZζ : r ≠ 0 → ∀ᵐ s, s ∈ Icc 0 t → Z s ≠ 0 ∧ ζ s = (Z s)⁻¹)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) :
    ∫ z, (2 / γ * Real.log ‖revMap W t z‖ - r / γ * Real.log ‖revMap W t z - Z t‖ + corr γ (revMap W t) z) * φ z =
      NN γ r W ζ δ φ t - r / γ * ∫ z, φ z * Real.log ‖z - Z 0‖ := by
  have i0 := avg_int hφ hc (c0 hW hδ) t
  obtain ⟨i1, e1⟩ := fub hφ hc (c1 hW hδ) (b1 hW hδ) ht (hζ.const_mul 2)
  obtain ⟨i2, e2⟩ := fub (ζ := fun _ => 2) hφ hc (c2 hW hδ) (b2 hW hδ) ht (continuous_const.intervalIntegrable _ _)
  have i3 : Integrable fun z => φ z * Real.log ‖z - Z 0‖ := by
    have h := ((S05M6.locInt_log (Z 0 : ℂ) univ).integrableOn_compact_subset (subset_univ _) hc)
    have h2 := h.continuousOn_mul hφ.continuousOn hc
    refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 h2
    exact subset_tsupport φ (left_ne_zero_of_mul hz)
  have hp : ∀ z, (2 / γ * Real.log ‖revMap W t z‖ - r / γ * Real.log ‖revMap W t z - Z t‖ + corr γ (revMap W t) z) * φ z =
      2 / γ * (φ z * Real.log ‖fl W δ t z‖) - r / γ * (φ z * Real.log ‖z - Z 0‖) -
        r / γ * (φ z * ∫ s in (0 : ℝ)..t, 2 * ζ s * ((fl W δ s z)⁻¹).re) +
        Q γ * (φ z * ∫ s in (0 : ℝ)..t, 2 * (((fl W δ s z)⁻¹) ^ 2).re) := by
    intro z
    by_cases hz : z ∈ tsupport φ
    · have hz' := hs z hz
      rw [corr, deriv_eq hW hδ ht hz', ← fl_eq ht hz']
      by_cases hr : r = 0
      · rw [hr]; ring
      · rw [force_eq hW hW0 hδ ht hζ hZ (hZζ hr) hz']; ring
    · rw [image_eq_zero_of_notMem_tsupport hz]; ring
  simp only [hp]
  have j0 : Integrable fun z => 2 / γ * (φ z * Real.log ‖fl W δ t z‖) := i0.const_mul _
  have j01 : Integrable fun z => 2 / γ * (φ z * Real.log ‖fl W δ t z‖) - r / γ * (φ z * Real.log ‖z - Z 0‖) :=
    j0.sub (i3.const_mul _)
  have j02 : Integrable fun z => 2 / γ * (φ z * Real.log ‖fl W δ t z‖) - r / γ * (φ z * Real.log ‖z - Z 0‖) -
      r / γ * (φ z * ∫ s in (0 : ℝ)..t, 2 * ζ s * ((fl W δ s z)⁻¹).re) := j01.sub (i1.const_mul _)
  rw [integral_add j02 (i2.const_mul _), integral_sub j01 (i1.const_mul _), integral_sub j0 (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2, NN]
  have e3 : ∫ s in (0 : ℝ)..t, dens γ r W ζ δ φ s =
      Q γ * (∫ s in (0 : ℝ)..t, 2 * ∫ z, φ z * (((fl W δ s z)⁻¹) ^ 2).re) -
        r / γ * ∫ s in (0 : ℝ)..t, 2 * ζ s * ∫ z, φ z * ((fl W δ s z)⁻¹).re := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [dens, h1, h2, Q, Qc]; ring
    · exact (continuous_const.mul (continuous_const.mul (h2_cont hW hδ hφ hc))).intervalIntegrable _ _
    · exact ((hζ.const_mul 2).mul_continuousOn (h1_cont hW hδ hφ hc).continuousOn).const_mul _
  rw [e3, h0]
  ring

end MoT.S07C
