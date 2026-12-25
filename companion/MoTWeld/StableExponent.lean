import Mathlib

/-!
# The exponent of a planar stable subordinator

`expo Λ ξ = ∫ (1 - exp (i ξ·z)) dΛ` is continuous and homogeneous of degree `α`, and its real part is at least `c |ξ|^α` because the directions of `Λ`
have full support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace MoT.Weld.StableDensity

/-- `exp (i u)`. -/
def cs (u : ℝ) : ℂ := Complex.exp ((u : ℂ) * Complex.I)

/-- The scalar product. -/
def dt (ξ z : ℝ × ℝ) : ℝ := ξ.1 * z.1 + ξ.2 * z.2

/-- The exponent. -/
def expo (Λ : Measure (ℝ × ℝ)) (ξ : ℝ × ℝ) : ℂ := ∫ z, (1 - cs (dt ξ z)) ∂Λ

theorem continuous_cs : Continuous cs := by unfold cs; fun_prop

theorem continuous_dt : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => dt p.1 p.2 := by unfold dt; fun_prop

theorem norm_cs (u : ℝ) : ‖cs u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem cs_re (u : ℝ) : (cs u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u

theorem dt_smul (t : ℝ) (ξ z : ℝ × ℝ) : dt (t • ξ) z = t * dt ξ z := by simp [dt]; ring

theorem norm_one_sub_cs (u : ℝ) : ‖1 - cs u‖ ≤ |u| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
  rwa [mul_comm, ← norm_neg, neg_sub] at h

theorem abs_dt_le {ξ z : ℝ × ℝ} (h : 0 < z.1 ∧ 0 < z.2) : |dt ξ z| ≤ ‖ξ‖ * (z.1 + z.2) := by
  have h1 : |ξ.1| ≤ ‖ξ‖ := norm_fst_le ξ
  have h2 : |ξ.2| ≤ ‖ξ‖ := norm_snd_le ξ
  calc |dt ξ z| ≤ |ξ.1 * z.1| + |ξ.2 * z.2| := abs_add_le _ _
    _ = |ξ.1| * z.1 + |ξ.2| * z.2 := by rw [abs_mul, abs_mul, abs_of_pos h.1, abs_of_pos h.2]
    _ ≤ ‖ξ‖ * z.1 + ‖ξ‖ * z.2 := add_le_add (mul_le_mul_of_nonneg_right h1 h.1.le) (mul_le_mul_of_nonneg_right h2 h.2.le)
    _ = _ := by ring

theorem bound {ξ z : ℝ × ℝ} {M : ℝ} (hM : ‖ξ‖ ≤ M) (h : 0 < z.1 ∧ 0 < z.2) : ‖1 - cs (dt ξ z)‖ ≤ (2 + M) * min 1 (z.1 + z.2) := by
  have h0 : 0 ≤ M := (norm_nonneg ξ).trans hM
  have hs : 0 < z.1 + z.2 := add_pos h.1 h.2
  rcases le_total (z.1 + z.2) 1 with h1 | h1
  · rw [min_eq_right h1]
    calc _ ≤ _ := norm_one_sub_cs _
      _ ≤ _ := abs_dt_le h
      _ ≤ (2 + M) * (z.1 + z.2) := mul_le_mul_of_nonneg_right (by linarith) hs.le
  · rw [min_eq_left h1]
    calc _ ≤ ‖(1 : ℂ)‖ + ‖cs (dt ξ z)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_cs, norm_one]; norm_num
      _ ≤ _ := by linarith

section Exponent

variable {Λ : Measure (ℝ × ℝ)} {α : ℝ}

theorem integrable_min (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) :
    Integrable (fun z : ℝ × ℝ => min 1 (z.1 + z.2)) Λ := by
  refine ⟨(by fun_prop : Continuous fun z : ℝ × ℝ => min 1 (z.1 + z.2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact hs
  · filter_upwards [hp] with z hz
    exact le_min zero_le_one (add_pos hz.1 hz.2).le

theorem continuous_kernel (ξ : ℝ × ℝ) : Continuous fun z => 1 - cs (dt ξ z) :=
  continuous_const.sub (continuous_cs.comp (continuous_dt.comp (Continuous.prodMk_right ξ)))

theorem integrable_kernel (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) (ξ : ℝ × ℝ) :
    Integrable (fun z => 1 - cs (dt ξ z)) Λ := by
  refine ((integrable_min hp hs).const_mul (2 + ‖ξ‖)).mono' (continuous_kernel ξ).aestronglyMeasurable ?_
  filter_upwards [hp] with z hz
  exact bound le_rfl hz

theorem continuous_expo (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) :
    Continuous (expo Λ) := by
  refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
  refine continuousAt_of_dominated (bound := fun z => (2 + (‖ξ₀‖ + 1)) * min 1 (z.1 + z.2))
    (Eventually.of_forall fun ξ => (continuous_kernel ξ).aestronglyMeasurable) ?_ ((integrable_min hp hs).const_mul _)
    (Eventually.of_forall fun z => ?_)
  · have h : ∀ᶠ ξ : ℝ × ℝ in 𝓝 ξ₀, ‖ξ‖ < ‖ξ₀‖ + 1 := continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [h] with ξ hξ
    filter_upwards [hp] with z hz
    exact bound hξ.le hz
  · exact (continuous_const.sub (continuous_cs.comp (continuous_dt.comp (Continuous.prodMk_left z)))).continuousAt

theorem expo_smul (hc : ∀ t : ℝ, 0 < t → Λ.map (fun z => (t * z.1, t * z.2)) = ENNReal.ofReal (t ^ α) • Λ) {t : ℝ} (ht : 0 < t)
    (ξ : ℝ × ℝ) : expo Λ (t • ξ) = (t ^ α : ℝ) * expo Λ ξ := by
  have h1 : ∫ z, (1 - cs (dt ξ z)) ∂Λ.map (fun z => (t * z.1, t * z.2)) = ∫ z, (1 - cs (dt ξ (t * z.1, t * z.2))) ∂Λ :=
    integral_map (by fun_prop : Measurable fun z : ℝ × ℝ => (t * z.1, t * z.2)).aemeasurable
      (continuous_kernel ξ).aestronglyMeasurable
  rw [hc t ht, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)] at h1
  have h2 : ∀ z, dt (t • ξ) z = dt ξ (t * z.1, t * z.2) := fun z => by simp [dt]; ring
  unfold expo
  simp_rw [h2]
  rw [← h1, Complex.real_smul]

theorem expo_re (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤) (ξ : ℝ × ℝ) :
    (expo Λ ξ).re = ∫ z, (1 - Real.cos (dt ξ z)) ∂Λ ∧ Integrable (fun z => 1 - Real.cos (dt ξ z)) Λ := by
  have e : ∀ z, RCLike.re (1 - cs (dt ξ z)) = 1 - Real.cos (dt ξ z) := fun z => by
    simp [cs_re]
  have h1 := integral_re (integrable_kernel hp hs ξ)
  have h2 := (integrable_kernel hp hs ξ).re
  simp_rw [e] at h1 h2
  exact ⟨h1.symm, h2⟩

/-- The real part vanishes only at the origin: the directions have full support. -/
theorem expo_re_pos (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤)
    (hc : ∀ t : ℝ, 0 < t → Λ.map (fun z => (t * z.1, t * z.2)) = ENNReal.ofReal (t ^ α) • Λ)
    (hr : ∀ a b : ℝ, 0 < a → a < b → 0 < Λ {z | a * z.2 < z.1 ∧ z.1 < b * z.2}) {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) : 0 < (expo Λ ξ).re := by
  have h0 : ∀ η : ℝ × ℝ, ∀ z, 0 ≤ 1 - Real.cos (dt η z) := fun η z => sub_nonneg.2 (Real.cos_le_one _)
  refine lt_of_le_of_ne (by rw [(expo_re hp hs ξ).1]; exact integral_nonneg (h0 ξ)) fun h => ?_
  -- on all scales the cosine is one
  have h1 : ∀ n : ℕ, ∀ᵐ z ∂Λ, Real.cos (((n : ℝ) + 1)⁻¹ * dt ξ z) = 1 := fun n => by
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have h2 : (expo Λ (((n : ℝ) + 1)⁻¹ • ξ)).re = 0 := by rw [expo_smul hc hn, Complex.re_ofReal_mul, ← h, mul_zero]
    obtain ⟨h3, h4⟩ := expo_re hp hs (((n : ℝ) + 1)⁻¹ • ξ)
    rw [h3, integral_eq_zero_iff_of_nonneg (h0 _) h4] at h2
    filter_upwards [h2] with z hz
    have h5 : 1 - Real.cos (dt (((n : ℝ) + 1)⁻¹ • ξ) z) = 0 := hz
    rw [dt_smul] at h5
    linarith
  have h2 : ∀ᵐ z ∂Λ, dt ξ z = 0 := by
    filter_upwards [ae_all_iff.2 h1] with z hz
    obtain ⟨n, hn⟩ := exists_nat_gt |dt ξ z|
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : |((n : ℝ) + 1)⁻¹ * dt ξ z| < 2 * π := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hn1), inv_mul_lt_iff₀ hn1]
      nlinarith [Real.pi_gt_three, abs_nonneg (dt ξ z)]
    have h4 := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h3).1 (abs_lt.1 h3).2).1 (hz n)
    exact (mul_eq_zero.1 h4).resolve_left (inv_pos.2 hn1).ne'
  -- a cone which avoids the line
  set a : ℝ := 1 + |ξ.2| / |ξ.1| with ha
  have ha0 : 0 < a := by positivity
  refine (hr a (a + 1) ha0 (by linarith)).ne' ?_
  refine measure_mono_null (t := {z | ¬((0 < z.1 ∧ 0 < z.2) ∧ dt ξ z = 0)}) (fun z hz hz' => ?_) (ae_iff.1 (hp.and h2))
  obtain ⟨⟨z1, z2⟩, h3⟩ := hz'
  have h4 : |ξ.1| * z.1 = |ξ.2| * z.2 := by
    rw [← abs_of_pos z1, ← abs_of_pos z2, ← abs_mul, ← abs_mul, ← abs_neg (ξ.2 * z.2)]
    congr 1
    unfold dt at h3
    linarith
  rcases eq_or_ne ξ.1 0 with h5 | h5
  · rw [h5, abs_zero, zero_mul, eq_comm, mul_eq_zero, abs_eq_zero] at h4
    exact hξ (Prod.ext h5 (h4.resolve_right z2.ne'))
  · have h6 : 0 < |ξ.1| := abs_pos.2 h5
    have h7 : |ξ.1| * (a * z.2) = |ξ.1| * z.2 + |ξ.2| * z.2 := by rw [ha]; field_simp
    have h8 := mul_lt_mul_of_pos_left hz.1 h6
    rw [h7, h4] at h8
    have := mul_pos h6 z2
    linarith

/-- **Growth of the real part.** -/
theorem expo_lower (hp : ∀ᵐ z ∂Λ, 0 < z.1 ∧ 0 < z.2) (hs : ∫⁻ z, ENNReal.ofReal (min 1 (z.1 + z.2)) ∂Λ < ⊤)
    (hc : ∀ t : ℝ, 0 < t → Λ.map (fun z => (t * z.1, t * z.2)) = ENNReal.ofReal (t ^ α) • Λ)
    (hr : ∀ a b : ℝ, 0 < a → a < b → 0 < Λ {z | a * z.2 < z.1 ∧ z.1 < b * z.2}) (hα : 0 < α) :
    ∃ c > 0, ∀ ξ, c * ‖ξ‖ ^ α ≤ (expo Λ ξ).re := by
  have hne : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := ⟨(1, 0), by simp [Prod.norm_def]⟩
  obtain ⟨η, h1, h2⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn hne
    (Complex.continuous_re.comp (continuous_expo hp hs)).continuousOn
  have hη : η ≠ 0 := fun h => by simp [h] at h1
  refine ⟨(expo Λ η).re, expo_re_pos hp hs hc hr hη, fun ξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [norm_zero, Real.zero_rpow hα.ne', mul_zero, (expo_re hp hs 0).1]
    exact integral_nonneg fun z => sub_nonneg.2 (Real.cos_le_one _)
  · have h3 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have h4 : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
    have h5 : (expo Λ η).re ≤ (expo Λ (‖ξ‖⁻¹ • ξ)).re := h2 h4
    have h6 : expo Λ ξ = (‖ξ‖ ^ α : ℝ) * expo Λ (‖ξ‖⁻¹ • ξ) := by
      rw [← expo_smul hc h3, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
    rw [h6, Complex.re_ofReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg h3.le _)

end Exponent

/-- A stretched exponential is integrable in the plane. -/
theorem integrable_stretched {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    Integrable (fun ξ : ℝ × ℝ => Real.exp (-(a * ‖ξ‖ ^ α))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / α)
  have hn3 : 3 ≤ α * n := by rw [div_lt_iff₀ hα] at hn; linarith
  set K : ℝ := 8 * (1 + n.factorial / a ^ n) with hK
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hd : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3 := by simp; norm_num
  refine ((integrable_one_add_norm (μ := (volume : Measure (ℝ × ℝ))) hd).const_mul K).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hα.le)).neg).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  set r := ‖ξ‖
  have hr : 0 ≤ r := norm_nonneg _
  have e : (1 + r) ^ (-(3 : ℝ)) = ((1 + r) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hq : 0 ≤ (n.factorial : ℝ) / a ^ n := by positivity
  rcases le_total r 1 with h1 | h1
  · have h2 : Real.exp (-(a * r ^ α)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h3 : (1 + r) ^ 3 ≤ 8 := by
      calc (1 + r) ^ 3 ≤ 2 ^ 3 := by gcongr; linarith
        _ = 8 := by norm_num
    calc _ ≤ 1 * (8 : ℝ) := mul_le_mul h2 h3 (by positivity) zero_le_one
      _ ≤ K := by rw [hK]; linarith
  · have h2 := Real.pow_div_factorial_le_exp (x := a * r ^ α) (by positivity) n
    have h3 : r ^ 3 ≤ (r ^ α) ^ n := by
      rw [← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr, ← Real.rpow_natCast r 3]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast hn3)
    have h4 : a ^ n * r ^ 3 / n.factorial ≤ Real.exp (a * r ^ α) := by
      refine le_trans ?_ h2
      rw [mul_pow]
      gcongr
    have h5 : (1 + r) ^ 3 ≤ 8 * r ^ 3 := by
      calc (1 + r) ^ 3 ≤ (2 * r) ^ 3 := by gcongr; linarith
        _ = _ := by ring
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    calc (1 + r) ^ 3 ≤ 8 * r ^ 3 := h5
      _ = a ^ n * r ^ 3 / n.factorial * (8 * (n.factorial / a ^ n)) := by field_simp
      _ ≤ Real.exp (a * r ^ α) * K := by
        refine mul_le_mul h4 ?_ (by positivity) (Real.exp_pos _).le
        rw [hK]; linarith

end MoT.Weld.StableDensity
