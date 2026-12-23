import IGBlueprint.Lib.N39_3FinHil

/-!
# Node 39.3: cut functions and energy

`poinc`: the Poincaré inequality for tests of a bounded window. `cut_en`: the energy of `χ u` is the pairing of `u` with `χ² u` plus
`∫ u² |∇χ|²`. `cut_bd`: multiplication by a bounded smooth function with bounded gradient is bounded in energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N25_2 (integral_sq_translate_le integrable_norm_fderiv_sq)

variable {D U : Window}

theorem sq_int {u : ℂ → ℝ} (hu : Continuous u) (hc : HasCompactSupport u) : Integrable fun z => u z ^ 2 :=
  (hu.pow 2).integrable_of_hasCompactSupport (hc.mono fun x hx h => hx (by
    change u x ^ 2 = 0
    rw [h, zero_pow two_ne_zero]))

theorem poinc (hD : Bornology.IsBounded (points D)) : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ zeroSpace (D : Set ℂ),
    ∫ z, u z ^ 2 ≤ C * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hD.exists_norm_le
  set T := |R| + 1 with hT
  refine ⟨(2 * T) ^ 2, by positivity, fun u hu => ?_⟩
  have h1 := integral_sq_translate_le (hu.1.of_le (by simp)) hu.2.1 ((2 * T : ℝ) : ℂ) 0
  have h2 : ∀ z, (u (z + ((2 * T : ℝ) : ℂ)) - u (z + 0)) ^ 2 = u (z + ((2 * T : ℝ) : ℂ)) ^ 2 + u z ^ 2 := by
    intro z
    rw [add_zero]
    have h3 : u (z + ((2 * T : ℝ) : ℂ)) * u z = 0 := by
      by_contra h
      obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 h
      have h6 := hR _ (hu.2.2 (subset_tsupport _ h4))
      have h7 := hR _ (hu.2.2 (subset_tsupport _ h5))
      have h8 := norm_sub_le (z + ((2 * T : ℝ) : ℂ)) z
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h8
      linarith [le_abs_self R]
    linear_combination (-2) * h3
  simp only [h2] at h1
  have hi := sq_int hu.1.continuous hu.2.1
  rw [integral_add (hi.comp_add_right _) hi, integral_add_right_eq_self (fun z => u z ^ 2), sub_zero, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h1
  linarith [integral_nonneg (μ := volume) (f := fun z => u z ^ 2) fun z => sq_nonneg _]

theorem mul_zs {χ : ℂ → ℝ} (hχ : smooth χ) {u : ℂ → ℝ} (hu : u ∈ zeroSpace (D : Set ℂ)) : (fun z => χ z * u z) ∈ zeroSpace (D : Set ℂ) :=
  ⟨hχ.mul hu.1, hu.2.1.mul_left, (tsupport_mul_subset_right (f := χ) (g := u)).trans hu.2.2⟩

theorem mul_zs' {χ : ℂ → ℝ} (hχ : smooth χ) {u : ℂ → ℝ} (hu : u ∈ zeroSpace (D : Set ℂ)) {J : Set ℂ} (hJ : Disjoint (tsupport χ) J)
    (hU : points U = points D \ J) : (fun z => χ z * u z) ∈ zeroSpace (U : Set ℂ) := by
  have h := mul_zs hχ hu
  refine ⟨h.1, h.2.1, fun z hz => ?_⟩
  change z ∈ points U
  rw [hU]
  exact ⟨h.2.2 hz, fun hzJ => hJ.le_bot ⟨tsupport_mul_subset_left (f := χ) (g := u) hz, hzJ⟩⟩

theorem grad_mul {χ u : ℂ → ℝ} (hχ : smooth χ) (hu : smooth u) (z v : ℂ) :
    fderiv ℝ (fun z => χ z * u z) z v = χ z * fderiv ℝ u z v + u z * fderiv ℝ χ z v := by
  rw [fderiv_fun_mul (hχ.differentiable (by simp) z) (hu.differentiable (by simp) z)]
  simp

/-- **The energy of the cut function.** -/
theorem cut_en {χ u : ℂ → ℝ} (hχ : smooth χ) (hu : smooth u) (hc : HasCompactSupport u) :
    ∫ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 =
      (∫ z, gradInner u (fun z => χ z ^ 2 * u z) z) + ∫ z, u z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
  have hχ2 : smooth fun z => χ z ^ 2 := hχ.pow 2
  have hDu : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have hDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hD2 : Continuous (fderiv ℝ fun z => χ z ^ 2 * u z) := (hχ2.mul hu).continuous_fderiv (by simp)
  have i1 : Integrable fun z => gradInner u (fun z => χ z ^ 2 * u z) z := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ((hc.fderiv ℝ).mono fun z hz h => hz ?_)
    · unfold gradInner; fun_prop
    · change fderiv ℝ u z 1 * fderiv ℝ (fun z => χ z ^ 2 * u z) z 1 +
        fderiv ℝ u z Complex.I * fderiv ℝ (fun z => χ z ^ 2 * u z) z Complex.I = 0
      rw [h]; simp
  have i2 : Integrable fun z => u z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (by have := hu.continuous; fun_prop) (hc.mono fun z hz h => hz ?_)
    change u z ^ 2 * _ = 0
    rw [h]; simp
  rw [← integral_add i1 i2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 = gradInner u (fun z => χ z ^ 2 * u z) z + u z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2
  have e : ∀ v, fderiv ℝ (fun z => χ z ^ 2) z v = 2 * χ z * fderiv ℝ χ z v := fun v => by
    have := grad_mul hχ hχ z v
    have e1 : (fun z => χ z ^ 2) = fun z => χ z * χ z := funext fun z => sq _
    rw [e1, this]; ring
  rw [norm_fderiv_sq_eq_gradInner, norm_fderiv_sq_eq_gradInner]
  unfold gradInner
  simp only [grad_mul hχ hu, grad_mul hχ2 hu, e]
  ring

/-- **Multiplication is bounded in energy.** -/
theorem cut_bd (hD : Bornology.IsBounded (points D)) {χ : ℂ → ℝ} (hχ : smooth χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ zeroSpace (D : Set ℂ), ∫ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ C * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  obtain ⟨P, hP, hPu⟩ := poinc hD
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuous hχ.continuous
  obtain ⟨b, hb⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  refine ⟨2 * a ^ 2 + 2 * b ^ 2 * P + 1, by positivity, fun u hu => ?_⟩
  have hE := integrable_norm_fderiv_sq (hu.1.of_le (by simp)) hu.2.1
  have hE0 : 0 ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs := sq_int hu.1.continuous hu.2.1
  have h1 : ∀ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ 2 * a ^ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * b ^ 2 * u z ^ 2 := by
    intro z
    have e : fderiv ℝ (fun z => χ z * u z) z = χ z • fderiv ℝ u z + u z • fderiv ℝ χ z :=
      fderiv_fun_mul (hχ.differentiable (by simp) z) (hu.1.differentiable (by simp) z)
    have h2 : ‖fderiv ℝ (fun z => χ z * u z) z‖ ≤ a * ‖fderiv ℝ u z‖ + b * |u z| := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ha z) (norm_nonneg _)
      · rw [norm_smul, mul_comm, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [← sq_abs (u z)]
    nlinarith [sq_nonneg (a * ‖fderiv ℝ u z‖ - b * |u z|)]
  calc ∫ z, ‖fderiv ℝ (fun z => χ z * u z) z‖ ^ 2 ≤ ∫ z, (2 * a ^ 2 * ‖fderiv ℝ u z‖ ^ 2 + 2 * b ^ 2 * u z ^ 2) :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((hE.const_mul _).add (hs.const_mul _)) (.of_forall h1)
    _ = 2 * a ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) + 2 * b ^ 2 * ∫ z, u z ^ 2 := by
        rw [integral_add (hE.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hPu u hu) (show 0 ≤ 2 * b ^ 2 by positivity)
        nlinarith

/-- **The cut off function** for a plateau: `0` where `g ≤ 1/2`, `1` where `g = 1`. -/
theorem exists_step : ∃ S : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S ∧ (∀ t ≤ 1 / 2, S t = 0) ∧ S 1 = 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ t, |deriv S t| ≤ C := by
  let S : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  have hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 : ∀ t ≤ 1 / 2, S t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ t, 1 ≤ t → S t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  refine ⟨S, hS, h0, h1 1 le_rfl, ?_⟩
  have hd : Continuous (deriv S) := hS.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨|C| + 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · have := hC t ht
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  · have : deriv S t = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · have : S =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with s hs using h0 s (le_of_lt hs)
        rw [this.deriv_eq, deriv_const]
      · have : S =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (show 1 < t by linarith)] with s hs using h1 s (le_of_lt hs)
        rw [this.deriv_eq, deriv_const]
    rw [this, abs_zero]; positivity

end IGBlueprint.Lib.N39_3Fin
