import IGBlueprint.Lib.N51_2FinEnC

/-!
# Node 51.2, the length–area estimate: a random set near the negative axis

`energy_strip`: if a random set `G` comes within `3 h |x|` of `x < 0` with probability at most `C h ^ c`, then the
probability that it comes near a point where `Re Φ` is large is at most a constant over the width of the band.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N51_2Fin

/-- From the strip to the upper half-plane; the bottom line goes to the negative axis. -/
def zeta (ξ : ℂ) : ℂ := -Complex.exp (-ξ)

theorem zeta_pnt (a τ : ℝ) : zeta (pnt a τ) = -((Real.exp (-a) : ℝ) : ℂ) * Complex.exp (-(τ * Complex.I)) := by
  rw [zeta, pnt_eq, neg_add, Complex.exp_add, Complex.ofReal_exp]
  push_cast
  ring

theorem zeta_im (a τ : ℝ) : (zeta (pnt a τ)).im = Real.exp (-a) * Real.sin τ := by
  rw [zeta, Complex.neg_im, Complex.exp_im]
  simp [pnt]

theorem zeta_near {a a₀ τ τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ) (h1 : a₀ - (τ - τ₀) < a) (h2 : a < a₀) {z : ℂ}
    (hz : ‖z - zeta (pnt a₀ τ₀)‖ ≤ 2 * (zeta (pnt a₀ τ₀)).im) :
    ‖((-Real.exp (-a) : ℝ) : ℂ) - z‖ ≤ 3 * τ * Real.exp (-a) := by
  have hE := Real.exp_pos (-a₀)
  have hE1 : Real.exp (-a₀) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  have e1 : (zeta (pnt a₀ τ₀)).im ≤ Real.exp (-a₀) * τ₀ := by
    rw [zeta_im]
    exact mul_le_mul_of_nonneg_left (Real.sin_le hτ₀.le) hE.le
  have e2 : ‖zeta (pnt a₀ τ₀) - ((-Real.exp (-a₀) : ℝ) : ℂ)‖ ≤ Real.exp (-a₀) * τ₀ := by
    have h : zeta (pnt a₀ τ₀) - ((-Real.exp (-a₀) : ℝ) : ℂ) =
        -((Real.exp (-a₀) : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-τ₀ : ℝ) : ℂ)) - 1) := by
      rw [zeta_pnt]
      push_cast
      ring_nf
    rw [h, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hE.le]
    refine mul_le_mul_of_nonneg_left ?_ hE.le
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -τ₀)
    rwa [Real.norm_eq_abs, abs_neg, abs_of_pos hτ₀] at this
  have e3 : ‖((-Real.exp (-a) : ℝ) : ℂ) - ((-Real.exp (-a₀) : ℝ) : ℂ)‖ ≤ Real.exp (-a) * (τ - τ₀) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h : Real.exp (-a₀) = Real.exp (-a) * Real.exp (a - a₀) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.add_one_le_exp (a - a₀)
    have h4 := Real.exp_pos (-a)
    constructor
    · nlinarith
    · nlinarith
  have e4 : ((-Real.exp (-a) : ℝ) : ℂ) - z = (((-Real.exp (-a) : ℝ) : ℂ) - ((-Real.exp (-a₀) : ℝ) : ℂ)) -
      (zeta (pnt a₀ τ₀) - ((-Real.exp (-a₀) : ℝ) : ℂ)) - (z - zeta (pnt a₀ τ₀)) := by ring
  rw [e4]
  have h5 := norm_sub_le (((-Real.exp (-a) : ℝ) : ℂ) - ((-Real.exp (-a₀) : ℝ) : ℂ) -
      (zeta (pnt a₀ τ₀) - ((-Real.exp (-a₀) : ℝ) : ℂ))) (z - zeta (pnt a₀ τ₀))
  have h6 := norm_sub_le (((-Real.exp (-a) : ℝ) : ℂ) - ((-Real.exp (-a₀) : ℝ) : ℂ))
      (zeta (pnt a₀ τ₀) - ((-Real.exp (-a₀) : ℝ) : ℂ))
  have h7 : Real.exp (-a₀) * τ₀ ≤ Real.exp (-a) * τ₀ := mul_le_mul_of_nonneg_right hE1 hτ₀.le
  nlinarith

/-- An iterated integral over a part of the plane. -/
theorem iter_le {g : ℝ → ℝ → ℝ≥0∞} {W : ℂ → ℝ≥0∞} (hW : Measurable W) {A : Set ℝ} (hA : MeasurableSet A)
    {B : ℝ → Set ℝ} (hB : ∀ τ, MeasurableSet (B τ)) (h : ∀ τ ∈ A, ∀ a ∈ B τ, g a τ ≤ W (pnt a τ)) :
    ∫⁻ τ in A, ∫⁻ a in B τ, g a τ ≤ ∫⁻ ξ, W ξ := by
  calc ∫⁻ τ in A, ∫⁻ a in B τ, g a τ ≤ ∫⁻ τ in A, ∫⁻ a, W (pnt a τ) := by
        refine setLIntegral_mono' hA fun τ hτ => ?_
        exact (setLIntegral_mono' (hB τ) fun a ha => h τ hτ a ha).trans (setLIntegral_le_lintegral _ _)
    _ ≤ ∫⁻ τ, ∫⁻ a, W (pnt a τ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ q : ℝ × ℝ, W (pnt q.1 q.2) :=
        (lintegral_prod_symm _ (hW.comp continuous_pnt.measurable).aemeasurable).symm
    _ = ∫⁻ ξ, W ξ := by
        rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hW]
        rfl

theorem energy_strip {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ Strip) (hi : InjOn Φ Strip) (hm : MapsTo Φ Strip Strip)
    {c C α β p : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C) (hαβ : α < β)
    (htop : ∀ a : ℝ, a ≠ p → ∀ᶠ ξ in 𝓝[Strip] (pnt a π), (Φ ξ).re < α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : Ω → Set ℂ}
    (hGm : ∀ z, Measurable fun ω => Metric.infDist z (G ω))
    (hGp : ∀ x : ℝ, x < 0 → ∀ h : ℝ, 0 < h →
      P {ω | Metric.infDist (x : ℂ) (G ω) ≤ 3 * h * |x|} ≤ ENNReal.ofReal (C * h ^ c)) :
    P {ω | ∃ a₀ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < π ∧ β + 2 * Real.exp π ≤ (Φ (pnt a₀ τ₀)).re ∧
      ∃ z ∈ G ω, ‖z - zeta (pnt a₀ τ₀)‖ ≤ 2 * (zeta (pnt a₀ τ₀)).im} ≤
      ENNReal.ofReal (36 * π ^ 2 * C / (c * (β - α))) := by
  have hπ := Real.pi_pos
  have hab : 0 < β - α := by linarith
  set N : ℂ → Set Ω := fun ξ => {ω | Metric.infDist ((-Real.exp (-ξ.re) : ℝ) : ℂ) (G ω) ≤ 3 * ξ.im * Real.exp (-ξ.re)} with hN
  set S : Set (ℂ × Ω) := {q | q.2 ∈ N q.1} with hS
  have hSm : MeasurableSet S := by
    have h1 : Measurable (Function.uncurry fun (ξ : ℂ) (ω : Ω) =>
        Metric.infDist ((-Real.exp (-ξ.re) : ℝ) : ℂ) (G ω)) := by
      refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun ξ => hGm _
      refine (Metric.continuous_infDist_pt _).comp ?_
      fun_prop
    have h2 : Measurable fun q : ℂ × Ω => 3 * q.1.im * Real.exp (-q.1.re) := by fun_prop
    exact measurableSet_le h1 h2
  set W : ℂ → Ω → ℝ≥0∞ := fun ξ ω => S.indicator (fun q => ENNReal.ofReal (q.1.im ^ (-c)) * dens Φ α β q.1) (ξ, ω) with hW
  have hdm := measurable_dens hd α β
  have hWm : Measurable (Function.uncurry W) := by
    refine Measurable.indicator ?_ hSm
    have h1 : Measurable fun q : ℂ × Ω => ENNReal.ofReal (q.1.im ^ (-c)) := by fun_prop
    exact h1.mul (hdm.comp measurable_fst)
  -- the event
  have hsub : {ω | ∃ a₀ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < π ∧ β + 2 * Real.exp π ≤ (Φ (pnt a₀ τ₀)).re ∧
      ∃ z ∈ G ω, ‖z - zeta (pnt a₀ τ₀)‖ ≤ 2 * (zeta (pnt a₀ τ₀)).im} ⊆
      {ω | ENNReal.ofReal ((β - α) ^ 2 * c / (36 * π)) ≤ ∫⁻ ξ, W ξ ω} := by
    rintro ω ⟨a₀, τ₀, h0, h1, h2, z, hz, h3⟩
    refine (fan hd hm hc0 hc1 h0 h1 hαβ h2 htop).trans ?_
    refine iter_le (hWm.comp (measurable_id.prodMk measurable_const)) measurableSet_Ioo (fun τ => measurableSet_Ioo)
      fun τ hτ a ha => ?_
    have h4 : (pnt a τ, ω) ∈ S := by
      show Metric.infDist _ (G ω) ≤ 3 * τ * Real.exp (-a)
      refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_eq_norm]
      exact zeta_near h0 hτ.1 ha.1 ha.2 h3
    change _ ≤ S.indicator (fun q => ENNReal.ofReal (q.1.im ^ (-c)) * dens Φ α β q.1) (pnt a τ, ω)
    rw [indicator_of_mem h4]
    exact le_rfl
  -- the expectation
  have hexp : ∫⁻ ω, (∫⁻ ξ, W ξ ω) ∂P ≤ ENNReal.ofReal (C * (π * (β - α))) := by
    rw [lintegral_lintegral_swap (f := fun ω ξ => W ξ ω) (hWm.comp measurable_swap).aemeasurable]
    calc ∫⁻ ξ, (∫⁻ ω, W ξ ω ∂P) ≤ ∫⁻ ξ, ENNReal.ofReal C * dens Φ α β ξ := by
          refine lintegral_mono fun ξ => ?_
          by_cases hξ : ξ ∈ band Φ α β
          · have h1 : 0 < ξ.im := hξ.1.1
            have h2 : ∀ ω, W ξ ω = (N ξ).indicator (fun _ => ENNReal.ofReal (ξ.im ^ (-c)) * dens Φ α β ξ) ω := fun ω => rfl
            simp only [h2]
            have h3 : MeasurableSet (N ξ) := measurable_prodMk_left hSm
            rw [lintegral_indicator_const h3]
            have h4 : P (N ξ) ≤ ENNReal.ofReal (C * ξ.im ^ c) := by
              have h5 := hGp (-Real.exp (-ξ.re)) (neg_lt_zero.2 (Real.exp_pos _)) ξ.im h1
              rwa [abs_neg, abs_of_pos (Real.exp_pos _)] at h5
            calc _ ≤ ENNReal.ofReal (ξ.im ^ (-c)) * dens Φ α β ξ * ENNReal.ofReal (C * ξ.im ^ c) :=
                  mul_le_mul_right h4 _
              _ = ENNReal.ofReal (ξ.im ^ (-c)) * ENNReal.ofReal (C * ξ.im ^ c) * dens Φ α β ξ := by ring
              _ = _ := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 2
                  rw [Real.rpow_neg h1.le]
                  have := (Real.rpow_pos_of_pos h1 c).ne'
                  field_simp
          · have h1 : dens Φ α β ξ = 0 := indicator_of_notMem hξ _
            have h2 : ∀ ω, W ξ ω = 0 := fun ω => by
              simp only [hW, indicator_apply, h1, mul_zero, ite_self]
            simp [h1, h2]
      _ = ENNReal.ofReal C * ∫⁻ ξ, dens Φ α β ξ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (π * (β - α)) := by
          refine mul_le_mul_right ?_ _
          rw [dens, lintegral_indicator (isOpen_band hd α β).measurableSet]
          exact area_strip hd hi hm α β
      _ = _ := by rw [← ENNReal.ofReal_mul hC.le]
  have hδ : 0 < (β - α) ^ 2 * c / (36 * π) := by positivity
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div ?_ (by simpa using hδ) ENNReal.ofReal_ne_top).trans ?_)
  · exact (Measurable.lintegral_prod_left' hWm).aemeasurable
  · refine (ENNReal.div_le_div_right hexp _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos hδ]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp

end IGBlueprint.Lib.N51_2Fin
