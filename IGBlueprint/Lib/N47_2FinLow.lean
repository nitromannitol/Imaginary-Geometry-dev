import IGBlueprint.Lib.N47_2FinIto

/-!
# Node 47.2, no full fusion: the supermartingale bound

If `-log Y + A exp (β L) Y ^ (-β)` has generator at most `C` while `Y` is in `[η, y₀]`, then `Y` falls to `η` before `y₀`
by time `T` with probability at most `(-log y + A y ^ (-β) + C T) / (-log η)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N47_2Fin

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {v w B : ℝ≥0 → Ω → ℝ} {y e n η y₀ : ℝ}

/-- The generator of `-log Y`. -/
def gLog (y e : ℝ) (v w B : ℝ≥0 → Ω → ℝ) : ℝ → Ω → ℝ :=
  gnq y e 0 (fun x => -Real.log x) (fun x => -x⁻¹) (fun x => (x ^ 2)⁻¹) v w B

/-- The generator of `exp (β L) Y ^ (-β)`. -/
def gPow (y e β : ℝ) (v w B : ℝ≥0 → Ω → ℝ) : ℝ → Ω → ℝ :=
  gnq y e (-β) (fun x => x ^ (-β)) (fun x => -β * x ^ (-β - 1)) (fun x => -β * ((-β - 1) * x ^ (-β - 2))) v w B

theorem log_calc : ContDiffOn ℝ 3 (fun x : ℝ => -Real.log x) (Ioi 0) ∧
    (∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -Real.log x) (-y⁻¹) y) ∧
    (∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -x⁻¹) ((y ^ 2)⁻¹) y) ∧
    ContinuousOn (fun x : ℝ => -x⁻¹) (Ioi 0) ∧ ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 0) := by
  have h0 : ∀ y ∈ Ioi (0 : ℝ), y ≠ 0 := fun y hy => ne_of_gt hy
  refine ⟨(Real.contDiffOn_log.mono fun y hy => h0 y hy).neg, fun y hy => (Real.hasDerivAt_log (h0 y hy)).neg,
    fun y hy => ?_, (continuousOn_id.inv₀ h0).neg, (continuousOn_pow 2).inv₀ fun y hy => pow_ne_zero 2 (h0 y hy)⟩
  exact (hasDerivAt_inv (h0 y hy)).neg.congr_deriv (neg_neg _)

theorem pow_calc (β : ℝ) : ContDiffOn ℝ 3 (fun x : ℝ => x ^ (-β)) (Ioi 0) ∧
    (∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => x ^ (-β)) (-β * y ^ (-β - 1)) y) ∧
    (∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => -β * x ^ (-β - 1)) (-β * ((-β - 1) * y ^ (-β - 2))) y) ∧
    ContinuousOn (fun x : ℝ => -β * x ^ (-β - 1)) (Ioi 0) ∧
    ContinuousOn (fun x : ℝ => -β * ((-β - 1) * x ^ (-β - 2))) (Ioi 0) := by
  have h0 : ∀ y ∈ Ioi (0 : ℝ), y ≠ 0 := fun y hy => ne_of_gt hy
  have hc : ∀ γ : ℝ, ContinuousOn (fun x : ℝ => x ^ γ) (Ioi 0) := fun γ y hy =>
    (Real.continuousAt_rpow_const _ _ (.inl (h0 y hy))).continuousWithinAt
  refine ⟨fun y hy => (Real.contDiffAt_rpow_const_of_ne (h0 y hy)).contDiffWithinAt,
    fun y hy => Real.hasDerivAt_rpow_const (.inl (h0 y hy)), fun y hy => ?_,
    continuousOn_const.mul (hc _), continuousOn_const.mul (continuousOn_const.mul (hc _))⟩
  refine ((Real.hasDerivAt_rpow_const (p := -β - 1) (.inl (h0 y hy))).const_mul (-β)).congr_deriv ?_
  rw [show -β - 1 - 1 = -β - 2 by ring]

/-- **The supermartingale bound.** -/
theorem measure_low_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓕 B P) (hv : Dens 𝓕 v) (hw : Dens 𝓕 w)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hy : y ∈ Icc η y₀) (hη : 0 < η) (hη1 : η < 1)
    (hy₀ : y₀ ≤ 1) (hn : 0 ≤ n) {A β C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (T : ℝ≥0) {G E : Set Ω}
    (hG : ∀ᵐ ω ∂P, ω ∈ G)
    (hJ : ∀ ω ∈ G, ∀ᵐ u ∂volume.restrict (Icc 0 (T : ℝ)), Yq y e v B u.toNNReal ω ∈ Icc η y₀ →
      gLog y e v w B u ω + A * gPow y e β v w B u ω ≤ C)
    (hE : ∀ ω ∈ G, ω ∈ E → ∃ t ≤ T, Yq y e v B t ω ≤ η ∧
      ∀ u ≤ t, |B u ω| < n ∧ Yq y e v B u ω < y₀ ∧ Gq v w u ω < n) :
    P E ≤ ENNReal.ofReal ((-Real.log y + A * y ^ (-β) + C * T) / (-Real.log η)) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := log_calc
  obtain ⟨p1, p2, p3, p4, p5⟩ := pow_calc β
  obtain ⟨i1, i2⟩ := ito_mean (e := e) (n := n) (ν := 0) hB hv hw hBc hB0 hy hη hn l1 l2 l3 T
  obtain ⟨j1, j2⟩ := ito_mean (e := e) (n := n) (ν := -β) hB hv hw hBc hB0 hy hη hn p1 p2 p3 T
  set σ := stq y e n η y₀ v w B T with hσ
  have hrg : ∀ ω (t : ℝ≥0), t ≤ σ ω → |B t ω| ≤ n ∧ Yq y e v B t ω ∈ Icc η y₀ ∧ Gq v w t ω ≤ n :=
    fun ω t ht => range_stq hv hw hBc hB0 hy hn ht
  have hl : 0 < -Real.log η := neg_pos.2 (Real.log_neg hη hη1)
  set f1 : Ω → ℝ := fun ω => Real.exp (-(0 * Iq w (σ ω) ω)) * -Real.log (Yq y e v B (σ ω) ω) -
    ∫ u in (0 : ℝ)..(σ ω), gLog y e v w B u ω with hf1
  set f2 : Ω → ℝ := fun ω => Real.exp (-(-β * Iq w (σ ω) ω)) * Yq y e v B (σ ω) ω ^ (-β) -
    ∫ u in (0 : ℝ)..(σ ω), gPow y e β v w B u ω with hf2
  have i1 : Integrable f1 P := i1
  have j1 : Integrable f2 P := j1
  have i2 : ∫ ω, f1 ω ∂P = -Real.log y := i2
  have j2 : ∫ ω, f2 ω ∂P = y ^ (-β) := j2
  set g : Ω → ℝ := fun ω => f1 ω + A * f2 ω + C * T with hg
  have hlow : ∀ ω ∈ G, -Real.log (Yq y e v B (σ ω) ω) ≤ g ω := fun ω hω => by
    have hY : ∀ u ≤ σ ω, η ≤ Yq y e v B u ω := fun u hu => (hrg ω u hu).2.1.1
    have k1 : IntervalIntegrable (fun u => gLog y e v w B u ω) volume 0 (σ ω) :=
      gnq_int hv hw hBc hη l1.continuousOn l4 l5 hY
    have k2 : IntervalIntegrable (fun u => gPow y e β v w B u ω) volume 0 (σ ω) :=
      gnq_int hv hw hBc hη p1.continuousOn p4 p5 hY
    have hσT : ((σ ω : ℝ≥0) : ℝ) ≤ T := stq_le T ω
    have k3 : (∫ u in (0 : ℝ)..(σ ω), gLog y e v w B u ω) + A * ∫ u in (0 : ℝ)..(σ ω), gPow y e β v w B u ω ≤ C * T := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add k1 (k2.const_mul A)]
      have hle : ∫ u in (0 : ℝ)..(σ ω), (gLog y e v w B u ω + A * gPow y e β v w B u ω) ≤ ∫ _u in (0 : ℝ)..(σ ω), C := by
        rw [intervalIntegral.integral_of_le (σ ω).coe_nonneg, intervalIntegral.integral_of_le (σ ω).coe_nonneg]
        refine integral_mono_ae (k1.add (k2.const_mul A)).1 (intervalIntegrable_const (c := C)).1 ?_
        have hsub : Ioc (0 : ℝ) (σ ω) ⊆ Icc 0 (T : ℝ) := fun u hu => ⟨hu.1.le, hu.2.trans hσT⟩
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hJ ω hω), ae_restrict_mem measurableSet_Ioc] with u h1 hu
        exact h1 (hrg ω _ (Real.toNNReal_le_iff_le_coe.2 hu.2)).2.1
      refine hle.trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left hσT hC
    have k4 : 0 ≤ Real.exp (-(-β * Iq w (σ ω) ω)) * Yq y e v B (σ ω) ω ^ (-β) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hη.le.trans (hY _ le_rfl)) _)
    have k5 := mul_nonneg hA k4
    simp only [hg, hf1, hf2, zero_mul, neg_zero, Real.exp_zero, one_mul]
    rw [mul_sub]
    linarith
  have hlog : ∀ ω, 0 ≤ -Real.log (Yq y e v B (σ ω) ω) := fun ω => by
    have := (hrg ω _ le_rfl).2.1
    linarith [Real.log_nonpos (hη.le.trans this.1) (this.2.trans hy₀)]
  have hg0 : ∀ᵐ ω ∂P, 0 ≤ g ω := by
    filter_upwards [hG] with ω hω using (hlog ω).trans (hlow ω hω)
  have hgi : Integrable g P := (i1.add (j1.const_mul A)).add (integrable_const _)
  have hmk := mul_meas_ge_le_integral_of_nonneg hg0 hgi (-Real.log η)
  have hgint : ∫ ω, g ω ∂P = -Real.log y + A * y ^ (-β) + C * T := by
    have s1 : Integrable (fun ω => f1 ω + A * f2 ω) P := i1.add (j1.const_mul A)
    show ∫ ω, (f1 ω + A * f2 ω + C * T) ∂P = _
    rw [integral_add s1 (integrable_const _), integral_add i1 (j1.const_mul A),
      integral_const_mul, i2, j2, integral_const, probReal_univ, one_smul]
  rw [hgint] at hmk
  have hsub : E ≤ᵐ[P] {ω | -Real.log η ≤ g ω} := by
    filter_upwards [hG] with ω hω hωE
    obtain ⟨t, htT, hSt, hu⟩ := hE ω hω hωE
    have hφt : 0 ≤ lvl y e n η y₀ v w B t ω := by
      simp only [lvl, le_max_iff]; right; left; left; linarith
    have hc := continuous_lvl (y := y) (e := e) (n := n) (η := η) (y₀ := y₀) hv hw hBc ω
    have hφσ : 0 ≤ lvl y e n η y₀ v w B (σ ω) ω := nonneg_at_hitting hc htT hφt
    have hσt : σ ω ≤ t := hittingBtwn_le_of_mem zero_le htT hφt
    obtain ⟨k1, k2, k3⟩ := hu _ hσt
    have r := hrg ω _ le_rfl
    have hYη : Yq y e v B (σ ω) ω = η := by
      simp only [lvl, le_max_iff] at hφσ
      rcases hφσ with h1 | (h1 | h1) | h1
      · linarith
      · exact le_antisymm (by linarith) r.2.1.1
      · linarith
      · linarith
    have := hlow ω hω
    rwa [hYη] at this
  have hreal : P.real E ≤ (-Real.log y + A * y ^ (-β) + C * T) / (-Real.log η) := by
    have h1 : P.real E ≤ P.real {ω | -Real.log η ≤ g ω} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    rw [le_div_iff₀ hl]
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hreal

end IGBlueprint.Lib.N47_2Fin
