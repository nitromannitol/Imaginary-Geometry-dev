import Mathlib

/-!
# A10a, part A: second moments of an integrated random field (abstract)

`l2_zero`: `D_ε(ω, w)` with second moments bounded uniformly for `w` in the support of `φ`, and covariances which tend to zero off the diagonal; then
`∫ φ(w) D_ε(w) dw → 0` in `L²`. The text: "Its second moments are locally bounded uniformly for small ε. [...] the covariance tends to zero off
the diagonal. By dominated convergence the centered error integrated against any compact test tends to zero in `L²`."
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S03A10A

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem sq_eLpNorm (f : Ω → ℝ) : eLpNorm f 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := f) (p := 2) two_ne_zero
  have e : ((2 : ℝ≥0) : ℝ) = 2 := rfl
  rw [e, ENNReal.rpow_two] at h
  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, h]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem eLpNorm_eq_sqrt {f : Ω → ℝ} (h : Integrable (fun ω => f ω ^ 2) P) :
    eLpNorm f 2 P = ENNReal.ofReal (√(∫ ω, f ω ^ 2 ∂P)) := by
  have h1 := sq_eLpNorm (P := P) f
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun ω => sq_nonneg _),
    ← Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (f ω)), ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h1
  exact ENNReal.rpow_left_injective two_ne_zero (by simpa using h1)

/-- Cauchy–Schwarz. -/
theorem abs_mul_le {f g : Ω → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (h1 : eLpNorm f 2 P ≤ ENNReal.ofReal a) (h2 : eLpNorm g 2 P ≤ ENNReal.ofReal b) :
    ∫ ω, ‖f ω * g ω‖ ∂P ≤ a * b := by
  have h3 : eLpNorm (f * g) 1 P ≤ eLpNorm f 2 P * eLpNorm g 2 P := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg.1 hf.1
    simpa using this
  have h4 : ∫⁻ ω, ‖f ω * g ω‖ₑ ∂P ≤ ENNReal.ofReal (a * b) := by
    rw [ENNReal.ofReal_mul ha]
    rw [eLpNorm_one_eq_lintegral_enorm] at h3
    exact h3.trans (mul_le_mul' h1 h2)
  rw [integral_norm_eq_lintegral_enorm (f := fun ω => f ω * g ω) (hf.1.mul hg.1)]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ha hb) h4

theorem l2_zero [IsProbabilityMeasure P] {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) {D : ℝ → Ω × ℂ → ℝ} {C ε₀ : ℝ}
    (h0 : 0 < ε₀) (hC : 0 ≤ C) (hm : ∀ ε, Measurable (D ε))
    (h2 : ∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ tsupport φ, eLpNorm (fun ω => D ε (ω, w)) 2 P ≤ ENNReal.ofReal C)
    (hz : ∀ w ∈ tsupport φ, ∀ w' ∈ tsupport φ, w ≠ w' → Tendsto (fun ε => ∫ ω, D ε (ω, w) * D ε (ω, w') ∂P) (𝓝[>] 0) (𝓝 0)) :
    (∀ ε ∈ Ioo 0 ε₀, ∀ᵐ ω ∂P, Integrable fun w => φ w * D ε (ω, w)) ∧
      Tendsto (fun ε => eLpNorm (fun ω => ∫ w, φ w * D ε (ω, w)) 2 P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hφ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set K := tsupport φ with hK
  have hKm : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  set ν : Measure ℂ := volume.restrict K with hν
  have hfin : IsFiniteMeasure ν := ⟨by rw [hν, Measure.restrict_apply_univ]; exact hc.isCompact.measure_lt_top⟩
  have hsupp : ∀ ε ω, Function.support (fun w => φ w * D ε (ω, w)) ⊆ K := fun ε ω w hw =>
    subset_tsupport _ (left_ne_zero_of_mul hw)
  have hKae : ∀ᵐ w ∂ν, w ∈ K := ae_restrict_mem hKm
  have hF : ∀ ε, Measurable fun p : Ω × ℂ => φ p.2 * D ε p := fun ε => (hφ.measurable.comp measurable_snd).mul (hm ε)
  have hs : ∀ ε w, Measurable fun ω => φ w * D ε (ω, w) := fun ε w => (hF ε).comp measurable_prodMk_right
  have hb : ∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ K, eLpNorm (fun ω => φ w * D ε (ω, w)) 2 P ≤ ENNReal.ofReal (M * C) := fun ε hε w hw => by
    have := eLpNorm_const_smul_le (c := φ w) (f := fun ω => D ε (ω, w)) (p := 2) (μ := P)
    refine this.trans ?_
    rw [ENNReal.ofReal_mul hM0]
    refine mul_le_mul' ?_ (h2 ε hε w hw)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM w)
  have hMem : ∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ K, MemLp (fun ω => φ w * D ε (ω, w)) 2 P := fun ε hε w hw =>
    ⟨(hs ε w).aestronglyMeasurable, (hb ε hε w hw).trans_lt ENNReal.ofReal_lt_top⟩
  have hMC : 0 ≤ M * C := mul_nonneg hM0 hC
  have hp : ∀ᵐ q ∂(ν.prod ν), q.1 ∈ K ∧ q.2 ∈ K := by
    have := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae hKae
    have h' := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae hKae
    filter_upwards [this, h'] with q h1 h2 using ⟨h1, h2⟩
  have hH : ∀ ε ∈ Ioo 0 ε₀, Integrable (fun q : Ω × (ℂ × ℂ) => (φ q.2.1 * D ε (q.1, q.2.1)) * (φ q.2.2 * D ε (q.1, q.2.2)))
      (P.prod (ν.prod ν)) := fun ε hε => by
    have hmH : Measurable fun q : Ω × (ℂ × ℂ) => (φ q.2.1 * D ε (q.1, q.2.1)) * (φ q.2.2 * D ε (q.1, q.2.2)) :=
      ((hF ε).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        ((hF ε).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    refine (integrable_prod_iff' hmH.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hp] with q hq using (hMem ε hε q.1 hq.1).integrable_mul (hMem ε hε q.2 hq.2)
    · refine Integrable.of_bound (hmH.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ((M * C) * (M * C)) ?_
      filter_upwards [hp] with q hq
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact abs_mul_le hMC hMC (hMem ε hε q.1 hq.1) (hMem ε hε q.2 hq.2) (hb ε hε _ hq.1) (hb ε hε _ hq.2)
  have hI : ∀ ε ∈ Ioo 0 ε₀, Integrable (fun p : Ω × ℂ => φ p.2 * D ε p) (P.prod ν) := fun ε hε => by
    refine (integrable_prod_iff' (hF ε).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hKae] with w hw using (hMem ε hε w hw).integrable one_le_two
    · refine Integrable.of_bound ((hF ε).norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable (M * C) ?_
      filter_upwards [hKae] with w hw
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h1 : eLpNorm (fun _ : Ω => (1 : ℝ)) 2 P ≤ ENNReal.ofReal 1 := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P)]; simp
      have := abs_mul_le hMC zero_le_one (hMem ε hε w hw) (memLp_const (1 : ℝ)) (hb ε hε w hw) h1
      simpa using this
  have hset : ∀ ε ω, ∫ w, φ w * D ε (ω, w) = ∫ w, φ w * D ε (ω, w) ∂ν := fun ε ω =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      by_contra h; exact hw (hsupp ε ω h)).symm
  refine ⟨fun ε hε => ?_, ?_⟩
  · filter_upwards [(hI ε hε).prod_right_ae] with ω hω
    exact (integrableOn_iff_integrable_of_support_subset (hsupp ε ω)).1 hω
  set J : ℝ → ℝ := fun ε => ∫ q, ∫ ω, (φ q.1 * D ε (ω, q.1)) * (φ q.2 * D ε (ω, q.2)) ∂P ∂(ν.prod ν) with hJ
  have hsq : ∀ ε ω, (∫ w, φ w * D ε (ω, w)) ^ 2 =
      ∫ q : ℂ × ℂ, (φ q.1 * D ε (ω, q.1)) * (φ q.2 * D ε (ω, q.2)) ∂(ν.prod ν) := fun ε ω => by
    rw [hset, sq]
    exact (integral_prod_mul (fun w => φ w * D ε (ω, w)) (fun w => φ w * D ε (ω, w))).symm
  have hval : ∀ ε ∈ Ioo 0 ε₀, eLpNorm (fun ω => ∫ w, φ w * D ε (ω, w)) 2 P = ENNReal.ofReal (√(J ε)) := fun ε hε => by
    have h3 : Integrable (fun ω => (∫ w, φ w * D ε (ω, w)) ^ 2) P := by
      simp_rw [hsq]; exact (hH ε hε).integral_prod_left
    rw [eLpNorm_eq_sqrt h3]
    simp_rw [hsq]
    rw [integral_integral_swap (hH ε hε)]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT h0
  have hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have hd : ∀ᵐ q ∂(ν.prod ν), q.1 ≠ q.2 := by
      have hms : MeasurableSet {q : ℂ × ℂ | q.1 ≠ q.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
      refine (Measure.ae_prod_iff_ae_ae hms).2 (Eventually.of_forall fun w => ae_restrict_of_ae ?_)
      change ∀ᵐ y : ℂ, w ≠ y
      rw [ae_iff]; simp
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν.prod ν) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε q => ∫ ω, (φ q.1 * D ε (ω, q.1)) * (φ q.2 * D ε (ω, q.2)) ∂P) (f := fun _ => 0) (fun _ => (M * C) * (M * C)) ?_ ?_
      (integrable_const _) ?_
    · simpa using this
    · filter_upwards [hev] with ε hε using (hH ε hε).integral_prod_right.aestronglyMeasurable
    · filter_upwards [hev] with ε hε
      filter_upwards [hp] with q hq
      exact (norm_integral_le_integral_norm _).trans
        (abs_mul_le hMC hMC (hMem ε hε q.1 hq.1) (hMem ε hε q.2 hq.2) (hb ε hε _ hq.1) (hb ε hε _ hq.2))
    · filter_upwards [hp, hd] with q hq hne
      have := (hz q.1 hq.1 q.2 hq.2 hne).const_mul (φ q.1 * φ q.2)
      rw [mul_zero] at this
      refine this.congr fun ε => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  have := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp hJ0)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with ε hε using (hval ε hε).symm

end MoT.S03A10A
