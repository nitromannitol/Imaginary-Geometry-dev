import IGBlueprint.Lib.N76_1PotentialSmoothing
import IGBlueprint.Lib.N76_1CircleCovariance
import IGBlueprint.Lib.N76_1BumpScale
import IGBlueprint.Lib.N76_1SourceMixture
import LQGMetric.Field.CircleAvgCov

/-! Exact limiting covariance of the literal bounded-domain circle
increments, with the compact concentric potential supplying the
boundary-independent identity before the limit. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory QuantumZipper LQGMetric
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N76_1PotentialLimit

open N76_1PotentialSmoothing N76_1IncrementPotential N76_1BumpScale N76_1SourceMixture
  N76_1CircleRead N76_1TargetDensity N76_1CoupledProbe N76_1CircleCovariance

/-- Convolution against the actual unit bump approximates any continuous
compact function uniformly as the displacement radius tends to zero. -/
theorem uniform_mollify {f : ℂ→ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0)) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ z : ℂ,
      |(∫ u,f (z-t n • u)∂weight volume (scaledBump 1))-f z|≤ε := by
  let μ := weight volume (scaledBump 1)
  letI : IsProbabilityMeasure μ := bump_probability one_pos
  obtain ⟨B,hB⟩ := hf.bounded_above_of_compact_support hfc
  have hi (n : ℕ) (z : ℂ) : Integrable (fun u=>f (z-t n • u)) μ :=
    Integrable.of_bound (hf.comp (by fun_prop : Continuous fun u : ℂ=>z-t n • u)).aestronglyMeasurable B (ae_of_all _ fun _=>hB _)
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) ε hε
  filter_upwards [ht0.eventually (Iio_mem_nhds hδ)] with n hn
  intro z
  rw [←show (∫ _ : ℂ,f z∂μ)=f z by simp,←integral_sub (hi n z) (integrable_const _)]
  have hb : ∀ᵐ u∂μ,‖f (z-t n • u)-f z‖≤ε := by
    filter_upwards [unit_bump_ae] with u hu
    rw [←dist_eq_norm]
    apply (huc ?_).le
    rw [dist_eq_norm,show z-t n • u-z=-(t n • u) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (ht n)]
    exact (mul_le_of_le_one_right (ht n).le hu).trans_lt hn
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb

/-- The actual literal smoothed circle densities converge against every
continuous compact test to its ordinary circle average. -/
theorem tendsto_literal_integral {f : ℂ→ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {t : ℕ→ℝ} (ht : ∀ n,0<t n) (ht0 : Tendsto t atTop (𝓝 0)) (z : ℂ) (r : ℝ) :
    Tendsto (fun n=>∫ x,f x*literalTest (ht n) z r x) atTop (𝓝 (∫ v,f v∂circleUnif z r)) := by
  letI : IsProbabilityMeasure base := base_probability
  letI : IsProbabilityMeasure (weight volume (scaledBump 1)) := bump_probability one_pos
  let T (n : ℕ) (p : ℂ × ℂ) := z+t n • p.1+r • p.2
  let T₀ (p : ℂ × ℂ) := z+r • p.2
  obtain ⟨B,hB⟩ := hf.bounded_above_of_compact_support hfc
  have hT (n : ℕ) : Measurable (T n) := by unfold T;fun_prop
  have hI (n : ℕ) : Integrable (fun p=>f (T n p)) base :=
    Integrable.of_bound (hf.measurable.comp (hT n)).aestronglyMeasurable B (ae_of_all _ fun _=>hB _)
  have hI₀ : Integrable (fun p=>f (T₀ p)) base :=
    Integrable.of_bound (hf.measurable.comp (by unfold T₀;fun_prop)).aestronglyMeasurable B (ae_of_all _ fun _=>hB _)
  have he (n : ℕ) : (∫ x,f x*literalTest (ht n) z r x)=∫ p,f (T n p)∂base := by
    have h := literal_law (ht n) z r
    change base.map (T n)=weight volume (literalTest (ht n) z r) at h
    rw [←integral_map (hT n).aemeasurable hf.aestronglyMeasurable,h]
    unfold weight
    rw [GoodSample.integral_withDensity_ofReal (literalTest (ht n) z r).continuous.measurable (literal_nonneg (ht n) z r)]
    congr 1;funext x;ring
  have he₀ : (∫ p,f (T₀ p)∂base)=∫ v,f v∂circleUnif z r := by
    rw [show (∫ p,f (T₀ p)∂base)=∫ u,∫ v,f (z+r • v)∂circleUnif 0 1∂weight volume (scaledBump 1) from integral_prod _ hI₀]
    rw [integral_const,probReal_univ,one_smul,←integral_map (by fun_prop : Measurable fun v : ℂ=>z+r • v).aemeasurable hf.aestronglyMeasurable,circle_map]
  simp_rw [he]
  rw [←he₀]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.1 (hfc.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
  filter_upwards [ht0.eventually (Iio_mem_nhds hδ)] with n hn
  rw [dist_eq_norm,←integral_sub (hI n) hI₀]
  have h1 := (Measure.quasiMeasurePreserving_fst (μ:=weight volume (scaledBump 1)) (ν:=circleUnif 0 1)).ae unit_bump_ae
  have hb : ∀ᵐ p∂base,‖f (T n p)-f (T₀ p)‖≤ε/2 := by
    filter_upwards [h1] with p hp
    rw [←dist_eq_norm]
    apply (huc ?_).le
    rw [dist_eq_norm,show T n p-T₀ p=t n • p.1 by unfold T T₀;abel,norm_smul,Real.norm_eq_abs,abs_of_pos (ht n)]
    exact (mul_le_of_le_one_right (ht n).le hp).trans_lt hn
  exact (by simpa using norm_integral_le_of_norm_le_const hb).trans_lt (half_lt_self hε)

end IGBlueprint.Lib.N76_1PotentialLimit

#print axioms IGBlueprint.Lib.N76_1PotentialLimit.uniform_mollify
#print axioms IGBlueprint.Lib.N76_1PotentialLimit.tendsto_literal_integral
