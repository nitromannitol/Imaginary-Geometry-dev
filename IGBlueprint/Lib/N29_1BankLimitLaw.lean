import IGBlueprint.Lib.MathlibAll
import InteractingSLE.GFF.LocalSets.SubdomainLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

/-- A convergent real bank-reading discrepancy whose Gaussian character variances vanish
must have limit zero. Using zero-mass differences, each real frequency is available,
so a full-turn discrepancy cannot survive the comparison. -/
theorem ae_zero_of_gaussian_cos_limits {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X V : ℕ → Ω → ℝ} {x : Ω → ℝ}
    (hXm : ∀ n, AEMeasurable (X n) P) (hVm : ∀ n, AEMeasurable (V n) P)
    (hxm : AEMeasurable x P) (hV : ∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω)
    (hXlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hVlim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 0))
    (hchar : ∀ (k n : ℕ), ∫ ω, Real.cos (((k : ℝ)+1)⁻¹ * X n ω) ∂P =
      ∫ ω, Real.exp (-(((k : ℝ)+1)⁻¹)^2 * V n ω / 2) ∂P) :
    ∀ᵐ ω ∂P, x ω = 0 := by
  have hcos (k : ℕ) : ∀ᵐ ω ∂P, Real.cos (((k : ℝ)+1)⁻¹*x ω) = 1 := by
    let a : ℝ := ((k : ℝ)+1)⁻¹
    let C := fun ω => Real.cos (a*x ω)
    let B := fun n ω => Real.cos (a*X n ω)
    let E := fun n ω => Real.exp (-a^2*V n ω/2)
    have hB : Tendsto (fun n => ∫ ω, B n ω ∂P) atTop (𝓝 (∫ ω, C ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
        (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
      · exact (Real.continuous_cos.measurable.comp_aemeasurable ((hXm n).const_mul _)).aestronglyMeasurable
      · exact Real.abs_cos_le_one _
      · filter_upwards [hXlim] with ω hω
        have ht : Tendsto (fun n => a*X n ω) atTop (𝓝 (a*x ω)) := tendsto_const_nhds.mul hω
        exact Real.continuous_cos.continuousAt.tendsto.comp ht
    have hE : Tendsto (fun n => ∫ ω, E n ω ∂P) atTop (𝓝 (∫ _, (1 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_)
        (integrable_const _) (fun n => (hV n).mono fun ω hω => ?_) ?_
      · exact (Real.continuous_exp.measurable.comp_aemeasurable (((hVm n).const_mul _).div_const _)).aestronglyMeasurable
      · change ‖Real.exp (-a^2*V n ω/2)‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) hω) (by norm_num)
      · filter_upwards [hVlim] with ω hω
        have hm : Tendsto (fun n => -a^2*V n ω/2) atTop (𝓝 0) := by
          have ht : Tendsto (fun n => -a^2*V n ω) atTop (𝓝 (-a^2*0)) := tendsto_const_nhds.mul hω
          simpa using ht.div_const (2 : ℝ)
        simpa only [E,Real.exp_zero,Function.comp_def] using (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hm
    have hBC : (∫ ω, C ω ∂P) = 1 := by
      have he : (fun n => ∫ ω, B n ω ∂P) = (fun n => ∫ ω, E n ω ∂P) := funext (hchar k)
      rw [he] at hB
      simpa using tendsto_nhds_unique hB hE
    have hCi : Integrable C P := Integrable.of_bound
      (Real.continuous_cos.measurable.comp_aemeasurable (hxm.const_mul _)).aestronglyMeasurable
      (C := 1) (.of_forall fun ω => Real.abs_cos_le_one _)
    have hi := (integrable_const (1 : ℝ)).sub hCi
    have hz : ∫ ω, (1-C ω) ∂P = 0 := by rw [integral_sub (integrable_const _) hCi,hBC]; simp
    have h := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (Real.cos_le_one _)) hi).1 hz
    filter_upwards [h] with ω hω
    change 1-Real.cos (a*x ω) = 0 at hω
    linarith
  filter_upwards [ae_all_iff.2 hcos] with ω hω
  exact InteractingSLE.LocalSets.eq_zero_of_forall_cos_eq_one hω

end IGBlueprint.Lib.N29_1
