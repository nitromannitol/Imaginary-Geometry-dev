import IGBlueprint.Lib.N20_0GapExpectation
import IGBlueprint.Lib.N20_0GapDetermine
import IGBlueprint.Lib.N20_0Poisson
import IGBlueprint.Lib.N20_0DensityCenter

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N20_0

open LbFin

/-- A bounded continuous image of a smooth test under the gap generator has
zero integral under the stationary pullback distribution. Apply the generator
expectation identity to the same finite-start gap at times n and n+1. Both
observable expectations approach the stationary one, while the integrals of
the generator on those unit intervals approach its stationary expectation. -/
theorem stationary_annihilates_generator {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0)
    {f f1 f2 g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hf1 : ∀ y, HasDerivAt f (f1 y) y)
    (hf2 : ∀ y, HasDerivAt f1 (f2 y) y) (hg : Continuous g)
    (hgen : ∀ y ∈ Icc 0 (2 * π), q / 2 * f2 y + ((ρ + 2) / 2 * Real.cot (y / 2) - q * μ) * f1 y = g y) :
    ∫ ω, g (entranceGap q ρ μ B ω 0) ∂P = 0 := by
  let C := entranceFuture B 0
  let X := Xg q ρ μ π C P
  let F (t : ℝ≥0) := ∫ ω, f (X t ω) ∂P
  let H (t : ℝ) := ∫ ω, g (X t.toNNReal ω) ∂P
  let L := ∫ ω, g (entranceGap q ρ μ B ω 0) ∂P
  have hπ : π ∈ Icc (0 : ℝ) (2 * π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hC := isBrownianReal_entranceFuture hB 0
  have hCm (t : ℝ≥0) : Measurable (C t) := (hBm _).sub (hBm _)
  have hCc (ω : Ω) : Continuous (C · ω) := by
    change Continuous (fun t : ℝ≥0 => B (0 + (t : ℝ)) ω - B 0 ω)
    rw [show (fun t : ℝ≥0 => B (0 + (t : ℝ)) ω - B 0 ω) = (fun t : ℝ≥0 => B (t : ℝ) ω) - (fun _ => B 0 ω) by funext t; simp]
    exact ((hBc ω).comp NNReal.continuous_coe).sub continuous_const
  have hC₀ (ω : Ω) : C 0 ω = 0 := by simp [C, entranceFuture]
  have hH := lbHyp (q := q) (μ := μ) hC hCm hCc hC₀ hρ hπ
  have hEa : ∀ᵐ ω ∂P, ω ∈ Gd q ρ μ π C P := by
    rw [ae_iff]
    exact measure_compl_Gd hC hCm hCc hρ hπ
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hf.continuous.continuousOn
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π)) hg.continuousOn
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0 ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  have hXm (t : ℝ≥0) : Measurable (X t) := (hH.hXm t).mono
    ((InteractingSLE.usualAugmentation (InteractingSLE.Bessel.natFilt hCm) P).le t) le_rfl
  have hfI (t : ℝ≥0) : Integrable (fun ω => f (X t ω)) P :=
    Integrable.of_bound ((hf.continuous.measurable.comp (hXm t)).aestronglyMeasurable) Cf
      (ae_of_all _ fun ω => hCf _ (hH.hXI ω t))
  have hgI (t : ℝ) : Integrable (fun ω => g (X t.toNNReal ω)) P :=
    Integrable.of_bound ((hg.measurable.comp (hXm _)).aestronglyMeasurable) Cg
      (ae_of_all _ fun ω => hCg _ (hH.hXI ω _))
  let Z (t : ℝ) (ω : Ω) := g (X t.toNNReal ω)
  have hZm : Measurable (Function.uncurry Z) := measurable_uncurry_of_continuous_of_measurable
    (fun ω => hg.comp ((hH.hXc ω).comp continuous_real_toNNReal))
    (fun t => hg.measurable.comp (hXm _))
  have hHm : Measurable H := hZm.stronglyMeasurable.integral_prod_right'.measurable
  have hHb (t : ℝ) : ‖H t‖ ≤ Cg := by
    calc
      _ ≤ ∫ ω, ‖Z t ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, Cg ∂P := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun ω => hCg _ (hH.hXI ω _))
      _ = Cg := by simp
  have hHI (a b : ℝ) : IntervalIntegrable H volume a b :=
    ⟨Integrable.of_bound hHm.aestronglyMeasurable Cg (ae_of_all _ hHb),
      Integrable.of_bound hHm.aestronglyMeasurable Cg (ae_of_all _ hHb)⟩
  have hFTC (t : ℝ≥0) : F t - ∫ u in (0 : ℝ)..(t : ℝ), H u = f π := by
    have he : (∫ ω, (f (X t ω) - ∫ u in (0 : ℝ)..(t : ℝ), Z u ω) ∂P) = f π :=
      integral_gap_generator hH hEa hf hf1 hf2 hg (by simpa only [neg_sq, Real.sq_sqrt hq.le] using hgen) t
    let J := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
    have hZI : Integrable (Function.uncurry Z) (J.prod P) :=
      Integrable.of_bound hZm.aestronglyMeasurable Cg (ae_of_all _ fun z => hCg _ (hH.hXI z.2 _))
    have hZI' : Integrable (fun ω => ∫ u, Z u ω ∂J) P := hZI.integral_prod_right
    simp_rw [intervalIntegral.integral_of_le (show 0 ≤ (t : ℝ) from t.2)] at he ⊢
    rw [integral_sub (hfI t) hZI', ← integral_integral_swap hZI] at he
    exact he
  have hdiff (n : ℕ) : (∫ v in (0 : ℝ)..1, H (v+(n : ℝ))) = F (n+1 : ℕ) - F n := by
    have h1 := hFTC (n+1 : ℕ)
    have h2 := hFTC n
    rw [show (↑(n+1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 by push_cast; rfl] at h1 ⊢
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h1 h2
    have h := intervalIntegral.integral_add_adjacent_intervals (hHI 0 n) (hHI n ((n : ℝ)+1))
    have hshift := intervalIntegral.integral_comp_add_right H (n : ℝ) (a := 0) (b := 1)
    rw [zero_add, add_comm 1] at hshift
    rw [hshift]
    linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn' : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0)) atTop atTop := hn.comp (tendsto_add_atTop_nat 1)
  have hF := tendsto_integral_gap_observable (μ := μ) hq hρ hBm hBc hB hB₀ hf.continuous hn
  have hF' := tendsto_integral_gap_observable (μ := μ) hq hρ hBm hBc hB hB₀ hf.continuous hn'
  have hdiffLim : Tendsto (fun n : ℕ => F (n+1 : ℕ) - F n) atTop (𝓝 0) := by
    simpa only [sub_self] using hF'.sub hF
  have hHlim (v : ℝ) : Tendsto (fun n : ℕ => H (v + (n : ℝ))) atTop (𝓝 L) := by
    have hco : Tendsto (fun n : ℕ => (v + (n : ℝ)).toNNReal) atTop atTop := tendsto_real_toNNReal_atTop.comp
      (tendsto_atTop_add_const_left _ v tendsto_natCast_atTop_atTop)
    exact tendsto_integral_gap_observable (μ := μ) hq hρ hBm hBc hB hB₀ hg hco
  have hlimInt := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (fun _ => Cg) (fun n => (hHm.comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun v => hHb _) (ae_of_all _ hHlim)
  have hlimInt' : Tendsto (fun n : ℕ => ∫ v in (0 : ℝ)..1, H (v + (n : ℝ))) atTop (𝓝 L) := by
    simpa only [Function.comp_apply, Pi.add_apply, id_eq, intervalIntegral.integral_of_le zero_le_one, integral_const, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using hlimInt
  have hlim := hlimInt'.congr' (Eventually.of_forall hdiff)
  exact tendsto_nhds_unique hlim hdiffLim

/-- The stationary gap pullback has exactly the density stipulated in the
frozen definition of `gapLaw`. -/
theorem map_entranceGap_eq_gapLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) {B : ℝ → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (hB₀ : ∀ ω, B 0 ω = 0) (s : ℝ) :
    P.map (fun ω => entranceGap q ρ μ B ω s) = gapLaw q ρ μ := by
  rw [map_entranceGap_eval_eq hq hρ hBm hBc hB hB₀ s]
  let ν := P.map (fun ω => entranceGap q ρ μ B ω 0)
  have hm : Measurable (fun ω => entranceGap q ρ μ B ω 0) :=
    (measurable_pi_apply 0).comp (measurable_entranceGap hρ hBm hBc)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (gapLaw q ρ μ) := (gapLaw_probability hq hρ).1
  have hν : ν (Ioo 0 (2 * π))ᶜ = 0 := by
    change (P.map (fun ω => entranceGap q ρ μ B ω 0)) _ = 0
    rw [Measure.map_apply hm measurableSet_Ioo.compl]
    exact ae_iff.1 (ae_entranceGap_interior (q := q) (μ := μ) hq hρ hBm hBc hB hB₀ 0)
  apply eq_of_centered_interior_tests hν (gapLaw_probability hq hρ).2
  intro g hg hmean
  obtain ⟨a, b, ha, hab, hb, hs⟩ := hg.2
  have hcenter := density_centered_of_gapLaw hq hρ ha hab hb hs hmean
  obtain ⟨f, f1, f2, hf, hf1, hf2, hgen, -⟩ := exists_gap_poisson_solution hq hρ hg.1 ha hab hb hs hcenter
  change (∫ x, g x ∂(P.map (fun ω => entranceGap q ρ μ B ω 0))) = 0
  rw [integral_map hm.aemeasurable hg.1.continuous.measurable.aestronglyMeasurable]
  exact stationary_annihilates_generator hq hρ hBm hBc hB hB₀ hf hf1 hf2 hg.1.continuous hgen

end IGBlueprint.Lib.N20_0
