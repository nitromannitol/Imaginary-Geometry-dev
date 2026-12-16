import IGBlueprint.Laws
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.BrownianMotion.Basic
import InteractingSLE.Frozen.Spec.IsFilteredBrownianReal

/-!
# Node 6.1: laws under limits of densities

If `Z_m → Z` in `L¹(P)` and `Y_m → Y` almost surely, laws of `Y_m` under `Z_m · P` that do not
depend on `m` pass to `Y` under `Z · P` (`map_restrict_weight_eq`). In particular a filtered
Brownian motion property passes to the limit (`isFilteredBrownianReal_of_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N6_1

open IGBlueprint

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem integral_weight (P : Measure Ω) {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (g : Ω → ℝ) : ∫ ω, g ω ∂(weight P Z) = ∫ ω, Z ω * g ω ∂P := by
  rw [weight, integral_withDensity_eq_integral_toReal_smul hZm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext ω
  rw [ENNReal.toReal_ofReal (hZ0 ω), smul_eq_mul]

theorem weight_apply_toReal (P : Measure Ω) {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZi : Integrable Z P) {A : Set Ω} (hA : MeasurableSet A) :
    (weight P Z A).toReal = ∫ ω, Z ω * A.indicator 1 ω ∂P := by
  rw [weight, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hZi.integrableOn
    (ae_of_all _ fun ω => hZ0 ω), ENNReal.toReal_ofReal (setIntegral_nonneg hA fun ω _ => hZ0 ω),
    ← integral_indicator hA]
  congr 1; funext ω
  by_cases h : ω ∈ A <;> simp [h]

theorem isFiniteMeasure_weight (P : Measure Ω) {Z : Ω → ℝ} (hZi : Integrable Z P) :
    IsFiniteMeasure (weight P Z) :=
  isFiniteMeasure_withDensity_ofReal hZi.2

/-- Products with bounded a.s. convergent factors converge when the densities converge in `L¹`. -/
theorem tendsto_integral_mul {P : Measure Ω} {Zs : ℕ → Ω → ℝ} {Z : Ω → ℝ} {φs : ℕ → Ω → ℝ}
    {φ : Ω → ℝ} {C : ℝ} (hZi : Integrable Z P) (hZsi : ∀ m, Integrable (Zs m) P)
    (hZ : Tendsto (fun m => ∫ ω, |Zs m ω - Z ω| ∂P) atTop (𝓝 0))
    (hφm : ∀ m, AEStronglyMeasurable (φs m) P) (hφb : ∀ m ω, |φs m ω| ≤ C)
    (hφ : ∀ᵐ ω ∂P, Tendsto (fun m => φs m ω) atTop (𝓝 (φ ω))) :
    Tendsto (fun m => ∫ ω, Zs m ω * φs m ω ∂P) atTop (𝓝 (∫ ω, Z ω * φ ω ∂P)) := by
  have hφa : AEStronglyMeasurable φ P := aestronglyMeasurable_of_tendsto_ae _ hφm hφ
  have hφbd : ∀ᵐ ω ∂P, |φ ω| ≤ C := by
    filter_upwards [hφ] with ω h
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp h) fun m => hφb m ω
  have hi1 : ∀ m, Integrable (fun ω => Zs m ω * φs m ω) P := fun m =>
    (hZsi m).mul_bdd (hφm m) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hφb m ω)
  have hi2 : Integrable (fun ω => Z ω * φ ω) P :=
    hZi.mul_bdd hφa (by filter_upwards [hφbd] with ω h; rwa [Real.norm_eq_abs])
  have hi3 : ∀ m, Integrable (fun ω => (Zs m ω - Z ω) * φs m ω) P := fun m =>
    ((hZsi m).sub hZi).mul_bdd (hφm m) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hφb m ω)
  have hi4 : ∀ m, Integrable (fun ω => Z ω * (φs m ω - φ ω)) P := fun m =>
    hZi.mul_bdd ((hφm m).sub hφa) (by
      filter_upwards [hφbd] with ω h
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hφb m ω) h))
  -- the second term tends to zero by dominated convergence
  have hdom : Tendsto (fun m => ∫ ω, Z ω * (φs m ω - φ ω) ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun ω => |Z ω| * (2 * C))
      (fun m => (hi4 m).aestronglyMeasurable) (hZi.abs.mul_const _)
      (fun m => by
        filter_upwards [hφbd] with ω h
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hφb m ω]))
          (abs_nonneg _))
      (by
        filter_upwards [hφ] with ω h
        have := (tendsto_const_nhds (x := Z ω)).mul (h.sub (tendsto_const_nhds (x := φ ω)))
        simpa using this)
    simpa using this
  have hfirst : Tendsto (fun m => ∫ ω, (Zs m ω - Z ω) * φs m ω ∂P) atTop (𝓝 0) := by
    have hlim : Tendsto (fun m => |C| * ∫ ω, |Zs m ω - Z ω| ∂P) atTop (𝓝 0) := by
      simpa using hZ.const_mul |C|
    refine squeeze_zero_norm (fun m => ?_) hlim
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hi3 m).norm (((hZsi m).sub hZi).abs.const_mul _) fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hφb m ω).trans (le_abs_self C)) (abs_nonneg _)
  have heq : ∀ m, ∫ ω, Zs m ω * φs m ω ∂P = ∫ ω, (Zs m ω - Z ω) * φs m ω ∂P +
      ∫ ω, Z ω * (φs m ω - φ ω) ∂P + ∫ ω, Z ω * φ ω ∂P := fun m => by
    rw [← integral_add (hi3 m) (hi4 m), ← integral_add (by exact (hi3 m).add (hi4 m)) hi2]
    congr 1; funext ω; ring
  have := (hfirst.add hdom).add_const (∫ ω, Z ω * φ ω ∂P)
  simp only [zero_add] at this
  exact this.congr fun m => (heq m).symm

/-- **Laws pass to the limit** under `L¹` convergence of the densities and a.s. convergence of the
variables. -/
theorem map_restrict_weight_eq {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [HasOuterApproxClosed E] [BorelSpace E] (P : Measure Ω) (μ : Measure E) [IsFiniteMeasure μ]
    {Zs : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZsm : ∀ m, Measurable (Zs m)) (hZm : Measurable Z)
    (hZs0 : ∀ m ω, 0 ≤ Zs m ω) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZsi : ∀ m, Integrable (Zs m) P)
    (hZi : Integrable Z P) (hZ : Tendsto (fun m => ∫ ω, |Zs m ω - Z ω| ∂P) atTop (𝓝 0))
    {Ys : ℕ → Ω → E} {Y : Ω → E} (hYsm : ∀ m, Measurable (Ys m)) (hYm : Measurable Y)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun m => Ys m ω) atTop (𝓝 (Y ω)))
    {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ m, ((weight P (Zs m)).restrict A).map (Ys m) = (weight P (Zs m) A) • μ) :
    ((weight P Z).restrict A).map Y = (weight P Z A) • μ := by
  haveI := isFiniteMeasure_weight P hZi
  haveI : IsFiniteMeasure ((weight P Z A) • μ) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  -- both sides as integrals against `P`
  have key : ∀ (Z' : Ω → ℝ) (Y' : Ω → E), Measurable Z' → (∀ ω, 0 ≤ Z' ω) → Measurable Y' →
      ∫ x, f x ∂(((weight P Z').restrict A).map Y') =
        ∫ ω, Z' ω * A.indicator (fun ω => f (Y' ω)) ω ∂P := by
    intro Z' Y' hZ'm hZ'0 hY'm
    rw [integral_map hY'm.aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_indicator hA, integral_weight P hZ'm hZ'0]
  have key2 : ∀ (Z' : Ω → ℝ), (∀ ω, 0 ≤ Z' ω) → Integrable Z' P →
      ∫ x, f x ∂((weight P Z' A) • μ) = (∫ ω, Z' ω * A.indicator 1 ω ∂P) * ∫ x, f x ∂μ := by
    intro Z' hZ'0 hZ'i
    rw [integral_smul_measure, weight_apply_toReal P hZ'0 hZ'i hA, smul_eq_mul]
  rw [key Z Y hZm hZ0 hYm, key2 Z hZ0 hZi]
  have hb : ∀ m ω, |A.indicator (fun ω => f (Ys m ω)) ω| ≤ ‖f‖ := fun m ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; exact (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)
    · rw [indicator_of_notMem hω, abs_zero]; exact norm_nonneg _
  have h1 := tendsto_integral_mul (φs := fun m => A.indicator (fun ω => f (Ys m ω)))
    (φ := A.indicator (fun ω => f (Y ω))) hZi hZsi hZ
    (fun m => ((f.continuous.measurable.comp (hYsm m)).indicator hA).aestronglyMeasurable) hb
    (by
      filter_upwards [hY] with ω hω
      by_cases hωA : ω ∈ A
      · simp only [indicator_of_mem hωA]
        exact (f.continuous.tendsto _).comp hω
      · simp only [indicator_of_notMem hωA]; exact tendsto_const_nhds)
  have h2 := tendsto_integral_mul (φs := fun _ => A.indicator (1 : Ω → ℝ)) (φ := A.indicator 1)
    (C := 1) hZi hZsi hZ
    (fun _ => (measurable_const.indicator hA).aestronglyMeasurable)
    (fun _ ω => by by_cases hω : ω ∈ A <;> simp [hω]) (ae_of_all _ fun _ => tendsto_const_nhds)
  refine tendsto_nhds_unique h1 ((h2.mul_const (∫ x, f x ∂μ)).congr fun m => ?_)
  rw [← key2 (Zs m) (hZs0 m) (hZsi m), ← key (Zs m) (Ys m) (hZsm m) (hZs0 m) (hYsm m), h m]

/-- **The filtered Brownian property passes to the limit.** -/
theorem isFilteredBrownianReal_of_tendsto {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ} (P : Measure Ω)
    {Zs : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZsm : ∀ m, Measurable (Zs m)) (hZm : Measurable Z)
    (hZs0 : ∀ m ω, 0 ≤ Zs m ω) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZsi : ∀ m, Integrable (Zs m) P)
    (hZi : Integrable Z P) (hZ : Tendsto (fun m => ∫ ω, |Zs m ω - Z ω| ∂P) atTop (𝓝 0))
    {Xs : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hXs : ∀ m, InteractingSLE.IsFilteredBrownianReal 𝓕 (Xs m) (weight P (Zs m)))
    (hX : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun m => Xs m t ω) atTop (𝓝 (X t ω)))
    (hXa : Adapted 𝓕 X) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    InteractingSLE.IsFilteredBrownianReal 𝓕 X (weight P Z) := by
  have hXsm : ∀ m t, Measurable (Xs m t) := fun m t => ((hXs m).2.1 t).mono (𝓕.le t) le_rfl
  have hXm : ∀ t, Measurable (X t) := fun t => (hXa t).mono (𝓕.le t) le_rfl
  have hPm : ∀ m, IsProbabilityMeasure (weight P (Zs m)) := fun m =>
    (hXs m).1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  -- total masses
  have hmass : weight P Z univ = 1 := by
    have h1 : ∀ m, ∫ ω, Zs m ω * (univ : Set Ω).indicator 1 ω ∂P = 1 := fun m => by
      rw [← weight_apply_toReal P (hZs0 m) (hZsi m) MeasurableSet.univ, measure_univ,
        ENNReal.toReal_one]
    have h2 := tendsto_integral_mul (φs := fun _ => (univ : Set Ω).indicator (1 : Ω → ℝ))
      (φ := (univ : Set Ω).indicator 1) (C := 1) hZi hZsi hZ
      (fun _ => (measurable_const.indicator MeasurableSet.univ).aestronglyMeasurable)
      (fun _ ω => by simp) (ae_of_all _ fun _ => tendsto_const_nhds)
    have h3 : ∫ ω, Z ω * (univ : Set Ω).indicator 1 ω ∂P = 1 :=
      tendsto_nhds_unique h2 (by simp only [h1]; exact tendsto_const_nhds)
    rw [← weight_apply_toReal P hZ0 hZi MeasurableSet.univ] at h3
    haveI := isFiniteMeasure_weight P hZi
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h3, ENNReal.ofReal_one]
  haveI hQ : IsProbabilityMeasure (weight P Z) := ⟨hmass⟩
  have hQP : weight P Z ≪ P := withDensity_absolutelyContinuous _ _
  -- finite-dimensional laws
  have hlaw : ∀ I : Finset ℝ≥0, HasLaw (fun ω ↦ I.restrict (X · ω)) (ProbabilityTheory.BrownianReal.projectiveFamily I)
      (weight P Z) := by
    intro I
    have hYm : Measurable fun ω ↦ I.restrict (X · ω) := measurable_pi_iff.2 fun i => hXm i
    refine ⟨hYm.aemeasurable, ?_⟩
    have := map_restrict_weight_eq P (ProbabilityTheory.BrownianReal.projectiveFamily I) hZsm hZm hZs0 hZ0 hZsi hZi hZ
      (Ys := fun m ω ↦ I.restrict (Xs m · ω)) (fun m => measurable_pi_iff.2 fun i => hXsm m i)
      hYm (by
        have : ∀ᵐ ω ∂P, ∀ i : I, Tendsto (fun m => Xs m i ω) atTop (𝓝 (X i ω)) :=
          ae_all_iff.2 fun i => hX i
        filter_upwards [this] with ω hω
        exact tendsto_pi_nhds.2 hω) MeasurableSet.univ (fun m => by
          rw [Measure.restrict_univ, ((hXs m).1.toIsPreBrownianReal.hasLaw I).map_eq,
            measure_univ, one_smul])
    rwa [Measure.restrict_univ, hmass, one_smul] at this
  refine ⟨⟨⟨hlaw⟩, hQP.ae_le hXc⟩, hXa, fun s t hst => ?_⟩
  -- independence of the increments
  set G := gaussianReal 0 (nndist t.1 s.1) with hG
  have hDm : ∀ m, Measurable fun ω => Xs m t ω - Xs m s ω := fun m => (hXsm m t).sub (hXsm m s)
  have hD : Measurable fun ω => X t ω - X s ω := (hXm t).sub (hXm s)
  have hlawm : ∀ m, (weight P (Zs m)).map (fun ω => Xs m t ω - Xs m s ω) = G := fun m =>
    ((hXs m).1.toIsPreBrownianReal.hasLaw_sub t s).map_eq
  have hres : ∀ {A : Set Ω}, MeasurableSet[𝓕 s] A →
      ((weight P Z).restrict A).map (fun ω => X t ω - X s ω) = (weight P Z A) • G := by
    intro A hA
    refine map_restrict_weight_eq P G hZsm hZm hZs0 hZ0 hZsi hZi hZ hDm hD ?_
      (𝓕.le s A hA) fun m => ?_
    · filter_upwards [hX t, hX s] with ω h1 h2 using h1.sub h2
    · ext E hE
      have hi := (hXs m).2.2 s t hst
      rw [Indep_iff] at hi
      have := hi _ A ⟨E, hE, rfl⟩ hA
      rw [Measure.map_apply (hDm m) hE, Measure.restrict_apply (hDm m hE), this,
        Measure.smul_apply, smul_eq_mul, ← Measure.map_apply (hDm m) hE, hlawm m, mul_comm]
  have hlaw1 : (weight P Z).map (fun ω => X t ω - X s ω) = G := by
    have := hres (A := univ) MeasurableSet.univ
    rwa [Measure.restrict_univ, hmass, one_smul] at this
  rw [Indep_iff]
  rintro _ A ⟨E, hE, rfl⟩ hA
  have h1 := congrArg (fun ν : Measure ℝ => ν E) (hres hA)
  rw [Measure.map_apply hD hE, Measure.restrict_apply (hD hE), Measure.smul_apply,
    smul_eq_mul, ← hlaw1, Measure.map_apply hD hE] at h1
  rw [h1, mul_comm]

end IGBlueprint.Lib.N6_1
