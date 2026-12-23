import IGBlueprint.Lib.N39_4FinEng
import IGBlueprint.Lib.N39_4FinRay
import IGBlueprint.Lib.N39_3FinTes

/-!
# Node 39.4: a bounded mean on a local event

`loc_two`: an event of the field in a window with a plateau of bounded energy has comparable chances for the means `0`, `m`, `2 m`.
`sum_two`: the sum over disjoint events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N39_3Fin

variable {U : Window}

/-- On an event of a window the mean matters only in the window. -/
theorem law_loc (hD : Bornology.IsBounded (points U)) {W : Window} (hW : W ≤ U) {f g : ℂ → ℝ} (hf : LocallyIntegrableOn f (points U))
    (hg : LocallyIntegrableOn g (points U)) (h : ∀ z ∈ points W, f z = g z) {S : Set (Fld W)} (hS : MeasurableSet S) :
    gffLaw U f (restrictField W ⁻¹' S) = gffLaw U g (restrictField W ⁻¹' S) := by
  have hA := adm_bdd hD
  have hm : MeasurableSet (restrictField W ⁻¹' S : Set (Fld U)) := N25_2.measurable_restrictField hW hS
  rw [← law_shift hA hf, ← law_shift hA hg, Measure.map_apply (N25_2.measurable_add_fld _) hm, Measure.map_apply (N25_2.measurable_add_fld _) hm]
  congr 1
  ext T
  show restrictField W (T + regular U f) ∈ S ↔ restrictField W (T + regular U g) ∈ S
  rw [restrict_shift hW hf, restrict_shift hW hg]
  have : regular W f = regular W g := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2.regular_apply (hf.mono_set hW), N25_2.regular_apply (hg.mono_set hW)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ points W
    · simp only [h z hz]
    · simp only [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero]
  rw [this]

theorem loc_two (hD : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) {W : Window} {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    {C E : ℝ} (hC : ∀ z ∈ points U, |m z| ≤ C) (hE : 0 ≤ E) {g : ℂ → ℝ} (hg : plateau (closure (points W)) U g 1) (hgE : energy (points U) g ≤ E)
    (hW : W ≤ U) {S : Set (Fld W)} (hS : MeasurableSet S) :
    gffLaw U m (restrictField W ⁻¹' S) ^ 2 ≤ ENNReal.ofReal (Real.exp (C ^ 2 * E)) * gffLaw U 0 (restrictField W ⁻¹' S) *
      gffLaw U (fun z => 2 * m z) (restrictField W ⁻¹' S) := by
  have hgz := N26_1Fin.zs_plateau hg
  obtain ⟨h1, h2⟩ := harm_energy hm hgz hC
  have hl := (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn (μ := volume) U.isOpen.measurableSet
  have e1 : (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ g z‖ ^ 2 ≤ E := by
    rw [← lin_norm (D := U) ⟨g, hgz⟩]
    exact (N26_1Fin.energy_eq_norm hgz).symm.trans_le hgE
  have hd : Dual U (fun z => m z * g z) √(C ^ 2 * E) := by
    refine dual_zs hD hne h1 ?_
    rw [Real.sq_sqrt (by positivity)]
    calc _ ≤ (2 * π)⁻¹ * (C ^ 2 * ∫ z, ‖fderiv ℝ g z‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C ^ 2 * ((2 * π)⁻¹ * ∫ z, ‖fderiv ℝ g z‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (sq_nonneg C)
  have hone : ∀ z ∈ points W, g z = 1 := fun z hz => by
    obtain ⟨-, -, -, V, -, h3, h4⟩ := hg
    exact h4 (h3 (subset_closure hz))
  have h3 := cm_two hD hne hd (N25_2.measurable_restrictField hW hS)
  rw [Real.sq_sqrt (by positivity), law_loc hD hW hd.1 hl (fun z hz => by rw [hone z hz, mul_one]) hS,
    law_loc hD hW (f := fun z => 2 * (m z * g z)) (g := fun z => 2 * m z) (hd.1.smul (2 : ℝ)) (hl.smul (2 : ℝ))
      (fun z hz => by rw [hone z hz, mul_one]) hS] at h3
  exact h3

/-- **Disjoint events.** -/
theorem sum_two {X ι : Type} [MeasurableSpace X] {P P₀ P₂ : Measure X} [IsProbabilityMeasure P₂] {c : ℝ≥0∞} (t : Finset ι)
    {B : ι → Set X} (hB : ∀ i ∈ t, MeasurableSet (B i)) (h : ∀ i ∈ t, P (B i) ^ 2 ≤ c * P₀ (B i) * P₂ (B i))
    (h0 : (t : Set ι).Pairwise fun i j => AEDisjoint P₀ (B i) (B j)) (h2 : (t : Set ι).Pairwise fun i j => AEDisjoint P₂ (B i) (B j)) :
    P (⋃ i ∈ t, B i) ^ 2 ≤ c * P₀ (⋃ i ∈ t, B i) := by
  have hr : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by rw [← ENNReal.rpow_mul]; norm_num
  have hs : ∀ a : ℝ≥0∞, (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h1 : P (⋃ i ∈ t, B i) ≤ (c * P₀ (⋃ i ∈ t, B i)) ^ (1 / 2 : ℝ) := by
    calc _ ≤ ∑ i ∈ t, P (B i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ t, (c * P₀ (B i)) ^ (1 / 2 : ℝ) * P₂ (B i) ^ (1 / 2 : ℝ) := Finset.sum_le_sum fun i hi => by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← hs (P (B i))]
          exact ENNReal.rpow_le_rpow (h i hi) (by norm_num)
      _ ≤ (∑ i ∈ t, ((c * P₀ (B i)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑ i ∈ t, (P₂ (B i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.inner_le_Lp_mul_Lq _ _ _ Real.HolderConjugate.two_two
      _ = (c * P₀ (⋃ i ∈ t, B i)) ^ (1 / 2 : ℝ) * P₂ (⋃ i ∈ t, B i) ^ (1 / 2 : ℝ) := by
          simp only [hr]
          rw [← Finset.mul_sum, measure_biUnion_finset₀ h0 fun i hi => (hB i hi).nullMeasurableSet,
            measure_biUnion_finset₀ h2 fun i hi => (hB i hi).nullMeasurableSet]
      _ ≤ (c * P₀ (⋃ i ∈ t, B i)) ^ (1 / 2 : ℝ) * 1 := by
          gcongr
          exact ENNReal.rpow_le_one prob_le_one (by norm_num)
      _ = _ := mul_one _
  calc _ ≤ ((c * P₀ (⋃ i ∈ t, B i)) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ zero_le h1 2
    _ = _ := by rw [← ENNReal.rpow_natCast]; exact hr _

end IGBlueprint.Lib.N39_4Fin
