import IGBlueprint.Lib.N37_4FinGrpCam
import IGBlueprint.Lib.GaussCM
import IGBlueprint.Lib.N22_1FieldChar

/-!
# Node 79.1, `ForeMoveStep`: Cameron-Martin in a part of the domain

Two laws of fields on `U` have the characters of Gaussian fields with the Green form of the same `A ⊆ U` and with means `M`, `M'`. If in a part `V` the difference
`M - M'` is the limit of the Green potentials of tests `φ n` which have a limit of finite energy in `U`, then the restriction of the first field to `V` is absolutely
continuous to the restriction of the second one (`fld_ac`). The mass of the `φ n` may lie outside `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N79_1Fom
open IGBlueprint IGBlueprint.Lib QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper.CameronMartin
open IGBlueprint.Lib.N37_4Fin N30_2AmbientCov
open IGBlueprint.Lib.N25_2 (ev measurable_ev)
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- Inner products with a joint limit: the sequence converges. -/
theorem conv_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} {c : ℝ}
    (h : Tendsto (fun p : ℕ × ℕ => ⟪u p.1, u p.2⟫) atTop (𝓝 c)) : ∃ x, Tendsto u atTop (𝓝 x) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
  have h1 := ((h.comp GaussCM.tendsto_diag_fst).sub (h.const_mul 2)).add (h.comp GaussCM.tendsto_diag_snd)
  have h2 : Tendsto (fun p : ℕ × ℕ => ‖u p.1 - u p.2‖ ^ 2) atTop (𝓝 0) := by
    have e : c - 2 * c + c = 0 := by ring
    rw [e] at h1
    refine h1.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun p => ?_
  rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

variable {U A : Window} (hU : ZBAdmissible U) (hAU : A ≤ U)

theorem sub_eq_smul (φ ψ : Test U) : φ - ψ = φ + (-1 : ℝ) • ψ := by rw [neg_smul, one_smul, sub_eq_add_neg]

include hU hAU in
theorem riesz_sub (φ ψ : Test U) : ambientRiesz A (φ - ψ) = ambientRiesz A φ - ambientRiesz A ψ := by
  rw [sub_eq_smul, N26_1Fin.ambientRiesz_add hU hAU, N26_1Fin.ambientRiesz_smul hU hAU, neg_smul, one_smul, sub_eq_add_neg]

include hU hAU in
/-- A sequence of finite energy in `U` converges in the energy space of every part `A`. -/
theorem riesz_conv {φ : ℕ → Test U} {c : ℝ} (h : Tendsto (fun p : ℕ × ℕ => greenCov (points U) (φ p.1) (φ p.2)) atTop (𝓝 c)) :
    ∃ x : GradSpace A, Tendsto (fun n => ambientRiesz A (φ n)) atTop (𝓝 x) := by
  have h0 : Tendsto (fun p : ℕ × ℕ => ⟪ambientRiesz U (φ p.1), ambientRiesz U (φ p.2)⟫) atTop (𝓝 c) := by
    refine h.congr fun p => ?_
    exact N26_1Fin.greenCov_eq hU le_rfl _ _
  obtain ⟨x, hx⟩ := conv_of_inner (u := fun n => ambientRiesz U (φ n)) h0
  refine cauchySeq_tendsto_of_complete ?_
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (cauchySeq_iff_tendsto_dist_atTop_0.1 hx.cauchySeq))
  rw [dist_eq_norm, dist_eq_norm, ← riesz_sub hU hAU, ← riesz_sub hU le_rfl]
  have h1 := N26_1Fin.greenCov_le hU hAU (φ p.1 - φ p.2)
  rw [N26_1Fin.greenCov_eq hU hAU, N26_1Fin.greenCov_eq hU le_rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact le_of_sq_le_sq h1 (norm_nonneg _)

variable {ν ν' : Measure (Fld U)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] {M M' : Fld U}

include hU hAU in
/-- **Cameron-Martin in a part of the domain.** -/
theorem fld_ac (hc : Gau A ν (fun T => T) M) (hc' : Gau A ν' (fun T => T) M') {φ : ℕ → Test U} {c : ℝ}
    (hφ : Tendsto (fun p : ℕ × ℕ => greenCov (points U) (φ p.1) (φ p.2)) atTop (𝓝 c)) {V : Window} (hV : V ≤ U)
    (hm : ∀ c : CoordJ, Tendsto (fun n => greenCov (points A) (φ n) (testIncl V U (LQGMetric.comb V c))) atTop
      (𝓝 (M (testIncl V U (LQGMetric.comb V c)) - M' (testIncl V U (LQGMetric.comb V c))))) :
    ν.map (restrictField V) ≪ ν'.map (restrictField V) := by
  let X : Test U → Fld U → ℝ := fun φ T => dev (fun T => T) M' φ T
  have hXm : ∀ φ, Measurable (X φ) := fun φ => measurable_dev measurable_id φ
  have hXg : IsGaussianProcess X ν' := dev_process hU hAU (h := fun T => T) measurable_id hc' fun φ => φ
  have hX0 : ∀ φ, ∫ T, X φ T ∂ν' = 0 := fun φ => dev_mean hU hAU (h := fun T => T) measurable_id hc' φ
  have hcov : ∀ f g : Test U, cov[X f, X g; ν'] = greenCov (points A) f g := fun f g =>
    dev_cov hU hAU (h := fun T => T) measurable_id hc' f g
  let σ : ℕ → Test U →₀ ℝ := fun n => Finsupp.single (φ n) 1
  have hsupp : ∀ n, (Finsupp.single (φ n) (1 : ℝ)).support = {φ n} := fun n => Finsupp.support_single _ one_ne_zero
  have hcomb : ∀ n, CameronMartin.comb X (σ n) = X (φ n) := fun n => by
    funext T
    simp only [CameronMartin.comb, σ, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
  have hsh : ∀ n j, covShift X ν' (σ n) j = greenCov (points A) (φ n) j := fun n j => by
    simp only [covShift, covK, σ, hsupp, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    exact Eq.trans (covariance_comm _ _) (hcov _ _)
  obtain ⟨x, hx⟩ := riesz_conv hU hAU hφ
  have hcm := GaussCM.map_shift_ac hXg hXm hX0 σ ⟪x, x⟫ (fun j => ⟪x, ambientRiesz A j⟫) (by
      have h1 : Tendsto (fun p : ℕ × ℕ => ⟪ambientRiesz A (φ p.1), ambientRiesz A (φ p.2)⟫) atTop (𝓝 ⟪x, x⟫) := by
        rw [← prod_atTop_atTop_eq]
        exact (hx.comp tendsto_fst).inner (hx.comp tendsto_snd)
      refine h1.congr fun p => ?_
      rw [hcomb, hcomb, hcov, N26_1Fin.greenCov_eq hU hAU]) (fun j => by
      refine (hx.inner tendsto_const_nhds).congr fun n => ?_
      rw [hsh, N26_1Fin.greenCov_eq hU hAU])
  let I : CoordJ → Test U := fun j => testIncl V U (LQGMetric.comb V j)
  have hmx : ∀ j, ⟪x, ambientRiesz A (I j)⟫ = M (I j) - M' (I j) := fun j => by
    refine tendsto_nhds_unique ((hx.inner tendsto_const_nhds).congr fun n => ?_) (hm j)
    rw [N26_1Fin.greenCov_eq hU hAU]
  have hr : Measurable (restrictField V : Fld U → Fld V) := N2_3R.measurable_restrictField hV
  have hra : ∀ (T : Fld U) (χ : Test V), restrictField V T χ = T (testIncl V U χ) := fun T χ => part_apply hV T χ
  let G : Fld V := restrictField V M - restrictField V M'
  have hGa : ∀ χ : Test V, G χ = M (testIncl V U χ) - M' (testIncl V U χ) := fun χ => by
    show restrictField V M χ - restrictField V M' χ = _
    rw [hra, hra]
  have hGm : Measurable fun T : Fld U => restrictField V T + G := (N25_2.measurable_add_fld G).comp hr
  -- the first law is the shift of the second one
  have hlaw : ν.map (restrictField V) = ν'.map (fun T => restrictField V T + G) := by
    have : IsProbabilityMeasure (ν.map (restrictField V)) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν'.map fun T => restrictField V T + G) := (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance
    refine N22_1.fld_measure_eq_of_char fun χ => ?_
    have hcis : AEStronglyMeasurable (fun T : Fld V => cis (T χ)) (ν.map (restrictField V)) := (N22_1Kern.measurable_cisp χ).aestronglyMeasurable
    have hcis' : AEStronglyMeasurable (fun T : Fld V => cis (T χ)) (ν'.map fun T => restrictField V T + G) :=
      (N22_1Kern.measurable_cisp χ).aestronglyMeasurable
    rw [integral_map hr.aemeasurable hcis, integral_map hGm.aemeasurable hcis']
    simp only [hra]
    rw [hc]
    have e : ∀ T : Fld U, cis ((restrictField V T + G) χ) = cis (T (testIncl V U χ)) * cis (G χ) := fun T => by
      show cis (restrictField V T χ + G χ) = _
      rw [N42_1Fin.cis_add, hra]
    simp only [e]
    rw [integral_mul_const, hc', ← N24_3Fin.charG_add, hGa]
    congr 1; ring
  rw [hlaw]
  -- the shift, read through the values at the tests
  intro S hS
  obtain ⟨S', hS', hSS, hS0⟩ : ∃ S', S ⊆ S' ∧ MeasurableSet S' ∧ (ν'.map (restrictField V)) S' = 0 := exists_measurable_superset_of_null hS
  refine measure_mono_null hS' ?_
  rw [Measure.map_apply hr hSS] at hS0
  rw [Measure.map_apply hGm hSS]
  have he := measurableEmbedding_pairJ V
  have hB : MeasurableSet (pairJ V '' S') := he.measurableSet_image.2 hSS
  let R : (Test U → ℝ) → (CoordJ → ℝ) := fun v j => v (I j) + M' (I j)
  have hR : Measurable R := measurable_pi_iff.2 fun j => (measurable_pi_apply _).add_const _
  have hXa : Measurable fun (T : Fld U) (j : Test U) => X j T := measurable_pi_iff.2 hXm
  have hXb : Measurable fun (T : Fld U) (j : Test U) => X j T + ⟪x, ambientRiesz A j⟫ := measurable_pi_iff.2 fun j => (hXm j).add_const _
  have h1 : (ν'.map fun (T : Fld U) (j : Test U) => X j T) (R ⁻¹' (pairJ V '' S')) = 0 := by
    rw [Measure.map_apply hXa (hR hB)]
    refine measure_mono_null (fun T hT => ?_) hS0
    have e : R (fun j => X j T) = pairJ V (restrictField V T) := by
      funext j
      show T (I j) - M' (I j) + M' (I j) = restrictField V T (LQGMetric.comb V j)
      rw [hra]; ring
    have hT' : R (fun j => X j T) ∈ pairJ V '' S' := hT
    rw [e] at hT'
    exact he.injective.mem_set_image.1 hT'
  have h2 := hcm h1
  rw [Measure.map_apply hXb (hR hB)] at h2
  refine measure_mono_null (fun T hT => ?_) h2
  have e : R (fun j => X j T + ⟪x, ambientRiesz A j⟫) = pairJ V (restrictField V T + G) := by
    funext j
    show T (I j) - M' (I j) + ⟪x, ambientRiesz A (I j)⟫ + M' (I j) = restrictField V T (LQGMetric.comb V j) + G (LQGMetric.comb V j)
    rw [hra, hmx, hGa]; ring
  show R (fun j => X j T + ⟪x, ambientRiesz A j⟫) ∈ pairJ V '' S'
  rw [e]; exact mem_image_of_mem _ hT

end IGBlueprint.Lib.N79_1Fom
