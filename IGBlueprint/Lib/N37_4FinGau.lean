import IGBlueprint.Lib.N25_6FinGsn
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N24_3FinPush
import LQGMetric.Papers.GM.S2.SpatialIndepZB
import QuantumZipper.Proofs.GFF.Existence.GaussianSeries

/-!
# Node 37.4: a field with Gaussian characters in the clopen parts of its domain

`h` is a random distribution on `U` whose characters are those of a Gaussian field with mean `M` and the Green form of an open `A ⊆ U`.
In an open part `C` of `A` with `A \ C` open the restriction of `h` has the law of the free field with the mean `M` (`law_part`), and the
restrictions to disjoint parts are independent (`indep_parts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.GFF (testIncl coe_testIncl)

section Gau

variable {U A : Window} {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ] {h : Ω → Fld U} {M : Fld U}

/-- Gaussian characters with the mean `M` and the Green form of `A`. -/
def Gau (A : Window) (Γ : Measure Ω) (h : Ω → Fld U) (M : Fld U) : Prop :=
  ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian (M φ) (greenCov (points A) φ φ)

variable (hU : ZBAdmissible U) (hAU : A ≤ U) (hh : Measurable h) (hc : Gau A Γ h M)

/-- The centred value. -/
def dev (h : Ω → Fld U) (M : Fld U) (φ : Test U) (x : Ω) : ℝ := h x φ - M φ

include hh in
theorem measurable_dev (φ : Test U) : Measurable (dev h M φ) := ((measurable_distOn_apply φ).comp hh).sub_const _

omit [MeasurableSpace Ω] in
theorem dev_sum {ι : Type*} (I : Finset ι) (c : ι → ℝ) (P : ι → Test U) (x : Ω) :
    ∑ i ∈ I, c i * dev h M (P i) x = dev h M (∑ i ∈ I, c i • P i) x := by
  unfold dev
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

include hU hAU hh hc in
theorem dev_law (φ : Test U) : Γ.map (dev h M φ) = gaussianReal 0 (greenCov (points A) φ φ).toNNReal := by
  refine N42_1Fin.law_of_char (measurable_dev hh φ).aemeasurable (N26_1Fin.greenCov_nonneg hU hAU φ) fun t => ?_
  have h1 := hc (t • φ)
  have h2 : greenCov (points A) (t • φ : Test U) (t • φ : Test U) = t ^ 2 * greenCov (points A) φ φ := by
    rw [N26_1Fin.greenCov_eq hU hAU, N26_1Fin.greenCov_eq hU hAU, N26_1Fin.ambientRiesz_smul hU hAU,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h3 : ∀ x, cis (t * dev h M φ x) = cis (h x (t • φ)) * cis (-(M (t • φ))) := fun x => by
    rw [← N42_1Fin.cis_add]; unfold dev; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring_nf
  simp_rw [h3]
  rw [integral_mul_const, h1, h2, ← N24_3Fin.charG_add, add_neg_cancel, mul_zero]

include hU hAU hh hc in
theorem dev_memLp (φ : Test U) : MemLp (dev h M φ) 2 Γ := by
  have h1 : MemLp id 2 (Γ.map (dev h M φ)) := by
    rw [dev_law hU hAU hh hc]; exact memLp_id_gaussianReal 2
  exact h1.comp_of_map (measurable_dev hh φ).aemeasurable

include hU hAU hh hc in
theorem dev_var (φ : Test U) : Var[dev h M φ; Γ] = greenCov (points A) φ φ := by
  have h1 : Var[id; Γ.map (dev h M φ)] = Var[id ∘ dev h M φ; Γ] := variance_map aemeasurable_id (measurable_dev hh φ).aemeasurable
  rw [dev_law hU hAU hh hc, variance_id_gaussianReal] at h1
  rw [show dev h M φ = id ∘ dev h M φ from rfl, ← h1, Real.coe_toNNReal _ (N26_1Fin.greenCov_nonneg hU hAU φ)]

include hU hAU hh hc in
theorem dev_cov (φ ψ : Test U) : cov[dev h M φ, dev h M ψ; Γ] = greenCov (points A) φ ψ := by
  have h1 := variance_add (dev_memLp hU hAU hh hc φ) (dev_memLp hU hAU hh hc ψ)
  have h2 : dev h M φ + dev h M ψ = dev h M (φ + ψ) := funext fun x => by
    show h x φ - M φ + (h x ψ - M ψ) = h x (φ + ψ) - M (φ + ψ)
    rw [map_add, map_add]; ring
  rw [h2, dev_var hU hAU hh hc, dev_var hU hAU hh hc, dev_var hU hAU hh hc, N26_1Fin.greenCov_eq hU hAU, N26_1Fin.greenCov_eq hU hAU,
    N26_1Fin.greenCov_eq hU hAU, N26_1Fin.ambientRiesz_add hU hAU, real_inner_add_add_self] at h1
  rw [N26_1Fin.greenCov_eq hU hAU]; linarith

include hU hAU hh hc in
theorem dev_mean (φ : Test U) : ∫ x, dev h M φ x ∂Γ = 0 := by
  have h1 : ∫ y, y ∂Γ.map (dev h M φ) = ∫ x, dev h M φ x ∂Γ :=
    integral_map (measurable_dev (M := M) hh φ).aemeasurable (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
  rw [← h1, dev_law hU hAU hh hc]
  exact integral_id_gaussianReal

include hU hAU hh hc in
theorem dev_process {T : Type*} (P : T → Test U) : IsGaussianProcess (fun t => dev h M (P t)) Γ := by
  refine QuantumZipper.GFFExist.gs_isGaussianProcess (fun t => (measurable_dev hh _).aemeasurable) fun I c => ?_
  refine ⟨(greenCov (points A) (∑ i, c i • P i : Test U) (∑ i, c i • P i : Test U)).toNNReal, ?_, ?_⟩
  · simp_rw [dev_sum Finset.univ c fun i : I => P i]
    exact (measurable_dev hh _).aemeasurable
  · simp_rw [dev_sum Finset.univ c fun i : I => P i]
    exact dev_law hU hAU hh hc _

/-! ### Parts of the domain -/

variable {C : Window} (hCA : C ≤ A) (hsp : IsOpen (points A \ points C))

theorem part_apply (hCU : C ≤ U) (T : Fld U) (φ : Test C) : restrictField C T φ = T (testIncl C U φ) := by
  rw [N25_2.restrictField_eq hCU, InteractingSLE.GFF.restrictDist_apply]

theorem part_zero (hCU : C ≤ U) (φ : Test C) {x : ℂ} (hx : x ∉ points C) : (testIncl C U φ : ℂ → ℝ) x = 0 := by
  rw [coe_testIncl hCU]
  exact image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)

include hAU hCA hsp in
/-- The Green form in a part. -/
theorem part_green (φ ψ : Test C) : greenCov (points A) (testIncl C U φ) (testIncl C U ψ) = greenCov (points C) φ ψ := by
  have hCU : C ≤ U := hCA.trans hAU
  have h1 : greenCov (points A) (testIncl C U φ) (testIncl C U ψ) = greenCov (points C) (testIncl C U φ) (testIncl C U ψ) :=
    GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel (show points C ⊆ points A from hCA)).symm C.isOpen hsp
      disjoint_sdiff_right (fun x hx => part_zero hCU φ hx.2) (fun x hx => part_zero hCU ψ hx.2)
  rw [h1, coe_testIncl hCU, coe_testIncl hCU]

include hU hAU hh hc hCA hsp in
/-- **The law of the field in a part.** -/
theorem law_part (hM : HarmonicDist (restrictField C M) (points C)) :
    Γ.map (fun x => restrictField C (h x)) = gffLaw C (hvalue (restrictField C M)) := by
  have hCU : C ≤ U := hCA.trans hAU
  obtain ⟨g, hg1, hg2⟩ := hM
  have hv : EqOn (hvalue (restrictField C M)) g (points C) := fun z hz => N26_2.hvalue_eq C.isOpen subset_rfl hg1 hg2 hz
  have hcont : ContinuousOn (hvalue (restrictField C M)) (points C) :=
    (show ContinuousOn g (points C) from fun z hz => (hg1 z hz).1.continuousAt.continuousWithinAt).congr hv
  have hm : ∀ φ : Test C, ∫ z, hvalue (restrictField C M) z * φ z = M (testIncl C U φ) := fun φ => by
    rw [← part_apply hCU, hg2 φ φ.tsupport_subset]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show hvalue _ z * φ z = g z * φ z
    by_cases hz : z ∈ points C
    · rw [hv hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]
  have he : (fun (φ : Test C) x => restrictField C (h x) φ - ∫ z, hvalue (restrictField C M) z * φ z) =
      fun φ => dev h M (testIncl C U φ) := by
    funext φ x; rw [hm, part_apply hCU]; rfl
  refine N27_1Fin.map_eq_gff (InteractingSLE.GFF.zbAdmissible_mono hCU hU) (hcont.locallyIntegrableOn C.isOpen.measurableSet)
    ⟨inferInstance, (N2_3R.measurable_restrictField hCU).comp hh, ?_⟩
  rw [he]
  exact ⟨fun φ => measurable_dev hh _, dev_process hU hAU hh hc _, fun φ => dev_mean hU hAU hh hc _, fun φ ψ => by
    exact (dev_cov hU hAU hh hc _ _).trans (part_green hAU hCA hsp φ ψ)⟩

include hU hAU hh hc in
/-- **The fields in disjoint parts are independent.** -/
theorem indep_parts {n : ℕ} (C : Fin n → Window) (hCA : ∀ i, C i ≤ A) (hsp : ∀ i, IsOpen (points A \ points (C i)))
    (hd : ∀ i j, i ≠ j → Disjoint (points (C i)) (points (C j))) : iIndepFun (fun i x => restrictField (C i) (h x)) Γ := by
  have hCU : ∀ i, C i ≤ U := fun i => (hCA i).trans hAU
  have hA := InteractingSLE.GFF.zbAdmissible_mono hAU hU
  let X : (i : Fin n) → Test (C i) → Ω → ℝ := fun i φ => dev h M (testIncl (C i) U φ)
  have hX : IsGaussianProcess (fun (q : (i : Fin n) × Test (C i)) x => X q.1 q.2 x) Γ :=
    dev_process hU hAU hh hc fun q : (i : Fin n) × Test (C i) => testIncl (C q.1) U q.2
  have hcov : ∀ i j, i ≠ j → ∀ (φ : Test (C i)) (ψ : Test (C j)), cov[X i φ, X j ψ; Γ] = 0 := fun i j hij φ ψ => by
    have e1 : (testIncl (C i) U φ : ℂ → ℝ) = testIncl (C i) A φ := by rw [coe_testIncl (hCU i), coe_testIncl (hCA i)]
    have e2 : (testIncl (C j) U ψ : ℂ → ℝ) = testIncl (C j) A ψ := by rw [coe_testIncl (hCU j), coe_testIncl (hCA j)]
    show cov[dev h M _, dev h M _; Γ] = 0
    rw [dev_cov hU hAU hh hc, e1, e2]
    exact GM.zeroGFFTestCov_eq_zero_of_split (union_sdiff_cancel (show points (C i) ⊆ points A from hCA i)).symm (C i).isOpen
      (hsp i) disjoint_sdiff_right (fun x hx => part_zero (hCA i) φ hx.2)
      (fun x hx => part_zero (hCA j) ψ (Set.disjoint_left.1 (hd i j hij) hx)) (hA _).1.2.2 (hA _).2.2.2 (hA _).1.2.2 (hA _).2.2.2
  have hind : iIndepFun (fun i x φ => X i φ x) Γ :=
    IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := X) hX (fun i φ => (measurable_dev hh _).aemeasurable) hcov
  have hmap := hind.comp (fun i (u : Test (C i) → ℝ) φ => u φ + M (testIncl (C i) U φ))
    fun i => measurable_pi_iff.2 fun φ => (measurable_pi_apply φ).add_const _
  rw [iIndepFun_iff_iIndep] at hmap ⊢
  convert hmap using 1
  funext i
  show MeasurableSpace.comap _ (MeasurableSpace.comap (fun (T : Fld (C i)) (φ : Test (C i)) => T φ) MeasurableSpace.pi) = _
  rw [MeasurableSpace.comap_comp]
  congr 1
  funext x φ
  show restrictField (C i) (h x) φ = dev h M _ x + M _
  rw [part_apply (hCU i)]; unfold dev; ring

end Gau

end IGBlueprint.Lib.N37_4Fin
