import IGBlueprint.Lib.N27_3K1Fib
import IGBlueprint.Lib.N30_2Ker

/-!
# Node 27.1, piece Q14: the field law in a fibre when the Green law is known on an event

`condExp_on`: two observations which are read from each other on an event give there the same conditional
expectations. `fib_law_on`: the field law in the fibres of a kernel, on an event on which the conditional
characters are Gaussian.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q14

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1Fin (exists_seq_test cis_cont norm_cis_one tendsto_cov map_eq_gff)
open IGBlueprint.Lib.N26_1Fin (gff_of_char)
open IGBlueprint.Lib.N27_3K1 (fib_condExp)

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}

/-- What is read from an observation is known to it. -/
theorem sigma_le {H : Ω → X} {R : Ω → Y} {a : X → Y} (ha : Measurable a) (h1 : ∀ᵐ x ∂P, R x = a (H x)) :
    readSigma P R ≤ readSigma P H := by
  intro A hA
  obtain ⟨h2, C, hC, h3⟩ := N22_1Fin.mem_readSigma.1 hA
  refine N22_1Fin.mem_readSigma.2 ⟨h2, a ⁻¹' C, ha hC, ?_⟩
  filter_upwards [h1, h3] with x h4 h5
  rw [h5, h4]; rfl

/-- **Equal conditional expectations on an event.** -/
theorem condExp_on [IsProbabilityMeasure P] {H : Ω → X} {R : Ω → Y} (hR : AEMeasurable R P) {a : X → Y}
    {b : Y → X} {S : Set Y} (ha : Measurable a) (hb : Measurable b) (hS : MeasurableSet S)
    (h1 : ∀ᵐ x ∂P, R x = a (H x)) (h2 : ∀ᵐ x ∂P, R x ∈ S → H x = b (R x)) (f : Ω → ℂ) :
    ∀ᵐ x ∂P, R x ∈ S → (P[f | readSigma P H]) x = (P[f | readSigma P R]) x := by
  set E : Set Ω := hR.mk R ⁻¹' S
  have hE : MeasurableSet[readSigma P R] E := N30_2Ker.measurable_mk_readSigma hR hS
  have hle := sigma_le (P := P) ha h1
  have hs : ∀ t, MeasurableSet[readSigma P H] (E ∩ t) ↔ MeasurableSet[readSigma P R] (E ∩ t) := by
    refine fun t => ⟨fun h => ?_, fun h => hle _ h⟩
    obtain ⟨h3, C, hC, h4⟩ := N22_1Fin.mem_readSigma.1 h
    refine N22_1Fin.mem_readSigma.2 ⟨h3, S ∩ b ⁻¹' C, hS.inter (hb hC), ?_⟩
    filter_upwards [h4, h2, hR.ae_eq_mk] with x h5 h6 h7
    have e : x ∈ E ↔ R x ∈ S := by rw [h7]; rfl
    constructor
    · intro h8
      have h9 := e.1 h8.1
      exact ⟨h9, by rw [mem_preimage, ← h6 h9]; exact h5.1 h8⟩
    · intro h8
      exact h5.2 (by rw [h6 h8.1]; exact h8.2)
  have key := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := f)
    (N42_1Fin.readSigma_le (P := P) H) (N42_1Fin.readSigma_le (P := P) R) (hle _ hE) hs
  rw [Filter.EventuallyEq, ae_restrict_iff' (N42_1Fin.readSigma_le (P := P) R _ hE)] at key
  filter_upwards [key, hR.ae_eq_mk] with x h3 h4 h5
  exact h3 (show hR.mk R x ∈ S by rw [← h4]; exact h5)

variable [IsProbabilityMeasure P] {U : Window}

/-- **The field law in a fibre, on an event.** -/
theorem fib_law_on (hU : ZBAdmissible U) {F : Ω → X} {K : X → Measure (Fld U)} {h M : Ω → Fld U}
    (hK : Given P F h K) {A : Ω → Set ℂ} {E : Ω → Prop} (hA : ∀ᵐ x ∂P, IsOpen (A x) ∧ A x ⊆ points U)
    (hG : ∀ φ : Test U, ∀ᵐ x ∂P, E x → (P[fun x => cis (h x φ) | readSigma P F]) x =
      charGaussian (M x φ) (greenCov (A x) φ φ)) :
    ∀ᵐ x ∂P, E x → ∀ (W : Window) (m : ℂ → ℝ), points W = A x → LocallyIntegrableOn m (points W) →
      (∀ φ : Test U, tsupport φ ⊆ points W → M x φ = ∫ z, m z * φ z) →
      (K (F x)).map (restrictField W) = gffLaw W m := by
  have : Nonempty (Fld U) := ⟨0⟩
  have hm : ∀ φ : Test U, Measurable fun T : Fld U => cis (T φ) := fun φ =>
    cis_cont.measurable.comp (measurable_distOn_apply φ)
  have h1 : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, E x → ∫ T, cis (T (distGen U j)) ∂K (F x) =
      charGaussian (M x (distGen U j)) (greenCov (A x) (distGen U j) (distGen U j)) := by
    rw [ae_all_iff]; intro j
    filter_upwards [fib_condExp hK (hm (distGen U j)) fun x => (norm_cis_one _).le, hG (distGen U j)]
      with x h2 h3 hx
    rw [← h2, h3 hx]
  have hp : ∀ᵐ x ∂P, IsProbabilityMeasure (K (F x)) := ae_of_ae_map hK.1 hK.2.2.2.1
  filter_upwards [h1, hA, hp] with x h2' h3 h4 hx W m hW hmi hM
  have h2 := fun j => h2' j hx
  have hWU : W ≤ U := by
    show points W ⊆ points U
    rw [hW]; exact h3.2
  have hall : ∀ φ : Test U, ∫ T, cis (T φ) ∂K (F x) = charGaussian (M x φ) (greenCov (A x) φ φ) := by
    intro φ
    obtain ⟨j, hj⟩ := exists_seq_test φ
    have h5 := tendsto_cov (A := W) hU hWU hj
    rw [hW] at h5
    have h6 : Tendsto (fun i => M x (distGen U (j i))) atTop (𝓝 (M x φ)) := ((M x).continuous.tendsto φ).comp hj
    have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
    have h7 := (hcc.tendsto _).comp (h6.prodMk_nhds h5)
    have h8 : Tendsto (fun i => ∫ T, cis (T (distGen U (j i))) ∂K (F x)) atTop
        (𝓝 (∫ T, cis (T φ) ∂K (F x))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
        (integrable_const _) (fun k => ae_of_all _ fun h => (norm_cis_one _).le) (ae_of_all _ fun T => ?_)
      · exact (hm _).aestronglyMeasurable
      · exact (cis_cont.tendsto _).comp ((T.continuous.tendsto φ).comp hj)
    refine tendsto_nhds_unique h8 (h7.congr fun i => ?_)
    exact (h2 (j i)).symm
  refine map_eq_gff (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hmi
    (gff_of_char (InteractingSLE.GFF.zbAdmissible_mono hWU hU) hmi (N2_3R.measurable_restrictField hWU) fun φ => ?_)
  have e : (asTest U φ : ℂ → ℝ) = φ := N2_3.coe_asTest φ (φ.tsupport_subset.trans hWU)
  have h4 := hall (asTest U φ)
  rw [hM _ (by rw [e]; exact φ.tsupport_subset), e, ← hW] at h4
  rw [← h4]
  refine integral_congr_ae (ae_of_all _ fun T => ?_)
  show cis (restrictField W T φ) = _
  rw [N2_3R.restrictField_apply hWU]

end IGBlueprint.Lib.N27_1Q14
