import InteractingSLE.Spec.AuditFix.StrongCross
import InteractingSLE.Spec.Supplement.RLCG7aAssembly
import InteractingSLE.Spec.Supplement.RLCG7aHarmAssembly
import InteractingSLE.Spec.Supplement.RLCG7aMeanIdentAssembly
import InteractingSLE.Spec.Coupling.WFSLeafDualNAssembly

/-!
# Node 27.4: changing the boundary data away from the openings

Two boundary data that agree on an open set `O` of the line, and a bounded buffer `V` whose closure
meets the line only in `O`. On one probability space there is an equivalent measure and one fixed
distribution `T`, vanishing on `V`, such that `H₀ + T` has the second data; its flow lines agree with
the flow lines of `H₀` until they leave `V`. This is Corollary G7a of IG I with the shift kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N27_4Fin

open InteractingSLE InteractingSLE.RLC InteractingSLE.Restart InteractingSLE.Restart.FlowStopIdentCM
  InteractingSLE.Restart.FlowStopIdentCMI InteractingSLE.Restart.FlowLocalityGen
open QuantumZipper (H)
open SupercriticalConformalCovariance.GM24 (smoothDist)

theorem exists_world {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) {b bR : ℝ → ℝ} {J Ĵ : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) (hbR : IsPiecewiseConstantBoundaryData bR Ĵ)
    {O : Set ℝ} (hO : IsOpen O) {y₀ : ℝ} (hy₀ : y₀ ∈ O) (hbO : ∀ x ∈ O, b x = bR x)
    {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hVO : ∀ z ∈ closure V, z.im = 0 → z.re ∈ O)
    {S : Type} [MeasurableSpace S] {Q₀ : Measure S} [IsProbabilityMeasure Q₀]
    {H₀ : S → LQGMetric.DistOn upperHalfPlaneOpens} (hH : IsGFFWithBoundaryData Q₀ H₀ b J) :
    ∃ (Q : Measure S) (T : LQGMetric.DistOn upperHalfPlaneOpens), IsProbabilityMeasure Q ∧ Q ≪ Q₀ ∧ Q₀ ≪ Q ∧
      (∀ φ : LQGMetric.TestOn upperHalfPlaneOpens, tsupport φ ⊆ V → T φ = 0) ∧
      IsGFFWithBoundaryData Q (fun x => H₀ x + T) bR Ĵ ∧
      ∀ (y θ : ℝ) (Γ α : S → ℝ≥0 → ℂ) (U ζ : S → ℝ≥0∞), IsFlowLine κ b J y θ Q₀ H₀ Γ U →
        IsFlowLine κ bR Ĵ y θ Q (fun x => H₀ x + T) α ζ →
        ∀ᵐ x ∂Q₀, StoppedAgree V (Γ x) (U x) (α x) (ζ x) := by
  classical
  have h12 : Exist.Theorem12Statement.{0} := Sec5.Aux61Cpt.theorem12Statement_of_cptCover
  have h13 : Exist.Theorem13Statement.{0} := Sec5.Aux61Cpt.theorem13Statement_of_cptCover
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hCM : FlowLineStopIdentGStatement.{0} :=
    flowLineStopIdentGStatement_of_pocketMeanIdent pocketMeanIdentStatement
  have hext : ∀ κ : ℝ, 0 < κ → κ < 4 → Restart.StoppedExtendWF.StoppedHullExtendGKStatement.{0} κ :=
    fun κ hκ _ => WFS.stoppedHullExtendGKStatement_of_through hκ (WFS.throughKernelStatement h12 h13 hκ)
  obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨uR, huR, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hbR
  have hq : IsBoundedHarmonicExtension (fun x => bR x - b x) ((J ∪ Ĵ : Finset ℝ) : Set ℝ)
      fun z => uR z - u z :=
    isBoundedHarmonicExtension_mono' (isBoundedHarmonicExtension_sub huR hu)
      (by simp only [Finset.coe_union]; exact (union_comm _ _).subset)
  obtain ⟨N, F, hNo, hKN, hNO, hFq, hFΔ⟩ := exists_cmCut hb hbR hO hbO hq hy₀ hVb.isCompact_closure hVO
  have huc : ContinuousOn u H := fun z hz => ((hu.1 z hz).1.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hu.2.1
  have hΛ := F.ae_tendsto_pair huc hC (hH.2 u hu)
  have hΛm : Measurable fun x => F.pair (H₀ x) := F.measurable_pair.comp hH.1
  have hint := integrable_exp_neg_of_isGFF hb hH F F.abs_testSeq_le hΛm hΛ
  set E : ℝ := ∫ x, Real.exp (-F.pair (H₀ x)) ∂Q₀ with hE
  have hE0 : 0 < E := integral_exp_pos hint
  set k : ℝ := E⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 hE0
  set Z : S → ℝ := fun x => k * Real.exp (-F.pair (H₀ x)) with hZ
  have hZint : Integrable Z Q₀ := hint.const_mul k
  have hZ1 : ∫ x, Z x ∂Q₀ = 1 := by
    rw [hZ, integral_const_mul, ← hE, hk, inv_mul_cancel₀ hE0.ne']
  have hprob : IsProbabilityMeasure (Q₀.withDensity fun x => ENNReal.ofReal (k * Real.exp (-F.pair (H₀ x)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZint (ae_of_all _ fun x => (mul_pos hk0 (Real.exp_pos _)).le)]
    show ENNReal.ofReal (∫ x, Z x ∂Q₀) = 1
    rw [hZ1, ENNReal.ofReal_one]
  have hĤ := isGFFWithBoundaryData_shift hb F hq hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hint hk0 hprob
  refine ⟨_, smoothDist upperHalfPlaneOpens fun z => (uR z - u z) - F.f z, hprob,
    withDensity_absolutelyContinuous _ _, absolutelyContinuous_withDensity_exp hΛm hk0, fun φ hφ => ?_, hĤ,
    fun y θ Γ α U ζ hΓ hα => ae_stoppedAgree_of_G hCM hext h12p h13 hκ hκ4 hb hbR hO hbO hNo hNO hV hVb hKN
      hq hFq hFΔ y θ hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hk0 hprob hΓ hα⟩
  have hqc : ContinuousOn (fun z => uR z - u z) H := fun z hz =>
    ((hq.1 z hz).1.continuousAt).continuousWithinAt
  have hTc : ContinuousOn (fun z => (uR z - u z) - F.f z) H := hqc.sub F.smooth.continuous.continuousOn
  rw [SupercriticalConformalCovariance.GM24.smoothDist_apply hTc]
  refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  · have h1 : z ∈ tsupport φ := subset_tsupport _ hz
    have h2 : z ∈ H := φ.tsupport_subset h1
    have h3 := hFq z (hKN (subset_closure (hφ h1))) h2
    simp only [Pi.zero_apply]
    rw [h3, sub_self, mul_zero]

end IGBlueprint.Lib.N27_4Fin
