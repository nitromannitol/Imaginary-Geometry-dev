import IGBlueprint.Lib.ExtMillerWuLoc

/-!
# A change of boundary data away from a flow line, with the field kept near the line

The argument of `flow_local`, for one line, recording also that the new field is equal to the old one
on the test functions supported in the bounded set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.GeneralLocal

open InteractingSLE InteractingSLE.RLC InteractingSLE.Restart.FlowLocalityGen
open InteractingSLE.Restart.FlowStopIdentCMI

theorem flow_local_on {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (θ₁ y₁ : ℝ) {b bR : ℝ → ℝ}
    {J J' : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    (hbR : IsPiecewiseConstantBoundaryData bR J') {O : Set ℝ} (hO : IsOpen O) (hy : y₁ ∈ O)
    (hbO : ∀ x ∈ O, b x = bR x) {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVO : ∀ z ∈ closure V, z.im = 0 → z.re ∈ O) {S : Type} [MeasurableSpace S] (Q₀ : Measure S)
    [IsProbabilityMeasure Q₀] {H₀ : S → LQGMetric.DistOn upperHalfPlaneOpens}
    (hH : IsGFFWithBoundaryData Q₀ H₀ b J) {Γ₁ : S → ℝ≥0 → ℂ} {U₁ : S → ℝ≥0∞}
    (h₁ : IsFlowLine κ b J y₁ θ₁ Q₀ H₀ Γ₁ U₁) :
    ∃ (Q : Measure S) (H' : S → LQGMetric.DistOn upperHalfPlaneOpens) (α₁ : S → ℝ≥0 → ℂ)
      (ζ₁ : S → ℝ≥0∞), IsProbabilityMeasure Q ∧ Q₀ ≪ Q ∧ Q ≪ Q₀ ∧
      IsGFFWithBoundaryData Q H' bR J' ∧ IsFlowLine κ bR J' y₁ θ₁ Q H' α₁ ζ₁ ∧
      (∀ (x : S) (φ : LQGMetric.TestOn upperHalfPlaneOpens), tsupport φ ⊆ V → H' x φ = H₀ x φ) ∧
      ∀ᵐ x ∂Q₀, StoppedAgree V (Γ₁ x) (U₁ x) (α₁ x) (ζ₁ x) := by
  classical
  have h13 : Exist.Theorem13Statement.{0} := AuditFix.ContactInputs.theorem13
  have h12 : Exist.Theorem12Statement.{0} := AuditFix.ContactInputs.theorem12
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have hCM := flowLineStopIdentGStatement_of_pocketMeanIdent.{0} pocketMeanIdentStatement
  have hext : ∀ κ : ℝ, 0 < κ → κ < 4 → Restart.StoppedExtendWF.StoppedHullExtendGKStatement.{0} κ :=
    fun κ hκ _ => WFS.stoppedHullExtendGKStatement_of_through hκ (WFS.throughKernelStatement h12 h13 hκ)
  obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  obtain ⟨uR, huR, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hbR
  have hq : IsBoundedHarmonicExtension (fun x => bR x - b x) ((J ∪ J' : Finset ℝ) : Set ℝ)
      fun z => uR z - u z :=
    isBoundedHarmonicExtension_mono' (isBoundedHarmonicExtension_sub huR hu)
      (by simp only [Finset.coe_union]; exact (union_comm _ _).subset)
  obtain ⟨N, F, hNo, hKN, hNO, hFq, hFΔ⟩ := exists_cmCut hb hbR hO hbO hq hy hVb.isCompact_closure hVO
  have huc : ContinuousOn u QuantumZipper.H := fun z hz => ((hu.1 z hz).1.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hu.2.1
  have hΛ := F.ae_tendsto_pair huc hC (hH.2 u hu)
  have hΛm : Measurable fun x => F.pair (H₀ x) := F.measurable_pair.comp hH.1
  have hint := integrable_exp_neg_of_isGFF hb hH F F.abs_testSeq_le hΛm hΛ
  set E : ℝ := ∫ x, Real.exp (-F.pair (H₀ x)) ∂Q₀ with hE
  have hE0 : 0 < E := integral_exp_pos hint
  set k : ℝ := E⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 hE0
  have hZint : Integrable (fun x => k * Real.exp (-F.pair (H₀ x))) Q₀ := hint.const_mul k
  have hprob : IsProbabilityMeasure
      (Q₀.withDensity fun x => ENNReal.ofReal (k * Real.exp (-F.pair (H₀ x)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZint (ae_of_all _ fun x => (mul_pos hk0 (Real.exp_pos _)).le),
      integral_const_mul, ← hE, hk, inv_mul_cancel₀ hE0.ne', ENNReal.ofReal_one]
  have hĤ := isGFFWithBoundaryData_shift hb F hq hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hint hk0 hprob
  obtain ⟨α₁, ζ₁, hα₁⟩ := exists_isFlowLine_of_param h12p h13 hκ hbR y₁ θ₁ hĤ
  refine ⟨_, _, α₁, ζ₁, hprob, absolutelyContinuous_withDensity_exp hΛm hk0,
    withDensity_absolutelyContinuous _ _, hĤ, hα₁, ?_,
    ae_stoppedAgree_of_G hCM hext h12p h13 hκ hκ4 hb hbR hO hbO hNo hNO hV hVb hKN
      hq hFq hFΔ y₁ θ₁ hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hk0 hprob h₁ hα₁⟩
  intro x φ hφ
  have hTc : ContinuousOn (fun z => (uR z - u z) - F.f z) (upperHalfPlaneOpens : Set ℂ) := by
    have huRc : ContinuousOn uR QuantumZipper.H := fun z hz =>
      ((huR.1 z hz).1.continuousAt).continuousWithinAt
    exact (huRc.sub huc).sub F.smooth.continuous.continuousOn
  have h0 : SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens
      (fun z => (uR z - u z) - F.f z) φ = 0 := by
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply hTc]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · have hzH : z ∈ QuantumZipper.H := φ.tsupport_subset hz
      have := hFq z (hKN (subset_closure (hφ hz))) hzH
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  change H₀ x φ + SupercriticalConformalCovariance.GM24.smoothDist upperHalfPlaneOpens
      (fun z => (uR z - u z) - F.f z) φ = H₀ x φ
  rw [h0, add_zero]

end IGBlueprint.PrintedIV.GeneralLocal
