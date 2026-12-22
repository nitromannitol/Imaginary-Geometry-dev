import InteractingSLE.Spec.Supplement.RLCG7aHarmAssembly
import InteractingSLE.Spec.Supplement.RLCG7aMeanIdentAssembly
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.AuditFix.BoundaryContactInputs

/-!
# Miller–Wu, interior dimension: change of boundary data away from the paths

`flow_local`: let `b, bR` be piecewise constant data that agree on an open set `O ⊆ ℝ`, and `V` a
bounded open set whose closure meets `ℝ` in `O`. For two flow lines of a field with data `b` there
is an equivalent measure, a field with data `bR` and two flow lines of it with the same seeds and
angles, which agree with the given ones up to the exit from `V`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open InteractingSLE InteractingSLE.RLC InteractingSLE.Restart.FlowLocalityGen
open InteractingSLE.Restart.FlowStopIdentCMI

theorem flow_local {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ < 4) (θ₁ θ₂ y₁ y₂ : ℝ) {b bR : ℝ → ℝ}
    {J J' : Finset ℝ} (hb : IsPiecewiseConstantBoundaryData b J)
    (hbR : IsPiecewiseConstantBoundaryData bR J') {O : Set ℝ} (hO : IsOpen O) (hy : y₁ ∈ O)
    (hbO : ∀ x ∈ O, b x = bR x) {V : Set ℂ} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hVO : ∀ z ∈ closure V, z.im = 0 → z.re ∈ O) {S : Type} [MeasurableSpace S] (Q₀ : Measure S)
    [IsProbabilityMeasure Q₀] {H₀ : S → LQGMetric.DistOn upperHalfPlaneOpens}
    (hH : IsGFFWithBoundaryData Q₀ H₀ b J) {Γ₁ Γ₂ : S → ℝ≥0 → ℂ} {U₁ U₂ : S → ℝ≥0∞}
    (h₁ : IsFlowLine κ b J y₁ θ₁ Q₀ H₀ Γ₁ U₁) (h₂ : IsFlowLine κ b J y₂ θ₂ Q₀ H₀ Γ₂ U₂) :
    ∃ (Q : Measure S) (H' : S → LQGMetric.DistOn upperHalfPlaneOpens) (α₁ α₂ : S → ℝ≥0 → ℂ)
      (ζ₁ ζ₂ : S → ℝ≥0∞), IsProbabilityMeasure Q ∧ Q₀ ≪ Q ∧ Q ≪ Q₀ ∧
      IsGFFWithBoundaryData Q H' bR J' ∧
      IsFlowLine κ bR J' y₁ θ₁ Q H' α₁ ζ₁ ∧ IsFlowLine κ bR J' y₂ θ₂ Q H' α₂ ζ₂ ∧
      ∀ᵐ x ∂Q₀, StoppedAgree V (Γ₁ x) (U₁ x) (α₁ x) (ζ₁ x) ∧
        StoppedAgree V (Γ₂ x) (U₂ x) (α₂ x) (ζ₂ x) := by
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
  obtain ⟨α₂, ζ₂, hα₂⟩ := exists_isFlowLine_of_param h12p h13 hκ hbR y₂ θ₂ hĤ
  refine ⟨_, _, α₁, α₂, ζ₁, ζ₂, hprob, absolutelyContinuous_withDensity_exp hΛm hk0,
    withDensity_absolutelyContinuous _ _, hĤ, hα₁, hα₂, ?_⟩
  filter_upwards [ae_stoppedAgree_of_G hCM hext h12p h13 hκ hκ4 hb hbR hO hbO hNo hNO hV hVb hKN
      hq hFq hFΔ y₁ θ₁ hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hk0 hprob h₁ hα₁,
    ae_stoppedAgree_of_G hCM hext h12p h13 hκ hκ4 hb hbR hO hbO hNo hNO hV hVb hKN
      hq hFq hFΔ y₂ θ₂ hH F.abs_testSeq_le F.tendsto_testSeq hΛm hΛ hk0 hprob h₂ hα₂] with x hx₁ hx₂
  exact ⟨hx₁, hx₂⟩

end IGBlueprint.Lib.ExtMillerWu
