import IGBlueprint.Lib.N3_2CompleteVersion
import InteractingSLE.Spec.Restart.DomainMarkovS2
import InteractingSLE.Spec.Sec6.Prop61BExplored
import InteractingSLE.Spec.Sec7.Lemma71GLoc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6
open InteractingSLE.Supp9B InteractingSLE.LocalSets QuantumZipper LQGMetric
open InteractingSLE.Restart.DomainMarkov

/-- Complete actual flow lines admit simultaneous field-determined
versions and the history-marked Gaussian kernel at arbitrary successive
measurable Galmarino rules. In particular a holder can be explored first
through its full lifetime and the neighbor stopped by a chart clock
read from the complete holder. -/
theorem exists_actual_complete_exploration {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω→HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {n : ℕ} (x θ : Fin n→ℝ) {η : Fin n→Ω→ℝ≥0→ℂ} {ζ : Fin n→Ω→ℝ≥0∞}
    (hη : ∀ i,IsFlowLine k D.value D.changes (x i) (θ i) P f (η i) (ζ i))
    (hTop : ∀ i,∀ᵐ ω ∂P,ζ i ω=⊤) (hProper : ∀ᵐ ω ∂P,∀ i,IsProperCurve (η i ω))
    {u₀ : ℂ→ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀) :
    ∃ R : Fin n→Ω→ℝ≥0→ℂ,(∀ i ω,Continuous (R i ω)) ∧ (∀ i ω,R i ω 0=x i) ∧
      (∀ i t,Measurable (fun ω=>R i ω t)) ∧ (∀ᵐ ω ∂P,∀ i,R i ω=η i ω) ∧
      (∀ i (t : ℝ≥0),∃ F : HField→ℂ,Measurable F ∧ (fun ω=>R i ω t)=ᵐ[P] fun ω=>F (WholeField.centredField f u₀ ω)) ∧
      (∀ i,IsEntranceHistoryLocal (R i) (WholeField.centredField f u₀) P) ∧
      (∀ i ω t,0≤(R i ω t).im) ∧ (∀ᵐ ω ∂P,∀ i,Tendsto (R i ω) atTop (Bornology.cobounded ℂ)) ∧
      ∀ S : Fin n→(Fin n→Hist)→(ℚ≥0→ℂ)→ℝ≥0∞,
        (∀ i,Measurable (Function.uncurry (S i))) → (∀ i,IsGalmarino (S i)) →
        let A := explored R (ruleStop S R)
        let ℋ := stoppedHistSigma R (ruleStop S R)
        letI : MeasurableSpace Ω := mΩ
        Measurable[mΩ,hittingSigma] A ∧ ℋ ≤ mΩ ∧ IsLocalSet A (WholeField.centredField f u₀) P ∧
        WholeField.IsHistoryAvoidanceLocal ℋ A (WholeField.centredField f u₀) P ∧
        ∃ g : Ω→HField,IsLocalSetMean A (WholeField.centredField f u₀) P g ∧
          ∀ φ : TestOn upperHalfPlaneOpens,∀ᵐ ω ∂P,∀ z₀∈QuantumZipper.H\A ω,
            tsupport φ⊆connectedComponentIn (QuantumZipper.H\A ω) z₀ →
            P[fun ω' => Complex.exp (Complex.I*(WholeField.centredField f u₀ ω' φ:ℂ)) |
              germSigma A (WholeField.centredField f u₀) ⊔ ℋ] ω =
            Complex.exp (Complex.I*(g ω φ:ℂ))*
                ((Real.exp (-(1/2)*zeroGFFTestCov (connectedComponentIn (QuantumZipper.H\A ω) z₀) φ φ):ℝ):ℂ) := by
  choose R₀ hR₀c hR₀0 hR₀m hR₀a hR₀d hR₀l using fun i=>actual_complete_entrance_version hk hD hG (hη i) (hTop i) hu₀
  let clamp : ℂ→ℂ := fun z=>(z.re:ℂ)+((max z.im 0 : ℝ):ℂ)*Complex.I
  have hclamp : Continuous clamp := (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.max continuous_const)).mul_const _)
  have hfix (z : ℂ) (hz : 0≤z.im) : clamp z=z := by apply Complex.ext <;> simp [clamp,max_eq_left hz]
  let R : Fin n→Ω→ℝ≥0→ℂ := fun i ω t=>clamp (R₀ i ω t)
  have hRc (i : Fin n) (ω : Ω) : Continuous (R i ω) := hclamp.comp (hR₀c i ω)
  have hR0 (i : Fin n) (ω : Ω) : R i ω 0=x i := by change clamp (R₀ i ω 0)=_; rw [hR₀0,hfix]; simp
  have hRm (i : Fin n) (t : ℝ≥0) : Measurable (fun ω=>R i ω t) := hclamp.measurable.comp (hR₀m i t)
  have hRae : ∀ᵐ ω ∂P,∀ i,R i ω=η i ω := by
    filter_upwards [ae_all_iff.2 hR₀a,hProper] with ω hω hP i
    funext t
    change clamp (R₀ i ω t)=η i ω t
    rw [hω i,hfix _ ((hP i).2.2.1 t)]
  have hRd (i : Fin n) (t : ℝ≥0) : ∃ F : HField→ℂ,Measurable F ∧ (fun ω=>R i ω t)=ᵐ[P] fun ω=>F (WholeField.centredField f u₀ ω) := by
    obtain ⟨F,hFm,hF⟩ := hR₀d i t
    exact ⟨clamp ∘ F,hclamp.measurable.comp hFm,hF.mono fun ω he=>congrArg clamp he⟩
  have him (i : Fin n) (ω : Ω) (t : ℝ≥0) : 0≤(R i ω t).im := by
    change 0≤(clamp (R₀ i ω t)).im
    simp [clamp]
  have hRl (i : Fin n) : IsEntranceHistoryLocal (R i) (WholeField.centredField f u₀) P := by
    apply Sec7.Lemma71G.isEntranceHistoryLocal_of_capAt (WholeField.measurable_centredField hG.1 u₀) (hRc i) (hRm i)
    · intro ω hω
      have h := hR0 i ω
      change 0<(R i ω 0).im at hω
      rw [h,Complex.ofReal_im] at hω
      exact lt_irrefl _ hω
    · intro m
      apply (WholeField.retainedRangeEntranceStatement k hk.1 hk.2 D.value D.changes hD (x i) (θ i) P f hG (η i) (ζ i) (hη i) u₀ hu₀ m
        (fun ω=>Sec7.Lemma71G.capAt (R i ω) m) (fun ω=>Sec7.Lemma71G.continuous_capAt (hRc i ω) m) (fun t=>hRm i _ ) ?_).isEntranceHistoryLocal
      filter_upwards [hRae,hTop i] with ω he ht t
      simp [Sec7.Lemma71G.capAt,capTime,he i,ht]
  have hRt : ∀ᵐ ω ∂P,∀ i,Tendsto (R i ω) atTop (Bornology.cobounded ℂ) := by
    filter_upwards [hRae,hProper] with ω he hP i
    rw [he i]
    exact tendsto_norm_atTop_iff_cobounded.1 (hP i).2.2.2
  have hzero := isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hG hu₀
  refine ⟨R,hRc,hR0,hRm,hRae,hRd,hRl,him,hRt,?_⟩
  intro S hSm hSg A ℋ
  letI : MeasurableSpace Ω := mΩ
  have hτm := measurable_ruleStop hRm hSm
  have hAm : Measurable[mΩ,hittingSigma] A := measurable_explored hRc hRm hτm
  have hℋ : ℋ ≤ mΩ := stoppedHistSigma_le hRm hτm
  have hloc : IsLocalSet A (WholeField.centredField f u₀) P :=
    isLocalSet_explored_of_tendsto hzero hRc hR0 hRm hRd hRl hRt hSm hSg (ruleStop_eq S R)
  have hmark : WholeField.IsHistoryAvoidanceLocal ℋ A (WholeField.centredField f u₀) P :=
    isHistoryAvoidanceLocal_ruleStop hzero.measurable hRc hR0 hRm hRd hRl hSm hSg
  obtain ⟨g,hg⟩ := IsLocalSet.exists_isLocalSetMean hzero hAm hloc
  exact ⟨hAm,hℋ,hloc,hmark,g,hg,fun φ=>ae_condExp_exp_eq_of_component_marked hzero hAm hloc hℋ hmark hg φ⟩

end IGBlueprint.Lib.N3_2
