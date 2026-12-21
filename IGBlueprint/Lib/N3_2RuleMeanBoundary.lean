import IGBlueprint.Lib.N3_2RuleLocal
import IGBlueprint.Lib.N3_2LocalBoundary

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric LocalSets Sec6 WholeField
open InteractingSLE.Restart.DomainMarkov

/-- For actual complete field-determined curves, the means of two
nested successive rule stops have zero difference at every local
boundary where the smaller explored set agrees with the larger one.
This is the one-sided comparison needed both with the full union and
with the original holder alone. -/
theorem actual_rule_mean_boundary {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → HField} (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    {n : ℕ} {R : Fin n → Ω → ℝ≥0 → ℂ} {x : Fin n → ℝ}
    (hRc : ∀ i ω,Continuous (R i ω)) (hR0 : ∀ i ω,R i ω 0=x i)
    (hRm : ∀ i t,Measurable (fun ω=>R i ω t))
    (hRd : ∀ i (t : ℝ≥0),∃ F : HField → ℂ,Measurable F ∧ (fun ω=>R i ω t)=ᵐ[P] fun ω=>F (h ω))
    (hRl : ∀ i,IsEntranceHistoryLocal (R i) h P)
    (hRim : ∀ i ω t,0≤(R i ω t).im)
    (hRt : ∀ᵐ ω ∂P,∀ i,Tendsto (R i ω) atTop (Bornology.cobounded ℂ))
    {S L : Fin n → (Fin n → Hist) → (ℚ≥0 → ℂ) → ℝ≥0∞}
    (hSm : ∀ i,Measurable (Function.uncurry (S i))) (hSg : ∀ i,IsGalmarino (S i))
    (hLm : ∀ i,Measurable (Function.uncurry (L i))) (hLg : ∀ i,IsGalmarino (L i))
    (hle : ∀ i ω,ruleStop S R i ω≤ruleStop L R i ω)
    {gS gL : Ω → HField}
    (hgS : IsLocalSetMean (explored R (ruleStop S R)) h P gS)
    (hgL : IsLocalSetMean (explored R (ruleStop L R)) h P gL) :
    let A := explored R (ruleStop S R)
    let B := explored R (ruleStop L R)
    ∀ᵐ ω ∂P,∀ vS vL : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd vS (QuantumZipper.H\A ω)  →
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\A ω → gS ω φ=∫ z,vS z*φ z)  →
      InnerProductSpace.HarmonicOnNhd vL (QuantumZipper.H\B ω)  →
      (∀ φ : HTest,tsupport φ⊆QuantumZipper.H\B ω → gL ω φ=∫ z,vL z*φ z)  →
      ∀ p∈A ω∪{z : ℂ | z.im=0},(∃ r>0,B ω∩ball p r⊆A ω)  →
        Tendsto (fun z=>vL z-vS z) (𝓝[QuantumZipper.H\B ω] p) (𝓝 0) := by
  intro A B
  have hAm : Measurable[mΩ,hittingSigma] A := measurable_explored hRc hRm (measurable_ruleStop hRm hSm)
  have hBm : Measurable[mΩ,hittingSigma] B := measurable_explored hRc hRm (measurable_ruleStop hRm hLm)
  have hAloc : IsLocalSet A h P := isLocalSet_explored_of_tendsto hh hRc
    (fun i ω=>hR0 i ω) hRm hRd hRl hRt hSm hSg (ruleStop_eq S R)
  have hBloc : IsLocalSet B h P := isLocalSet_explored_of_tendsto hh hRc
    (fun i ω=>hR0 i ω) hRm hRd hRl hRt hLm hLg (ruleStop_eq L R)
  have hAunb : ∀ᵐ ω ∂P,∀ z∈lowerUnion (A ω),¬Bornology.IsBounded (connectedComponentIn (lowerUnion (A ω)) z) :=
    ae_of_all _ fun ω=>not_isBounded_lowerUnion_explored (fun i=>hRc i ω) (fun i=>by rw [hR0]; simp) (fun i t=>hRim i ω t)
  have hBdet : MeasurableSpace.comap B hittingSigma ≤ aeSigma (MeasurableSpace.comap h inferInstance) P :=
    comap_explored_le_aeSigma (P:=P) hRc hRd hLm hLg (ruleStop_eq L R)
  have hci := condIndepEv_of_le_aeSigma hh.measurable.comap_le hAm.comap_le hBdet
  have hsub (ω : Ω) : A ω⊆B ω := explored_mono fun i=>hle i ω
  have hU : (fun ω=>B ω∪A ω)=B := funext fun ω=>union_eq_left.2 (hsub ω)
  have hUmean : IsLocalSetMean (fun ω=>B ω∪A ω) h P gL := by rw [hU]; exact hgL
  have hcmp := IsLocalSetMean.ae_tendsto_sub_of_union hh hBm hAm hci hBloc hAloc hAunb hUmean hgS
  filter_upwards [hcmp,hBloc.2.1] with ω ⟨v,hv,hrep,hlim⟩ hBo vS vL hvS hS hvL hL p hp hcont
  rw [union_eq_left.2 (hsub ω)] at hv hrep hlim
  have he : EqOn v (fun z=>vL z-vS z) (QuantumZipper.H\B ω) := by
    apply Sec6.eqOn_of_integral_mul_eq hBo.2 sdiff_subset hv (hvL.sub (hvS.mono (sdiff_subset_sdiff_right (hsub ω))))
    intro φ hφ
    have hφS := hφ.trans (sdiff_subset_sdiff_right (hsub ω))
    have hvcS : ContinuousOn vS (QuantumZipper.H\B ω) := hvS.continuousOn.mono (sdiff_subset_sdiff_right (hsub ω))
    rw [←hrep φ hφ,hL φ hφ,hS φ hφS,←integral_sub
      (WholeField.integrable_mul_testOn hvL.continuousOn φ hφ) (WholeField.integrable_mul_testOn hvcS φ hφ)]
    congr 1
    funext z
    simp only [Pi.sub_apply,sub_mul]
  exact (hlim p hp hcont).congr' (eventually_nhdsWithin_of_forall fun z hz=>he hz)

end IGBlueprint.Lib.N3_2
