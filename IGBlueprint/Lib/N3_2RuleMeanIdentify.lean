import IGBlueprint.Lib.N3_2RuleMeanBoundary
import InteractingSLE.Spec.Sec6.Prop61BGlobal
import SupercriticalConformalCovariance.Frozen.IsConformalBijection

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric LocalSets Sec6 WholeField
open InteractingSLE.Restart.DomainMarkov SupercriticalConformalCovariance

/-- Proposition 6.1 on the actual nested exploration of complete
field-determined curves. Once the candidate mean's boundary is
identified on a complete-holder bank or a completed-neighbor bank,
the exact stopped mean follows on the whole active component. -/
theorem actual_rule_mean_identify {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→HField} (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    {n : ℕ} {R : Fin n→Ω→ℝ≥0→ℂ} {x : Fin n→ℝ}
    (hRc : ∀ i ω,Continuous (R i ω)) (hR0 : ∀ i ω,R i ω 0=x i)
    (hRm : ∀ i t,Measurable (fun ω=>R i ω t))
    (hRd : ∀ i (t : ℝ≥0),∃ F : HField→ℂ,Measurable F ∧ (fun ω=>R i ω t)=ᵐ[P] fun ω=>F (h ω))
    (hRl : ∀ i,IsEntranceHistoryLocal (R i) h P)
    (hRim : ∀ i ω t,0≤(R i ω t).im)
    (hRt : ∀ᵐ ω ∂P,∀ i,Tendsto (R i ω) atTop (Bornology.cobounded ℂ))
    {S L T : Fin n→(Fin n→Hist)→(ℚ≥0→ℂ)→ℝ≥0∞}
    (hSm : ∀ i,Measurable (Function.uncurry (S i))) (hSg : ∀ i,IsGalmarino (S i))
    (hLm : ∀ i,Measurable (Function.uncurry (L i))) (hLg : ∀ i,IsGalmarino (L i))
    (hTm : ∀ i,Measurable (Function.uncurry (T i))) (hTg : ∀ i,IsGalmarino (T i))
    (hSL : ∀ i ω,ruleStop S R i ω≤ruleStop L R i ω)
    (hTS : ∀ i ω,ruleStop T R i ω≤ruleStop S R i ω)
    {gS gL gT : Ω→HField}
    (hgS : IsLocalSetMean (explored R (ruleStop S R)) h P gS)
    (hgL : IsLocalSetMean (explored R (ruleStop L R)) h P gL)
    (hgT : IsLocalSetMean (explored R (ruleStop T R)) h P gT)
    {F : ℂ→ℝ} (hF : InnerProductSpace.HarmonicOnNhd F H)
    (hFb : ∃ M : ℝ,∀ z∈H,|F z|≤M) (χ : ℝ) :
    let A := explored R (ruleStop S R)
    let B := explored R (ruleStop L R)
    let C := explored R (ruleStop T R)
    ∀ᵐ ω ∂P,∀ z₀∈H\A ω,
      ∀ v vL vT : ℂ→ℝ,InnerProductSpace.HarmonicOnNhd v (H\A ω)→
      (∀ φ : HTest,tsupport φ⊆H\A ω→ gS ω φ=∫ x,v x*φ x)→
      InnerProductSpace.HarmonicOnNhd vL (H\B ω)→
      (∀ φ : HTest,tsupport φ⊆H\B ω→ gL ω φ=∫ x,vL x*φ x)→
      InnerProductSpace.HarmonicOnNhd vT (H\C ω)→
      (∀ φ : HTest,tsupport φ⊆H\C ω→ gT ω φ=∫ x,vT x*φ x)→
      ∀ (f φc : ℂ→ℂ) (G Lc : ℂ→ℝ) (E : Set ℂ),
      IsConformalBijection f (ball 0 1) (connectedComponentIn (H\A ω) z₀)→
      IsConformalBijection φc (connectedComponentIn (H\A ω) z₀) H→
      InnerProductSpace.HarmonicOnNhd G H→(∃ M,∀ w∈H,|G w|≤M)→
      ContinuousOn Lc (connectedComponentIn (H\A ω) z₀)→
      (∀ z∈connectedComponentIn (H\A ω) z₀,deriv φc z=‖deriv φc z‖*Complex.exp (Lc z*Complex.I))→
      E.Finite→
      (∀ q∈sphere (0:ℂ) 1,q∉E→∃ p : ℂ,Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p∈A ω∪{z : ℂ|z.im=0} ∧ (∃ r>0,B ω∩ball p r⊆A ω) ∧
            Tendsto (fun ζ=>vL (f ζ)+F (f ζ)-(G (φc (f ζ))-χ*Lc (f ζ))) (𝓝[ball 0 1] q) (𝓝 0)) ∨
          (p∈C ω∪{z : ℂ|z.im=0} ∧ (∃ r>0,A ω∩ball p r⊆C ω) ∧
            Tendsto (fun ζ=>vT (f ζ)+F (f ζ)-(G (φc (f ζ))-χ*Lc (f ζ))) (𝓝[ball 0 1] q) (𝓝 0))))→
      ∀ z∈connectedComponentIn (H\A ω) z₀,v z+F z=G (φc z)-χ*Lc z := by
  intro A B C
  have hAm : Measurable[mΩ,hittingSigma] A := measurable_explored hRc hRm (measurable_ruleStop hRm hSm)
  have hBm : Measurable[mΩ,hittingSigma] B := measurable_explored hRc hRm (measurable_ruleStop hRm hLm)
  have hCm : Measurable[mΩ,hittingSigma] C := measurable_explored hRc hRm (measurable_ruleStop hRm hTm)
  have hAloc : IsLocalSet A h P := isLocalSet_explored_of_tendsto hh hRc hR0 hRm hRd hRl hRt hSm hSg (ruleStop_eq S R)
  have hBloc : IsLocalSet B h P := isLocalSet_explored_of_tendsto hh hRc hR0 hRm hRd hRl hRt hLm hLg (ruleStop_eq L R)
  have hCloc : IsLocalSet C h P := isLocalSet_explored_of_tendsto hh hRc hR0 hRm hRd hRl hRt hTm hTg (ruleStop_eq T R)
  have hAunb : ∀ᵐ ω ∂P,∀ z∈lowerUnion (A ω),¬Bornology.IsBounded (connectedComponentIn (lowerUnion (A ω)) z) :=
    ae_of_all _ fun ω=>not_isBounded_lowerUnion_explored (fun i=>hRc i ω) (fun i=>by rw [hR0];simp) (fun i t=>hRim i ω t)
  have hCunb : ∀ᵐ ω ∂P,∀ z∈lowerUnion (C ω),¬Bornology.IsBounded (connectedComponentIn (lowerUnion (C ω)) z) :=
    ae_of_all _ fun ω=>not_isBounded_lowerUnion_explored (fun i=>hRc i ω) (fun i=>by rw [hR0];simp) (fun i t=>hRim i ω t)
  have hBdet : MeasurableSpace.comap B hittingSigma≤aeSigma (MeasurableSpace.comap h inferInstance) P :=
    comap_explored_le_aeSigma (P:=P) hRc hRd hLm hLg (ruleStop_eq L R)
  have hAdet : MeasurableSpace.comap A hittingSigma≤aeSigma (MeasurableSpace.comap h inferInstance) P :=
    comap_explored_le_aeSigma (P:=P) hRc hRd hSm hSg (ruleStop_eq S R)
  have hci := condIndepEv_of_le_aeSigma hh.measurable.comap_le hAm.comap_le hBdet
  have hciT := condIndepEv_of_le_aeSigma hh.measurable.comap_le hCm.comap_le hAdet
  exact ae_eqOn_component_of_subset_of_tendsto_global hh hAm hBm hCm
    (fun ω=>explored_mono (fun i=>hSL i ω)) (fun ω=>explored_mono (fun i=>hTS i ω))
    hci hciT hAloc hBloc hCloc hAunb hCunb hgS hgL hgT hF hFb χ

end IGBlueprint.Lib.N3_2
