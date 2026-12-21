import IGBlueprint.Lib.N3_2RuleLocal
import InteractingSLE.Spec.Restart.DomainMarkovMean
import InteractingSLE.Spec.Restart.DomainMarkovLocP

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric
open InteractingSLE.LocalSets InteractingSLE.WholeField InteractingSLE.Restart.DomainMarkov InteractingSLE.Restart.DomainMarkov.Mean
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {Ω : Type} {ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual history-marked local-set kernel transports to any
observable charted union of active components. The local-set mean is
retained as the conditional mean, including the background and the
charted winding shift. -/
theorem exists_actual_marked_chart_kernel {f : Ω→HField} (hf : Measurable f)
    {u₀ : ℂ→ℝ} (hzero : IsZeroBoundaryGFF upperHalfPlaneOpens (centredField f u₀) P)
    {A : Ω→Set ℂ} (hA : Measurable[mΩ,hittingSigma] A) (hℋ : ℋ ≤ mΩ)
    (hmark : IsHistoryAvoidanceLocal ℋ A (centredField f u₀) P)
    (hAc : ∀ᵐ ω ∂P,A ω⊆QuantumZipper.H ∧ IsOpen (QuantumZipper.H\A ω))
    {c : Ω→Chart} (hc : ∀ ω,(c ω).IsConformal)
    (hdom : ∀ z,MeasurableSet[ℋ] {ω | z∈(c ω).dom})
    (hfwd : ∀ z,Measurable[ℋ] ({ω | z∈(c ω).dom}.indicator fun ω=>(c ω).1 z))
    (hliftm : ∀ z,Measurable[ℋ] ({ω | z∈(c ω).dom}.indicator fun ω=>(c ω).2.2 z))
    (hliftc : ∀ ω,ContinuousOn (c ω).2.2 (c ω).dom)
    {V : Ω→Set ℂ} (hVo : ∀ ω,IsOpen (V ω)) (hVH : ∀ ω,V ω⊆QuantumZipper.H)
    {E : Set Ω} (hcover : ∀ᵐ ω ∂P,ω∈E →
      (c ω).2.1 '' V ω⊆QuantumZipper.H\A ω ∧
      ∀ z∈(c ω).2.1 '' V ω,connectedComponentIn (QuantumZipper.H\A ω) z⊆(c ω).2.1 '' V ω)
    (a k : ℝ) :
    let 𝒦 := germSigma A (centredField f u₀) ⊔ ℋ
    letI : MeasurableSpace Ω := mΩ
    ∃ g : Ω→HField,Measurable[germSigma A (centredField f u₀)] g ∧
      (∀ᵐ ω ∂P,IsHarmonicDistOn (g ω) (QuantumZipper.H\A ω)) ∧
      ∀ ψ : HTest,∀ F : Set Ω,MeasurableSet[ℋ] F →
        (∀ᵐ ω ∂P,ω∈F→ω∈E) → (∀ ω∈F,tsupport ψ⊆V ω) →
        ∀ᵐ ω ∂P,ω∈F→
          P[fun ω=>Complex.exp (Complex.I*(Chart.chartTransport (hc ω) 1 a k (f ω) ψ:ℂ)) | 𝒦] ω =
          Complex.exp (Complex.I*(Chart.chartTransport (hc ω) 1 a k
            (g ω+smoothDist upperHalfPlaneOpens u₀) ψ:ℂ)-
            (((1/2:ℝ)*zeroGFFTestCov (V ω) ψ ψ:ℝ):ℂ)) := by
  let H₀ := centredField f u₀
  let 𝒦 := germSigma A H₀ ⊔ ℋ
  letI : MeasurableSpace Ω := mΩ
  change ∃ g : Ω→HField,_
  have h𝒦 : 𝒦 ≤ mΩ := sup_le (germSigma_le hA hzero.measurable) hℋ
  obtain ⟨g,hgm,hgH,hG⟩ := Sec7.Lemma72C.exists_germLaw_of_isHistoryAvoidanceLocal hzero hA hℋ hmark hAc
  let M : Ω→HField := fun ω=>g ω+smoothDist upperHalfPlaneOpens u₀
  have hMm : Measurable[𝒦] M := (measurable_add_dist _).comp (hgm.mono le_sup_left le_rfl)
  have hGc : IsCondZeroBoundaryGFF P 𝒦 (fun ω=>QuantumZipper.H\A ω) (fun ω=>f ω-M ω) := by
    have hEq : (fun ω=>centredField f u₀ ω-g ω)=(fun ω=>f ω-M ω) := by
      funext ω; dsimp [centredField,M]; abel
    rw [←hEq]
    exact hG
  have hcond (φ : HTest) : ∀ᵐ ω ∂P,ω∈E→tsupport φ⊆(c ω).2.1 '' V ω →
      P[fun ω=>Complex.exp (Complex.I*(f ω φ:ℂ)) | 𝒦] ω =
        Complex.exp (Complex.I*(M ω φ:ℂ)-(((1/2:ℝ)*zeroGFFTestCov ((c ω).2.1 '' V ω) φ φ:ℝ):ℂ)) := by
    filter_upwards [condExp_cexp_eq_rangeKerCF h𝒦 hf hMm hGc φ,hcover,hAc] with ω hkernel hC hAω hE hφ
    obtain ⟨hsub,hcomp⟩ := hC hE
    have heq := zeroGFFTestCov_eq_of_isClopen hAω.2 sdiff_subset
      (isOpen_image_inv (hc ω) (hVo ω) (hVH ω)) hsub
      (isOpen_diff_of_forall_connectedComponentIn_subset hAω.2 hcomp) φ hφ
    simpa only [rangeKerCF,heq] using hkernel
  refine ⟨g,hgm,hgH,fun ψ F hF hFE hs=>?_⟩
  exact ae_condExp_cexp_chartTransport_sub h𝒦 hc (fun z=>show MeasurableSet[𝒦] _ from (show ℋ≤𝒦 from le_sup_right) _ (hdom z))
    (fun z=>(hfwd z).mono le_sup_right le_rfl) (fun z=>(hliftm z).mono le_sup_right le_rfl)
    hliftc hf a k hVo hVH hcond ψ ((show ℋ≤𝒦 from le_sup_right) _ hF) hFE hs

end IGBlueprint.Lib.N3_2
