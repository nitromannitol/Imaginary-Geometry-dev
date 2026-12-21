import IGBlueprint.Lib.N3_2RuleLocal
import InteractingSLE.Spec.Restart.DomainMarkovLocP

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric
open LocalSets WholeField Restart.DomainMarkov
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {Ω : Type} {ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual marked physical kernel is Gaussian on a random union of
components of the stopped complement. This gives the precise physical
kernel premise of the native relative-history coupling theorem whenever
the charted active domain has been identified geometrically. -/
theorem exists_actual_physical_kernel {f : Ω→HField} (hf : Measurable f)
    {u₀ : ℂ→ℝ} (hzero : IsZeroBoundaryGFF upperHalfPlaneOpens (centredField f u₀) P)
    {A : Ω→Set ℂ} (hA : Measurable[mΩ,hittingSigma] A) (hℋ : ℋ ≤ mΩ)
    (hmark : IsHistoryAvoidanceLocal ℋ A (centredField f u₀) P)
    (hAc : ∀ᵐ ω ∂P,A ω⊆QuantumZipper.H ∧ IsOpen (QuantumZipper.H\A ω)) :
    let 𝒦 := germSigma A (centredField f u₀) ⊔ ℋ
    letI : MeasurableSpace Ω := mΩ
    ∃ g : Ω→HField,Measurable[germSigma A (centredField f u₀)] g ∧
      (∀ᵐ ω ∂P,IsHarmonicDistOn (g ω) (QuantumZipper.H\A ω)) ∧
      ∀ φ : HTest,∀ᵐ ω ∂P,∀ C : Set ℂ,C⊆QuantumZipper.H\A ω →
        (∀ z∈C,connectedComponentIn (QuantumZipper.H\A ω) z⊆C) → tsupport φ⊆C →
        P[fun ω=>Complex.exp (Complex.I*(f ω φ:ℂ)) | 𝒦] ω =
          Complex.exp (Complex.I*((g ω+smoothDist upperHalfPlaneOpens u₀) φ:ℂ)-
            (((1/2:ℝ)*zeroGFFTestCov C φ φ:ℝ):ℂ)) := by
  let H₀ := centredField f u₀
  let 𝒦 := germSigma A H₀ ⊔ ℋ
  letI : MeasurableSpace Ω := mΩ
  have h𝒦 : 𝒦 ≤ mΩ := sup_le (germSigma_le hA hzero.measurable) hℋ
  obtain ⟨g,hgm,hgH,hG⟩ := Sec7.Lemma72C.exists_germLaw_of_isHistoryAvoidanceLocal hzero hA hℋ hmark hAc
  let M : Ω→HField := fun ω=>g ω+smoothDist upperHalfPlaneOpens u₀
  have hMm : Measurable[𝒦] M := (measurable_add_dist _).comp (hgm.mono le_sup_left le_rfl)
  have hGc : IsCondZeroBoundaryGFF P 𝒦 (fun ω=>QuantumZipper.H\A ω) (fun ω=>f ω-M ω) := by
    have hEq : (fun ω=>centredField f u₀ ω-g ω)=(fun ω=>f ω-M ω) := by
      funext ω; dsimp [centredField,M]; abel
    rw [←hEq]
    exact hG
  refine ⟨g,hgm,hgH,fun φ=>?_⟩
  filter_upwards [condExp_cexp_eq_rangeKerCF h𝒦 hf hMm hGc φ,hAc] with ω hω hC C hsub hcomp hφ
  have hc := isOpen_of_forall_connectedComponentIn_subset hC.2 hsub hcomp
  have hcov := zeroGFFTestCov_eq_of_isClopen hC.2 sdiff_subset hc hsub
    (isOpen_diff_of_forall_connectedComponentIn_subset hC.2 hcomp) φ hφ
  simpa only [rangeKerCF,hcov,M] using hω

/-- A chosen local-set mean, used by the boundary comparison theorem,
also gives the actual marked kernel on every union of components. -/
theorem actual_physical_kernel_of_mean {f g : Ω→HField} (hf : Measurable f)
    {u₀ : ℂ→ℝ} (hzero : IsZeroBoundaryGFF upperHalfPlaneOpens (centredField f u₀) P)
    {A : Ω→Set ℂ} (hA : Measurable[mΩ,hittingSigma] A) (hℋ : ℋ ≤ mΩ)
    (hloc : IsLocalSet A (centredField f u₀) P)
    (hmark : IsHistoryAvoidanceLocal ℋ A (centredField f u₀) P)
    (hg : IsLocalSetMean A (centredField f u₀) P g) (φ : HTest) :
    let 𝒦 := germSigma A (centredField f u₀) ⊔ ℋ
    letI : MeasurableSpace Ω := mΩ
    ∀ᵐ ω ∂P,∀ C : Set ℂ,C⊆QuantumZipper.H\A ω →
      (∀ z∈C,connectedComponentIn (QuantumZipper.H\A ω) z⊆C) → tsupport φ⊆C →
      P[fun ω=>Complex.exp (Complex.I*(f ω φ:ℂ)) | 𝒦] ω =
        Complex.exp (Complex.I*((g ω+smoothDist upperHalfPlaneOpens u₀) φ:ℂ)-
          (((1/2:ℝ)*zeroGFFTestCov C φ φ:ℝ):ℂ)) := by
  let H₀ := centredField f u₀
  let 𝒦 := germSigma A H₀ ⊔ ℋ
  letI : MeasurableSpace Ω := mΩ
  have hAc := hloc.2.1
  have hle := germSigma_le hA hzero.measurable
  have h𝒦 : 𝒦 ≤ mΩ := sup_le hle hℋ
  obtain ⟨M,hMm,hMe,hMχ⟩ := WholeField.exists_condExp_germSigma_history hzero hA hℋ hmark hAc φ
  have hMi : Integrable M P := integrable_condExp.congr hMe.symm
  have hMg : M=ᵐ[P] fun ω=>g ω φ := by
    have e1 : P[P[fun ω=>H₀ ω φ | 𝒦] | germSigma A H₀]=ᵐ[P]
        P[fun ω=>H₀ ω φ | germSigma A H₀] := condExp_condExp_of_le le_sup_left h𝒦
    have e2 : P[P[fun ω=>H₀ ω φ | 𝒦] | germSigma A H₀]=ᵐ[P] P[M | germSigma A H₀] :=
      condExp_congr_ae hMe.symm
    rw [condExp_of_stronglyMeasurable hle hMm.stronglyMeasurable hMi] at e2
    exact e2.symm.trans (e1.trans (Sec6.IsLocalSetMean.ae_eq_condExp_germSigma hzero hA hloc hg φ).symm)
  let b := smoothDist upperHalfPlaneOpens u₀ φ
  have hfactor : (fun ω=>Complex.exp (Complex.I*(f ω φ:ℂ))) =
      fun ω=>Complex.exp (Complex.I*(b:ℂ))*Complex.exp (Complex.I*(H₀ ω φ:ℂ)) := by
    funext ω
    simp only [H₀,centredField,b,sub_apply,←Complex.exp_add,Complex.ofReal_sub]
    congr 1; ring
  have hXi := GFF.integrable_exp_I_mul (P:=P) ((measurable_distOn_apply φ).comp hzero.measurable)
  have hb : StronglyMeasurable[𝒦] (fun _ : Ω=>Complex.exp (Complex.I*(b:ℂ))) := stronglyMeasurable_const
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hb
    (by simpa [ContinuousLinearMap.mul_apply'] using hXi.const_mul (Complex.exp (Complex.I*(b:ℂ)))) hXi
  rw [hfactor]
  filter_upwards [hpull,hMχ,hMg,hAc] with ω hp hχ hgm hAω C hsub hcomp hφ
  simp only [ContinuousLinearMap.mul_apply',Function.comp_apply] at hp
  change P[fun ω=>Complex.exp (Complex.I*(b:ℂ))*Complex.exp (Complex.I*(H₀ ω φ:ℂ)) | 𝒦] ω=_
  rw [hp]
  change Complex.exp (Complex.I*(b:ℂ))*P[fun ω=>Complex.exp (Complex.I*(centredField f u₀ ω φ:ℂ)) | 𝒦] ω=_
  rw [←hχ,hgm,relClosureH_eq hAω.1 hAω.2]
  have hCo := isOpen_of_forall_connectedComponentIn_subset hAω.2 hsub hcomp
  rw [zeroGFFTestCov_eq_of_isClopen hAω.2 sdiff_subset hCo hsub
    (isOpen_diff_of_forall_connectedComponentIn_subset hAω.2 hcomp) φ hφ]
  rw [Complex.ofReal_exp,←Complex.exp_add,←Complex.exp_add]
  simp only [add_apply,b,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  congr 1; ring

end IGBlueprint.Lib.N3_2
