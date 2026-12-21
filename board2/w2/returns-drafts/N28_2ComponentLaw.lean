import IGBlueprint.Lib.N22_1PlaneAmbientLawCountable
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1ProperFieldMarginal
import IGBlueprint.Lib.N21_3Clopen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Real

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N25_2 N21_2 LQGMetric InteractingSLE.GFF

/-- The characteristic functional of the actual Dirichlet field with
its given harmonic mean, in an arbitrary Greenian window. -/
theorem gffLaw_char {C : Window} (hC : ZBAdmissible C) {m : ℂ→ℝ}
    (hm : LocallyIntegrableOn m (points C)) (φ : Test C) :
    (∫ T,cis (T φ)∂gffLaw C m)=charGaussian (∫ z,m z*φ z) (greenCov (points C) φ φ) := by
  let ν := gffLaw C (fun _=>0)
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_gffLaw hC locallyIntegrableOn_zero
  have hZ := isZeroBoundaryGFF_gffLaw_zero hC
  have hChar (ψ : Test C) : (∫ T,cis (T ψ)∂ν)=charGaussian 0 (greenCov (points C) ψ ψ) := by
    have hφ := hZ.process.gaussian.hasGaussianLaw_eval ψ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hZ.process.centered ψ)
    rw [←covariance_self hφ.aemeasurable,hZ.process.covariance_eq] at hi
    have he : (fun T : Fld C=>cis (T ψ))=fun T=>cexp (I*(T ψ:ℂ)) := by funext T;unfold cis;rw [mul_comm]
    rw [he,hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    ring
  have hg : GFF ν (fun T=>T+regular C m) m := by
    apply (gff_iff hm).2
    refine ⟨inferInstance,measurable_add_fld _,?_⟩
    simpa only [add_sub_cancel_right] using hZ
  have hLaw := proper_field_marginal hm hC hg
  rw [←hLaw,ambient_shift_char hChar,N25_2.regular_apply hm]

/-- Under the complete absolute marked Gaussian restart law, the
field in every actual open complement component has the Dirichlet
law with the represented mean. The countable scalar carrier of the
absolute exit law suffices for this entire distributional claim. -/
theorem absolute_component_law {a : PlaneRay} {p : Seed} {s : ℝ}
    (hg : a.geometricTo s) {C : Window} (hC : ZBAdmissible C)
    (hSub : points C⊆a.outside s) (hOpen : IsOpen (a.outside s\points C))
    {K : Measure PlaneField} [IsProbabilityMeasure K] (M : PlaneField)
    (hMean : Represents M (a.outside s) (a.mean p s)) (hm : LocallyIntegrableOn (a.mean p s) (points C))
    (hChar : ∀ c : CoordJ,K.map (fun z=>z (comb ⊤ c))=
      gaussianReal (M (comb ⊤ c)) (greenCov (a.outside s) (comb ⊤ c) (comb ⊤ c)).toNNReal) :
    K.map (restrictDist C)=gffLaw C (a.mean p s) := by
  let V : Window := ⟨a.outside s,(isClosed_trace a s hg.1 hg.2.2.1).isOpen_compl⟩
  have hV := trace_zbAdmissible_to hg
  obtain ⟨ν,hν,hZ,hK⟩ := plane_gaussian_law_eq_of_comb (V:=V) hV M hChar
  letI := hν
  have hνChar (φ : PlaneTest) : (∫ T,cis (T φ)∂ν)=charGaussian 0 (greenCov (points V) φ φ) := by
    have hφ := hZ.gaussian.hasGaussianLaw_eval φ
    have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hZ.centered φ)
    rw [←covariance_self hφ.aemeasurable,hZ.covariance_eq'] at hi
    have he : (fun T : PlaneField=>cis (T φ))=fun T=>cexp (I*(T φ:ℂ)) := by funext T;unfold cis;rw [mul_comm]
    rw [he,hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    ring
  haveI : IsProbabilityMeasure (K.map (restrictDist C)) := (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist C).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (gffLaw C (a.mean p s)) := isProbabilityMeasure_gffLaw hC hm
  apply fld_measure_eq_of_char
  intro φ
  let ψ : PlaneTest := testIncl C ⊤ φ
  have hψ : (ψ:ℂ→ℝ)=φ := coe_testIncl le_top φ
  have hMean' : M ψ=∫ z,a.mean p s z*φ z := by
    rw [hMean ψ (by rw [hψ]; exact φ.tsupport_subset.trans hSub),hψ]
  have hCov : greenCov (points V) ψ ψ=greenCov (points C) φ φ := by
    rw [hψ]
    exact N21_3.zeroGFFTestCov_eq_of_isClopen_general C.isOpen hSub hOpen (fun z hz=>φ.zero_on_compl hz)
  rw [integral_map (measurable_restrictDist C).aemeasurable ((continuous_cis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable),hK]
  have hEval : ∀ T : PlaneField,restrictDist C T φ=T ψ := fun T=>restrictDist_apply le_top T φ
  simp_rw [hEval]
  rw [ambient_shift_char hνChar,hMean',hCov,gffLaw_char hC hm]

/-- A single conull record event supports every later selection of
its open complement component, including a record-dependent bank
coordinate. No quantifier over the component is exchanged with AE. -/
theorem absolute_record_component_laws {p : Seed} {V : Window}
    {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {τ : PlaneRay→ℝ} (hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute τ)
    (hT : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V) :
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,
      Given J (markedObservation τ) Prod.snd K ∧
      ∀ᵐ x∂J,∀ C : Window,ZBAdmissible C → points C⊆x.1.outside (τ x.1) →
        IsOpen (x.1.outside (τ x.1)\points C) →
        (K (markedObservation τ x)).map (restrictDist C)=gffLaw C (x.1.mean p (τ x.1)) := by
  obtain ⟨hFin,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 τ hτ hT
  letI := hK
  refine ⟨K,hK,hGiven,?_⟩
  have hAll : ∀ᵐ x∂J,∀ c : CoordJ,(K (markedObservation τ x)).map (fun g=>g (comb ⊤ c))=
      gaussianReal (M (markedObservation τ x) (comb ⊤ c))
        (greenCov (x.1.outside (τ x.1)) (comb ⊤ c) (comb ⊤ c)).toNNReal := ae_all_iff.2 fun c=>hChar _
  filter_upwards [hAll,hRep,hJ.2.1,hT] with x hC hRep hx htx
  intro C hAdm hSub hOpen
  have hg := N30_1PastGeometry.geometricTo_mono hx.2.1.1 htx
  have hloc : LocallyIntegrableOn (x.1.mean p (τ x.1)) (points C) :=
    (continuousOn_of_harmonic (hRep.1.1.mono hSub)).locallyIntegrableOn C.isOpen.measurableSet
  exact absolute_component_law hg hAdm hSub hOpen _ hRep.2 hloc hC

end IGBlueprint.Lib.N28_2
