import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N22_1TransferRayAE

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 LQGMetric

/-- Equal terminal scalar Gaussian laws under a common stopped ray
marginal give identical characteristic integrals over each ray event. -/
theorem terminal_slab_char {P Q : Measure (PlaneRay×PlaneField)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hCont : ∀ᵐ x∂P,x.1∈planeCont) (hLaw : P.map Prod.fst=Q.map Prod.fst)
    {H : Type} [MeasurableSpace H] {A : PlaneRay→H} (hA : Measurable A)
    {g : H→PlaneRay} (hg : Measurable g)
    (hReadP : ∀ᵐ x∂P,g (A x.1)=x.1)
    (hReadQ : ∀ᵐ x∂Q,g (A x.1)=x.1)
    {K L : Kernel H PlaneField} [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : Given P (A∘Prod.fst) Prod.snd K) (hL : Given Q (A∘Prod.fst) Prod.snd L)
    (φ : PlaneTest) (hEq : ∀ᵐ x∂P,(K (A x.1)).map (fun g=>g φ)=(L (A x.1)).map (fun g=>g φ))
    (S : Set PlaneRay) (hS : MeasurableSet S) :
    ∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂P=∫ x in Prod.fst ⁻¹' S,cis (x.2 φ)∂Q := by
  let f (v : PlaneField) := cis (v φ)
  have hf : Measurable f := N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ)
  have hb (v : PlaneField) : ‖f v‖≤1 := (norm_cis _).le
  let k (z : H) := ∫ y,f y∂K z
  let l (z : H) := ∫ y,f y∂L z
  have hk : Measurable k := hf.stronglyMeasurable.integral_kernel.measurable
  have hl : Measurable l := hf.stronglyMeasurable.integral_kernel.measurable
  have hCE₁ := condExp_readSigma_given_ae hK hf hb
  have hCE₂ := condExp_readSigma_given_ae hL hf hb
  have hKL : ∀ᵐ x∂P,k (A x.1)=l (A x.1) := by
    filter_upwards [hEq] with x hx
    change (∫ y,cis (y φ)∂K (A x.1))=∫ y,cis (y φ)∂L (A x.1)
    rw [←integral_map (measurable_distOn_apply φ).aemeasurable N21_2.continuous_cis.aestronglyMeasurable,
      ←integral_map (measurable_distOn_apply φ).aemeasurable N21_2.continuous_cis.aestronglyMeasurable,hx]
  let U : Set (PlaneRay×PlaneField) := (A∘Prod.fst) ⁻¹' (g ⁻¹' S)
  have hUm : MeasurableSet U := (hA.comp measurable_fst) (hg hS)
  have hUp : MeasurableSet[readSigma P (A∘Prod.fst)] U :=
    MeasurableSpace.measurableSet_generateFrom ⟨hUm,U,⟨g ⁻¹' S,hg hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hUq : MeasurableSet[readSigma Q (A∘Prod.fst)] U :=
    MeasurableSpace.measurableSet_generateFrom ⟨hUm,U,⟨g ⁻¹' S,hg hS,rfl⟩,ae_of_all _ fun _=>Iff.rfl⟩
  have hEp : U=ᵐ[P] Prod.fst ⁻¹' S := hReadP.mono fun x hx=>by change (g (A x.1)∈S)=(x.1∈S);rw [hx]
  have hEq' : U=ᵐ[Q] Prod.fst ⁻¹' S := hReadQ.mono fun x hx=>by change (g (A x.1)∈S)=(x.1∈S);rw [hx]
  have hi {R : Measure (PlaneRay×PlaneField)} [IsProbabilityMeasure R] : Integrable (f∘Prod.snd) R :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun x=>hb x.2)
  have hAmap : P.map (A∘Prod.fst)=Q.map (A∘Prod.fst) := by
    rw [←Measure.map_map hA measurable_fst,←Measure.map_map hA measurable_fst,hLaw]
  calc
    _=∫ x in U,(f∘Prod.snd) x∂P := setIntegral_congr_set hEp.symm
    _=∫ x in U,P[f∘Prod.snd|readSigma P (A∘Prod.fst)] x∂P :=
      (setIntegral_condExp (readSigma_le _ _) hi hUp).symm
    _=∫ x in U,l (A x.1)∂P := integral_congr_ae (ae_restrict_of_ae (hCE₁.trans hKL))
    _=∫ z in g ⁻¹' S,l z∂(P.map (A∘Prod.fst)) :=
      (setIntegral_map (hg hS) hl.aestronglyMeasurable (hA.comp measurable_fst).aemeasurable).symm
    _=∫ z in g ⁻¹' S,l z∂(Q.map (A∘Prod.fst)) := by rw [hAmap]
    _=∫ x in U,l (A x.1)∂Q :=
      setIntegral_map (hg hS) hl.aestronglyMeasurable (hA.comp measurable_fst).aemeasurable
    _=∫ x in U,Q[f∘Prod.snd|readSigma Q (A∘Prod.fst)] x∂Q :=
      integral_congr_ae (ae_restrict_of_ae hCE₂.symm)
    _=∫ x in U,(f∘Prod.snd) x∂Q := setIntegral_condExp (readSigma_le _ _) hi hUq
    _=_ := setIntegral_congr_set hEq'

end IGBlueprint.Lib.N22_1
