import IGBlueprint.Lib.N42_1KernelMap
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N21_2GivenCondDistrib

/-! Exact conditional scalar laws for the active-only observation in a
fixed prior history fiber. The physical scalar is an affine read of the
same active field, and its Gaussian law transfers along that map. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N42_1ActiveTransfer

open N21_2 N2_2Integrand N42_1KernelMap InteractingSLE.LocalSets

/-- The exact standard Borel conditional kernel of a half-plane field
with the frozen GreenGiven character has the specified scalar Gaussian
law, including arbitrary ambient tests. -/
theorem scalar_of_greenGiven {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → R} {F M : Ω → HField}
    (hZ : Measurable Z) (hF : AEMeasurable F P) {O : Ω → Set ℂ}
    (hO : ∀ᵐ ω ∂P, IsOpen (O ω) ∧ O ω⊆H)
    (h : GreenGiven P (readSigma P Z) F M O) (φ : HTest) :
    ∀ᵐ ω ∂P, (condDistrib F Z P (Z ω)).map (fun g=>g φ)=
      gaussianReal (M ω φ) (greenCov (O ω) φ φ).toNNReal := by
  have hQ (q : ℚ) : ∀ᵐ ω ∂P,
      (∫ g,cis ((q:ℝ)*g φ)∂condDistrib F Z P (Z ω))=
      charGaussian ((q:ℝ)*M ω φ) (greenCov (O ω) ((q:ℝ) • φ : HTest) ((q:ℝ) • φ : HTest)) := by
    let f (g : HField) := cis (g ((q:ℝ) • φ))
    have hf : Measurable f := continuous_cis.measurable.comp (measurable_distOn_apply _)
    have he := (condExp_readSigma_condDistrib hZ hF hf (fun _=>(norm_cis _).le)).symm.trans (h.2.2 ((q:ℝ) • φ))
    filter_upwards [he] with ω hω
    simpa only [f,map_smul,smul_eq_mul,Function.comp_apply] using hω
  filter_upwards [ae_all_iff.2 hQ,hO] with ω hω ho
  apply gaussian_of_rational_chars (measurable_distOn_apply φ) _ _
    (zeroGFFTestCov_self_nonneg ho.1 ho.2 φ)
  intro q
  rw [hω q,greenCov_eq_inner ho.1 ho.2,map_smul,real_inner_smul_left,real_inner_smul_right,
    ←greenCov_eq_inner ho.1 ho.2]
  congr 1
  ring

/-- The conditional law of a measurable active map under a refined
observation agrees with its conditional law in the active marginal. -/
theorem condDistrib_map_active {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] {T : HField → HField}
    (hT : Measurable T) {Z : HField → R} (hZ : Measurable Z) :
    ∀ᵐ g ∂P, (condDistrib id (Z∘T) P (Z (T g))).map T =
      condDistrib id Z (P.map T) (Z (T g)) := by
  letI : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  let Y := Z∘T
  have hY : Measurable Y := hZ.comp hT
  let K := condDistrib id Y P
  let L := condDistrib id Z (P.map T)
  let K' := K.map T
  letI : IsMarkovKernel K' := Kernel.IsMarkovKernel.map K hT
  have hK : Given P Y id K := given_condDistrib hY.aemeasurable measurable_id.aemeasurable
  have hK' : Given P Y T K' := by
    apply given_map_parameter hK (hT.comp measurable_snd)
    exact ae_of_all _ fun r => (Kernel.map_apply _ hT _).symm
  have hL : Given P Y T L := by
    apply given_of_compProd_ae hY.aemeasurable hT.aemeasurable L
    have he := (compProd_map_condDistrib (μ:=P.map T) hZ.aemeasurable measurable_id.aemeasurable).symm
    rw [Measure.map_map (hZ.prodMk measurable_id) hT,Measure.map_map hZ hT] at he
    exact he
  have he := given_kernel_unique hK' hL
  filter_upwards [he] with g hg
  simpa only [K',Kernel.map_apply _ hT,Y,K,L,Function.comp_apply] using hg

/-- A test of the physical ambient field that is an affine read of the
active field has the corresponding conditional Gaussian law after
observing the latter. The additive chart correction is retained. -/
theorem physical_scalar {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] {T : HField → HField}
    (hT : Measurable T) {Z : HField → R} (hZ : Measurable Z)
    {φ ψ : HTest} {c : ℝ} (hEq : ∀ g : HField, T g ψ=g φ+c)
    {M : HField → HField} {V : HField → Set ℂ}
    (hV : ∀ᵐ h ∂P.map T, IsOpen (V h) ∧ V h⊆H)
    (hGreen : GreenGiven (P.map T) (readSigma (P.map T) Z) id M V) :
    ∀ᵐ g ∂P, (condDistrib id (Z∘T) P (Z (T g))).map (fun f=>f φ)=
      gaussianReal (M (T g) ψ-c) (greenCov (V (T g)) ψ ψ).toNNReal := by
  letI : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hS := scalar_of_greenGiven hZ measurable_id.aemeasurable hV hGreen ψ
  filter_upwards [condDistrib_map_active hT hZ,ae_of_ae_map hT.aemeasurable hS] with g hg hs
  let K := condDistrib id (Z∘T) P (Z (T g))
  have he : (fun f : HField=>f φ) = (fun x : ℝ=>x-c) ∘ (fun f : HField=>f ψ) ∘ T := by
    funext f
    simp only [Function.comp_apply,hEq,add_sub_cancel_right]
  change K.map (fun f=>f φ)=_
  rw [he,← Measure.map_map (by fun_prop : Measurable fun x : ℝ=>x-c) ((measurable_distOn_apply ψ).comp hT),
    ← Measure.map_map (measurable_distOn_apply ψ) hT]
  change ((K.map T).map (fun f=>f ψ)).map (fun x=>x-c)=_
  rw [hg,hs,gaussianReal_map_sub_const]

/-- A scalar conditional Gaussian law gives the canonical conditional
mean and characteristic of the very same centered physical test. -/
theorem centered_char_of_scalar {R : Type} [MeasurableSpace R]
    {P : Measure HField} [IsProbabilityMeasure P] {Z : HField → R} (hZ : Measurable Z)
    (φ : HTest) (c : ℝ) {m v : HField → ℝ}
    (hφ : Integrable (fun f : HField=>f φ-c) P) (hv : ∀ᵐ g ∂P,0≤v g)
    (h : ∀ᵐ g ∂P, (condDistrib id Z P (Z g)).map (fun f=>f φ)=gaussianReal (m g) (v g).toNNReal) :
    P[fun f=>cis (f φ-c)|observed Z] =ᵐ[P] fun g=>
      charGaussian (P[fun f=>f φ-c|observed Z] g) (v g) := by
  let X (f : HField) := f φ-c
  have hXm : Measurable X := (measurable_distOn_apply φ).sub_const _
  have hXi : Integrable X P := hφ
  have hCm : Measurable (cis∘X) := continuous_cis.measurable.comp hXm
  have hCi : Integrable (cis∘X) P := (integrable_const (1:ℝ)).mono' hCm.aestronglyMeasurable
    (ae_of_all _ fun _=>(norm_cis _).le)
  have hM := condExp_ae_eq_integral_condDistrib hZ measurable_id.aemeasurable hXm.stronglyMeasurable hXi
  have hC := condExp_ae_eq_integral_condDistrib hZ measurable_id.aemeasurable hCm.stronglyMeasurable hCi
  filter_upwards [hM,hC,h,hv] with g hm hc hg hvg
  let K := condDistrib id Z P (Z g)
  have hXlaw : K.map X=gaussianReal (m g-c) (v g).toNNReal := by
    change K.map ((fun x : ℝ=>x-c) ∘ fun f : HField=>f φ)=_
    rw [← Measure.map_map (by fun_prop : Measurable fun x : ℝ=>x-c) (measurable_distOn_apply φ),hg,
      gaussianReal_map_sub_const]
  have hm' : ∫ f,X f∂K=m g-c := by
    change (∫ f,id (X f)∂K)=_
    rw [←integral_map hXm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable,hXlaw]
    change (∫ y : ℝ, y ∂gaussianReal (m g-c) (v g).toNNReal) = _
    exact integral_id_gaussianReal
  have hc' : ∫ f,cis (X f)∂K=charGaussian (m g-c) (v g) := by
    have he := charFun_gaussianReal (μ:=m g-c) (v:=(v g).toNNReal) 1
    rw [←hXlaw,charFun_apply_real,integral_map hXm.aemeasurable (by fun_prop)] at he
    rw [Complex.ofReal_one,one_mul,one_pow,mul_one,Real.coe_toNNReal _ hvg] at he
    simpa only [cis,charGaussian,mul_comm Complex.I,one_mul] using he
  change P[cis∘X|observed Z] g=charGaussian (P[X|observed Z] g) (v g)
  change P[cis∘X|observed Z] g = (∫ f,cis (X f)∂K) at hc
  change P[X|observed Z] g = (∫ f,X f∂K) at hm
  rw [hc,hm,hc',hm']

end IGBlueprint.Lib.N42_1ActiveTransfer

#print axioms IGBlueprint.Lib.N42_1ActiveTransfer.scalar_of_greenGiven
#print axioms IGBlueprint.Lib.N42_1ActiveTransfer.condDistrib_map_active
#print axioms IGBlueprint.Lib.N42_1ActiveTransfer.physical_scalar
#print axioms IGBlueprint.Lib.N42_1ActiveTransfer.centered_char_of_scalar
