import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity
import IGBlueprint.Lib.N21_3ConditionalVariance
import IGBlueprint.Lib.N22_1StopPull
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.Lib.N21_3Char
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- For a sigma-finite observation marginal, the rectangle formulation
of a given law identifies the entire observation/field joint measure. -/
theorem given_sigmaFinite_pair {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K) :
    P.map (fun x=>(H x,F x))=P.map H ⊗ₘ K := by
  let μ := P.map H
  let Q := P.map (fun x=>(H x,F x))
  let B (i : ℕ) := (spanningSets μ i) ×ˢ (univ : Set Y)
  have hBU : ⋃ i,B i=univ := by
    ext x
    have h : x.1∈⋃ i,spanningSets μ i := by rw [iUnion_spanningSets];trivial
    obtain ⟨i,hi⟩ := mem_iUnion.1 h
    exact ⟨fun _=>trivial,fun _=>mem_iUnion.2 ⟨i,hi,mem_univ _⟩⟩
  have hf i : Q (B i)≠∞ := by
    change P.map (fun x=>(H x,F x)) (spanningSets μ i×ˢ univ)≠∞
    rw [Measure.map_apply (hH.prodMk hF) ((measurableSet_spanningSets μ i).prod MeasurableSet.univ)]
    rw [mk_preimage_prod,preimage_univ,inter_univ]
    rw [←Measure.map_apply hH (measurableSet_spanningSets μ i)]
    exact (measure_spanningSets_lt_top μ i).ne
  refine Measure.ext_of_generateFrom_of_iUnion _ B generateFrom_prod.symm isPiSystem_prod hBU ?_ hf ?_
  · intro i
    exact ⟨spanningSets μ i,measurableSet_spanningSets μ i,univ,MeasurableSet.univ,rfl⟩
  · rintro _ ⟨A,hA,B,hB,rfl⟩
    rw [Measure.map_apply (hH.prodMk hF) (hA.prod hB),Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (K.measurable_coe hB) hH]
    exact h.2.2.2.2 A B hA hB

/-- Tilting the value of a sigma-finite joint law changes the
conditional kernel by exactly the normalized tilt, while its
observation marginal acquires the conditional normalizing factor. -/
theorem given_intensity_tilt {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    [SigmaFinite (P.map H)] {K : Kernel X Y} [IsMarkovKernel K] (h : Given P H F K)
    {d : Y→ℝ≥0∞} (hd : Measurable d)
    (hN0 : ∀ x,(∫⁻ y,d y∂K x)≠0) (hNt : ∀ x,(∫⁻ y,d y∂K x)≠∞) :
    let N := fun x=>∫⁻ y,d y∂K x
    let L := K.withDensity (fun x y=>d y/N x)
    let Q := P.withDensity (d∘F)
    IsMarkovKernel L ∧ Q.map H=(P.map H).withDensity N ∧ Given Q H F L := by
  intro N L Q
  have hNm : Measurable N := hd.lintegral_kernel
  have hD : Measurable (Function.uncurry fun x y=>d y/N x) :=
    (hd.comp measurable_snd).div (hNm.comp measurable_fst)
  have hL : IsMarkovKernel L := by
    constructor
    intro x
    constructor
    change L x univ=1
    rw [show L=K.withDensity (fun x y=>d y/N x) from rfl,Kernel.withDensity_apply _ hD,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' (N x)⁻¹ d (ENNReal.inv_ne_top.2 (show N x≠0 from hN0 x))]
    exact ENNReal.mul_inv_cancel (hN0 x) (hNt x)
  letI := hL
  let R (x : Ω) := (H x,F x)
  have hR : Measurable R := hH.prodMk hF
  have hmap : Q.map R=(P.map R).withDensity (d∘Prod.snd) := by
    ext A hA
    rw [Measure.map_apply hR hA,show Q=P.withDensity (d∘F) from rfl,withDensity_apply _ (hR hA),
      withDensity_apply _ hA,setLIntegral_map hA (hd.comp measurable_snd) hR]
    rfl
  have hpair : Q.map R=(P.map H).withDensity N ⊗ₘ L := by
    rw [hmap,given_sigmaFinite_pair hH hF h]
    rw [show L=K.withDensity (fun x y=>d y/N x) from rfl,Measure.withDensity_compProd_withDensity hNm hD]
    apply withDensity_congr_ae
    exact ae_of_all _ fun z=>by
      change d z.2=N z.1*(d z.2/N z.1)
      rw [div_eq_mul_inv,←mul_assoc, mul_comm (N z.1) (d z.2),mul_assoc,
        ENNReal.mul_inv_cancel (hN0 z.1) (hNt z.1),mul_one]
  have hQmap : Q.map H=(P.map H).withDensity N := by
    rw [show Q.map H=(Q.map R).map Prod.fst from (Measure.map_map measurable_fst hR).symm,hpair]
    exact Measure.fst_compProd _ _
  refine ⟨hL,hQmap,?_⟩
  haveI : SFinite (Q.map H) := by rw [hQmap];infer_instance
  rw [←hQmap] at hpair
  refine ⟨hH.aemeasurable,hF.aemeasurable,L.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have h := congrArg (fun ν : Measure (X×Y)=>ν (A×ˢ B)) hpair
  rw [Measure.map_apply hR (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (L.measurable_coe hB) hH] at h
  exact h

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3

/-- The first two real conditional moments follow from the full
Gaussian evaluation law, for any finite probability restriction. -/
theorem given_gaussian_moments {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {Y : Ω→ℝ} (hY : MemLp Y 2 P) (K : Kernel X ℝ) [IsMarkovKernel K]
    (h : Given P H Y K) {N : Ω→ℝ} {v : Ω→ℝ≥0}
    (hG : ∀ᵐ x∂P,K (H x)=gaussianReal (N x) (v x)) :
    P[Y|readSigma P H]=ᵐ[P] N ∧
      P[fun x=>Y x^2|readSigma P H]=ᵐ[P] fun x=>N x^2+(v x:ℝ) := by
  have hK := given_kernel_unique (given_condDistrib h.1 h.2.1) h
  have hL : ∀ᵐ x∂P,condDistrib Y H P (H x)=gaussianReal (N x) (v x) :=
    by
      filter_upwards [hK,hG] with x hx hy
      exact hx.trans hy
  have hi := hY.integrable (by norm_num)
  have hs := hY.integrable_sq
  have h1 := (condExp_read_eq_observed hH hi).trans
    (condExp_ae_eq_integral_condDistrib hH h.2.1 continuous_id.stronglyMeasurable hi)
  have h2 := (condExp_read_eq_observed hH hs).trans
    (condExp_ae_eq_integral_condDistrib hH h.2.1 (continuous_id.pow 2).stronglyMeasurable hs)
  constructor
  · refine h1.trans ?_
    filter_upwards [hL] with x hx
    rw [hx]
    exact integral_id_gaussianReal
  · refine h2.trans ?_
    filter_upwards [hL] with x hx
    rw [hx]
    exact gaussian_second_moment _ _

/-- At every absolute marked stop the variance of a fixed exterior
unit-mass test is a deterministic constant minus capacity. On a
finite restriction, its mean is consequently a martingale with
capacity as its square compensator. -/
theorem center_clock_martingales {Ω X I : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Preorder I] {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓕 : Filtration I mΩ) (H : I→Ω→X) (hH : ∀ t,Measurable (H t))
    (h𝓕 : ∀ t,𝓕 t=readSigma P (H t)) {Y : Ω→ℝ} (hY : MemLp Y 2 P)
    (N T : I→Ω→ℝ) (hN : StronglyAdapted 𝓕 N) (hT : StronglyAdapted 𝓕 T)
    (C : ℝ) (hV : ∀ t,∀ᵐ x∂P,0≤C-T t x)
    (hG : ∀ t,∃ K : Kernel X ℝ,∃ _ : IsMarkovKernel K,Given P (H t) Y K ∧
      ∀ᵐ x∂P,K (H t x)=gaussianReal (N t x) (C-T t x).toNNReal) :
    Martingale N 𝓕 P ∧ Martingale (fun t x=>N t x^2-T t x) 𝓕 P := by
  have hm (t : I) : P[Y|𝓕 t]=ᵐ[P] N t ∧
      P[fun x=>Y x^2|𝓕 t]=ᵐ[P] fun x=>N t x^2+(C-T t x) := by
    obtain ⟨K,hK,hGiven,hGaussian⟩ := hG t
    letI := hK
    obtain ⟨hmean,hsq⟩ := given_gaussian_moments (hH t) hY K hGiven hGaussian
    rw [h𝓕 t]
    refine ⟨hmean,hsq.trans ?_⟩
    filter_upwards [hV t] with x hx
    rw [Real.coe_toNNReal _ hx]
  refine ⟨(martingale_condExp Y 𝓕 P).congr hN (fun t=>(hm t).1),?_⟩
  let Z := fun x=>Y x^2-C
  have hA : StronglyAdapted 𝓕 (fun t x=>N t x^2-T t x) :=
    fun t=>((hN t).pow 2).sub (hT t)
  refine (martingale_condExp Z 𝓕 P).congr hA fun t=>?_
  have hCE := condExp_sub (m:=𝓕 t) hY.integrable_sq (integrable_const (μ:=P) C)
  rw [condExp_const (𝓕.le t)] at hCE
  refine hCE.trans ?_
  filter_upwards [(hm t).2] with x hx
  change P[fun x=>Y x^2|𝓕 t] x-C=_
  rw [hx]
  ring

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 N21_1Pair

/-- The deterministic observation cut truncated at the first exit
is an absolute RecordStop on a law of stopped rays. -/
theorem exit_clock_recordStop {P : Measure PlaneRay} {V : Window}
    (hP : ∀ᵐ e∂P,e∈planeCont ∧ e.stoppedAt V) (t : ℝ) :
    RecordStop P PlaneRay.absolute (fun e=>min t (e.exitTime V)) := by
  refine ⟨aemeasurable_const.min (aemeasurable_exitTime measurable_id (hP.mono fun _ h=>h.1) V),?_⟩
  intro s
  by_cases hts : t ≤ s
  · exact ⟨univ,MeasurableSet.univ,ae_of_all _ fun e=>by simp [hts]⟩
  · refine ⟨(fun e : PlaneRay=>e.absolute s) ⁻¹' hitPast V,
      MeasurableSpace.measurableSet_comap.2 ⟨_,measurableSet_hitPast V,rfl⟩,?_⟩
    filter_upwards [hP] with e he
    change min t (e.exitTime V) ≤ s ↔ e.absolute s∈hitPast V
    rw [min_le_iff,hitPast_absolute_iff he.1 he.2.1 he.2.2.1]
    simp [hts]

/-- Read the truncated capacity from the deterministic stopped history
itself. The version is Borel on all ray codes. -/
def exitClockRead (V : Window) (t : ℝ) (e : PlaneRay) : ℝ :=
  if e∈hitPast V then (planeContinuous e).exitTime V else t

theorem measurable_exitClockRead (V : Window) (t : ℝ) : Measurable (exitClockRead V t) :=
  Measurable.ite (measurableSet_hitPast V) (measurable_exitTime_version V) measurable_const

theorem exitClockRead_absolute {e : PlaneRay} {V : Window} (hc : e∈planeCont)
    (he : e.stoppedAt V) (t : ℝ) :
    exitClockRead V t (e.absolute t)=min t (e.exitTime V) := by
  have hc' : e.absolute t∈planeCont :=
    ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),hc.1.2.comp (continuous_const.min continuous_id)⟩,
      hc.2.comp (continuous_const.min continuous_id)⟩
  unfold exitClockRead
  rw [hitPast_absolute_iff hc he.1 he.2.1]
  by_cases h : e.exitTime V ≤ t
  · rw [if_pos h,min_eq_right h,show planeContinuous (e.absolute t)=e.absolute t from if_pos hc']
    exact exitTime_absolute_of_first h he.1 he.2.1
  · rw [if_neg h,min_eq_left (le_of_not_ge h)]

theorem absolute_min_exit {e : PlaneRay} {V : Window} (he : e.stoppedAt V) (t : ℝ) :
    e.absolute (min t (e.exitTime V))=e.absolute t := by
  have he' : e.absolute (e.exitTime V)=e := he.2.2
  rw [min_comm,←absolute_absolute,he']
  
/-- The two marked records (deterministic cut on a stopped ray, or cut
at the minimum of capacity and the actual exit) generate the same
completed history field. -/
theorem exit_clock_readSigma {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→PlaneRay} {V : Window}
    (hP : ∀ᵐ x∂P,R x∈planeCont ∧ (R x).stoppedAt V) (t : ℝ) :
    readSigma P (fun x=>(min t ((R x).exitTime V),(R x).absolute (min t ((R x).exitTime V)))) =
      readSigma P (fun x=>(R x).absolute t) := by
  let A (x : Ω) := (R x).absolute t
  let B (e : PlaneRay) := (exitClockRead V t e,e)
  have hB : Measurable B := (measurable_exitClockRead V t).prodMk measurable_id
  have he : (fun x=>(min t ((R x).exitTime V),(R x).absolute (min t ((R x).exitTime V))))=ᵐ[P] B∘A := by
    filter_upwards [hP] with x hx
    exact Prod.ext (exitClockRead_absolute hx.1 hx.2 t).symm (absolute_min_exit hx.2 t)
  rw [disk_readSigma_congr he]
  refine le_antisymm (readSigma_mono _ (observed_comp_le hB)) ?_
  change readSigma P (Prod.snd ∘ (B∘A)) ≤ readSigma P (B∘A)
  exact readSigma_mono _ (observed_comp_le measurable_snd)

/-- The absolute history filtration of a stopped law, with the
completed sigma fields used by the frozen conditional prescription. -/
def absoluteExitFiltration {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω→PlaneRay) (hP : ∀ᵐ x∂P,R x∈planeCont) : Filtration ℝ mΩ where
  seq t := readSigma P (fun x=>(R x).absolute t)
  mono' := by
    intro s t hst
    let f (e : PlaneRay) := (planeContinuous e).absolute s
    have hf : Measurable f := measurable_absolute_cont measurable_planeContinuous planeContinuous_cont measurable_const
    have he : (fun x=>(R x).absolute s)=ᵐ[P] f∘fun x=>(R x).absolute t := by
      filter_upwards [hP] with x hx
      have hC : (R x).absolute t∈planeCont :=
        ⟨⟨hx.1.1.comp (continuous_const.min continuous_id),hx.1.2.comp (continuous_const.min continuous_id)⟩,
          hx.2.comp (continuous_const.min continuous_id)⟩
      change (R x).absolute s=(planeContinuous ((R x).absolute t)).absolute s
      rw [show planeContinuous ((R x).absolute t)=(R x).absolute t from if_pos hC,
        absolute_absolute,min_eq_right hst]
    change readSigma P (fun x=>(R x).absolute s) ≤ readSigma P (fun x=>(R x).absolute t)
    rw [disk_readSigma_congr he]
    exact readSigma_mono _ (observed_comp_le hf)
  le' t := readSigma_le P _

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1

/-- Resampling by a Markov kernel depending only on the retained field
observation composes its conditional kernel, also for a sigma-finite
absolute entrance intensity. -/
theorem resample_kernel_pair {Ω H X Y : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [SFinite P]
    {R : Ω→H} {F : Ω→X} (hR : Measurable R) (hF : Measurable F)
    {K : Kernel H X} [IsMarkovKernel K] (L : Kernel X Y) [IsMarkovKernel L]
    (h : P.map (fun x=>(R x,F x))=P.map R ⊗ₘ K) :
    (P ⊗ₘ L.comap F hF).map (fun x=>(R x.1,x.2))=P.map R ⊗ₘ (L ∘ₖ K) := by
  let C := P ⊗ₘ L.comap F hF
  let G (x : Ω×Y) := (R x.1,x.2)
  have hG : Measurable G := (hR.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun f hf=>?_
  change (∫⁻ z,f z∂C.map G)=(∫⁻ z,f z∂P.map R ⊗ₘ (L ∘ₖ K))
  rw [lintegral_map hf hG,show C=P ⊗ₘ L.comap F hF from rfl]
  change (∫⁻ z,(f∘G) z∂P ⊗ₘ L.comap F hF)=_
  rw [Measure.lintegral_compProd (hf.comp hG),Measure.lintegral_compProd hf]
  let g (x : H×X) := ∫⁻ y,f (x.1,y)∂L x.2
  have hg : Measurable g := by
    exact Measurable.lintegral_kernel_prod_right' (κ:=L.comap Prod.snd measurable_snd)
      (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  change (∫⁻ x,g (R x,F x)∂P)=_
  rw [←lintegral_map hg (hR.prodMk hF),h,Measure.lintegral_compProd hg]
  refine lintegral_congr fun z=>?_
  change (∫⁻ x,∫⁻ y,f (z,y)∂L x∂K z)=∫⁻ y,f (z,y)∂(L ∘ₖ K) z
  rw [Kernel.comp_apply]
  change (∫⁻ x,∫⁻ y,(f∘Prod.mk z) y∂L x∂K z)=∫⁻ y,(f∘Prod.mk z) y∂(L ∘ₘ K z)
  rw [Measure.lintegral_bind L.measurable.aemeasurable (hf.comp measurable_prodMk_left).aemeasurable]

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- If the tilted conditional measure is a scalar multiple of the
specified new probability kernel, then the tilted joint has precisely
that kernel and its observation intensity is multiplied by the scalar.
This is the measure-level substitution for the collar identity. -/
theorem given_known_tilt {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω}
    {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    {K K' : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel K']
    [SFinite (P.map H)]
    (hJoint : P.map (fun x=>(H x,F x))=P.map H ⊗ₘ K)
    {d : Y→ℝ≥0∞} (hd : Measurable d) {c : X→ℝ≥0∞} (hc : Measurable c)
    (hEq : ∀ᵐ z∂P.map H,(K z).withDensity d=c z • K' z) :
    let Q := P.withDensity (d∘F)
    Q.map H=(P.map H).withDensity c ∧ Given Q H F K' := by
  intro Q
  let R (x : Ω) := (H x,F x)
  have hR : Measurable R := hH.prodMk hF
  have hmap : Q.map R=(P.map R).withDensity (d∘Prod.snd) := by
    ext A hA
    rw [Measure.map_apply hR hA,show Q=P.withDensity (d∘F) from rfl,withDensity_apply _ (hR hA),
      withDensity_apply _ hA,setLIntegral_map hA (hd.comp measurable_snd) hR]
    rfl
  have hp : Q.map R=(P.map H).withDensity c ⊗ₘ K' := by
    rw [hmap,hJoint,Measure.withDensity_compProd hc]
    refine Measure.ext_of_lintegral _ fun f hf=>?_
    change (∫⁻ z,f z∂(P.map H ⊗ₘ K).withDensity (d∘Prod.snd))=∫⁻ z,f z∂(P.map H ⊗ₘ K').withDensity (c∘Prod.fst)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hd.comp measurable_snd) hf,
      lintegral_withDensity_eq_lintegral_mul _ (hc.comp measurable_fst) hf,
      Measure.lintegral_compProd ((hd.comp measurable_snd).mul hf),
      Measure.lintegral_compProd ((hc.comp measurable_fst).mul hf)]
    apply lintegral_congr_ae
    filter_upwards [hEq] with z hz
    change (∫⁻ y,d y*f (z,y)∂K z)=∫⁻ y,c z*f (z,y)∂K' z
    change (∫⁻ y,(d*(f∘Prod.mk z)) y∂K z)=∫⁻ y,c z*(f∘Prod.mk z) y∂K' z
    rw [←lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp measurable_prodMk_left),hz,
      lintegral_smul_measure,lintegral_const_mul _ (hf.comp measurable_prodMk_left),smul_eq_mul]
  have hQ : Q.map H=(P.map H).withDensity c := by
    rw [show Q.map H=(Q.map R).map Prod.fst from (Measure.map_map measurable_fst hR).symm,hp]
    exact Measure.fst_compProd _ _
  refine ⟨hQ,?_⟩
  haveI : SFinite (Q.map H) := by rw [hQ];infer_instance
  rw [←hQ] at hp
  refine ⟨hH.aemeasurable,hF.aemeasurable,K'.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have he := congrArg (fun ν : Measure (X×Y)=>ν (A×ˢ B)) hp
  rw [Measure.map_apply hR (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (K'.measurable_coe hB) hH] at he
  exact he

end IGBlueprint.Lib.N22_1
end
