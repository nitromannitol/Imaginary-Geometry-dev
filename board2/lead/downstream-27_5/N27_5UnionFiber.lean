import IGBlueprint.Lib.N27_5UnionCode
import IGBlueprint.Lib.N27_5UnionGaussian
import IGBlueprint.Lib.N21_2AeDescendPred
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Disintegrate the actual two-opening survey by its coded absolute
records and literal union mean. The source code permits pathwise
facts, including arbitrary geometric predicates, to be retained in
the same conditional experiment. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5UnionFiber
open N27_5UnionCode N27_5UnionGaussian N21_2 N22_1

/-- A source with a standard Borel code and a measurable decoder
admits a single conditional kernel on the original samples. -/
theorem coded_disintegration {Ω C Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Ω→C) (D : C→Ω) (hE : Measurable E) (hD : Measurable D)
    (hDE : D∘E=ᵐ[P] id) (R : Ω→Y) (hR : Measurable R) :
    let K := (condDistrib E R P).map D
    P.map (fun x=>(R x,x))=(P.map R) ⊗ₘ K := by
  intro K
  rw [show (P.map R) ⊗ₘ K=((P.map R) ⊗ₘ condDistrib E R P).map (Prod.map id D) from
    (Measure.compProd_map hD).symm,compProd_map_condDistrib hR.aemeasurable hE.aemeasurable,
    Measure.map_map (measurable_id.prodMap hD) (hR.prodMk hE)]
  apply Measure.map_congr
  filter_upwards [hDE] with x hx
  exact Prod.ext rfl hx

/-- Full source assertions survive this same joint disintegration.
A measurable full-measure carrier can always be used for arbitrary
assertions. -/
theorem ae_fiber_of_coded {Ω Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace Y] [MeasurableEq Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {R : Ω→Y} (hR : Measurable R) (K : Kernel Y Ω) [IsMarkovKernel K]
    (hLaw : P.map (fun x=>(R x,x))=(P.map R) ⊗ₘ K)
    {Good : Y→Ω→Prop} (hGood : ∀ᵐ x∂P,Good (R x) x) :
    ∀ᵐ y∂P.map R,∀ᵐ x∂K y,R x=y ∧ Good y x := by
  let A := (toMeasurable P {x | ¬ Good (R x) x})ᶜ
  have hA : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have hFull : ∀ᵐ x∂P,x∈A := by
    rw [ae_iff,show {x | x∉A}=toMeasurable P {x | ¬ Good (R x) x} from by ext x;simp [A],
      measure_toMeasurable]
    exact ae_iff.1 hGood
  let B : Set (Y×Ω) := {z | R z.2=z.1 ∧ z.2∈A}
  have hB : MeasurableSet B := (measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst).inter
    (measurable_snd hA)
  have h' : ∀ᵐ z∂(P.map R) ⊗ₘ K,z∈B := by
    rw [←hLaw]
    exact (ae_map_iff (hR.prodMk measurable_id).aemeasurable hB).2
      (hFull.mono fun _ hx=>⟨rfl,hx⟩)
  filter_upwards [(Measure.ae_compProd_iff hB).1 h'] with y hy
  filter_upwards [hy] with x hx
  refine ⟨hx.1,?_⟩
  rw [←hx.1]
  by_contra hn
  exact hx.2 (subset_toMeasurable P _ hn)

/-- With the full coded report and its actual union mean, the
conditional distribution on the surviving open set is the genuine
GFF in every almost-sure eligible fiber. The code and kernel are
retained for all other pathwise observations in that fiber. -/
theorem union_conditional_law {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] {P : Measure Ω} [IsProbabilityMeasure P]
    (E : Ω→C) (D : C→Ω) (hE : Measurable E) (hD : Measurable D)
    (hDE : D∘E=ᵐ[P] id)
    {n : ℕ} [NeZero n] {b : Background} (hAbs : b.gauge=.absolute)
    (hU : ZBAdmissible b.U) {h : Ω→Fld b.U} (hh : Measurable h)
    {Z : Ω→Reports n} {B : Ω→Window} {M : Ω→Fld b.U}
    (hZ : Recovers P Z B) (hC : ∀ᵐ x∂P,decode (encode (Z x))=Z x)
    (hSub : ∀ᵐ x∂P,B x≤b.U) (hMean : GermMean b P h Z B M) :
    ∃ (R : Ω→RecordCode n×Fld b.U) (L : RecordCode n×Fld b.U→Window)
      (K : Kernel (RecordCode n×Fld b.U) Ω),∃ _ : IsMarkovKernel K,
      Measurable R ∧ Measurable L ∧
      (∀ᵐ x∂P,R x=(encode (Z x),M x) ∧ L (R x)=B x) ∧
      P.map (fun x=>(R x,x))=(P.map R) ⊗ₘ K ∧
      ∀ᵐ y∂P.map R,L y≤b.U ∧
        ∃ m : ℂ→ℝ,Harmonic (points (L y)) m ∧ Represents y.2 (points (L y)) m ∧
          (K y).map (restrictDist (L y)∘h)=gffLaw (L y) m := by
  let T (x : Ω) := (encode (Z x),M x)
  have hT : AEMeasurable T P := (measurable_encode.comp_aemeasurable hZ.1).prodMk hMean.1.2.1
  let R := hT.mk T
  have hR : Measurable R := hT.measurable_mk
  obtain ⟨_,L₀,hL₀,hLB⟩ := hZ
  let L (y : RecordCode n×Fld b.U) := L₀ (decode y.1)
  have hL : Measurable L := hL₀.comp (measurable_decode.comp measurable_fst)
  have hEq : ∀ᵐ x∂P,R x=T x ∧ L (R x)=B x := by
    filter_upwards [hT.ae_eq_mk,hLB,hC] with x hx hy hz
    change T x=R x at hx
    refine ⟨hx.symm,?_⟩
    change L₀ (decode (R x).1)=B x
    rwa [←hx,show (T x).1=encode (Z x) from rfl,hz]
  have hSigma : readSigma P R=readSigma P (fun x=>(Z x,b.gauge.pin (M x))) := by
    rw [←N21_1Pair.disk_readSigma_congr hT.ae_eq_mk]
    simpa [T,hAbs,Gauge.pin] using readSigma_code_mean hC
  have hS : SplitMean b P (readSigma P R) h B M := hSigma.symm ▸ hMean.2
  have hGreen := absolute_split_green (N21_3.readSigma_le P R) hAbs hh.aemeasurable hS
  let K₀ := condDistrib E R P
  let K := K₀.map D
  haveI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hD
  have hLaw := coded_disintegration E D hE hD hDE R hR
  have hGiven : Given P R id K := given_of_compProd_ae hR.aemeasurable aemeasurable_id K hLaw
  have hKField : ∀ᵐ x∂P,(K (R x)).map h=condDistrib h R P (R x) := by
    have hJoint : P.map (fun x=>(R x,h x))=(P.map R) ⊗ₘ K.map h := by
      rw [←Measure.compProd_map hh,←hLaw,Measure.map_map (measurable_id.prodMap hh) (hR.prodMk measurable_id)]
      rfl
    have hK := given_of_compProd_ae hR.aemeasurable hh.aemeasurable (K.map h) hJoint
    exact given_kernel_unique hK (given_condDistrib hR.aemeasurable hh.aemeasurable)
  have hFull := greenGiven_condDistrib_full hU hh.aemeasurable hR
    (hSub.mono fun x hx=>⟨(B x).isOpen,hx⟩) hGreen
  let Good (y : RecordCode n×Fld b.U) : Prop :=
    L y≤b.U ∧ ∃ m : ℂ→ℝ,Harmonic (points (L y)) m ∧ Represents y.2 (points (L y)) m ∧
      (K y).map (restrictDist (L y)∘h)=gffLaw (L y) m
  have hGood : ∀ᵐ x∂P,Good (R x) := by
    filter_upwards [hSub,hEq,hS.2.2.2.1,hFull,hKField] with x hx hE hH hF hK
    obtain ⟨m,hm,hRep⟩ := hH
    obtain ⟨ν,hν,hZ,hνeq⟩ := hF
    letI := hν
    have hWin : win (points (B x))=B x := TopologicalSpace.Opens.ext (B x).isOpen.interior_eq
    rw [hWin] at hZ
    have he := restricted_ambient_gff hU hx hZ hm hRep
    have hMap : (K (R x)).map (restrictDist (B x)∘h)=gffLaw (B x) m := by
      rw [←Measure.map_map (measurable_restrictDist _) hh,hK,hνeq]
      exact he
    change L (R x)≤b.U ∧ ∃ m,_
    rw [hE.2,show (R x).2=M x from congrArg Prod.snd hE.1]
    exact ⟨hx,m,hm,hRep,hMap⟩
  have hGoodY : ∀ᵐ y∂P.map R,Good y := by
    have hDP : (P.map E).map D=P := by
      rw [Measure.map_map hD hE,Measure.map_congr hDE,Measure.map_id]
    haveI : IsProbabilityMeasure (P.map E) := inferInstance
    have hGood' : ∀ᵐ c∂P.map E,Good (R (D c)) :=
      ae_of_ae_map hD.aemeasurable (hDP.symm ▸ hGood)
    have h := ae_map_pred_standard (hR.comp hD) hGood'
    rw [←Measure.map_map hR hD,hDP] at h
    exact h
  exact ⟨R,L,K,inferInstance,hR,hL,hEq,hLaw,hGoodY⟩

end IGBlueprint.Lib.N27_5UnionFiber

#print axioms IGBlueprint.Lib.N27_5UnionFiber.coded_disintegration
#print axioms IGBlueprint.Lib.N27_5UnionFiber.ae_fiber_of_coded
#print axioms IGBlueprint.Lib.N27_5UnionFiber.union_conditional_law
