import IGBlueprint.Lib.N24_3JointHullRead
import IGBlueprint.Lib.N25_5BankChartInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (NonemptyCompacts)
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N21_3 N23_1 N24_5Ray
attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- Joint Borel evaluation of the normalized reciprocal chart, with
its capacity allowed to vary with the compact hull. -/
theorem exists_joint_hullChart :
    ∃ F : NonemptyCompacts ℂ× ℂ→ℂ,Measurable F ∧
      ∀ K∈ExteriorHull,∀ z∈D,F (K,z)=recipChart (hullChart K) z := by
  let f (x : NonemptyCompacts ℂ× ℂ) := recipChart (hullChart x.1) x.2
  have hseq (x : NonemptyCompacts ℂ × ℂ) (hx : x∈ExteriorHull×ˢD)
      (L : ℕ→ NonemptyCompacts ℂ× ℂ) (hL : ∀ n,L n∈ExteriorHull×ˢD)
      (hlim : Tendsto L atTop (𝓝 x)) : Tendsto (fun n=>f (L n)) atTop (𝓝 (f x)) := by
    have h1 := continuous_fst.continuousAt.tendsto.comp hlim
    have h2 := continuous_snd.continuousAt.tendsto.comp hlim
    have h := tendstoLocallyUniformlyOn_recipChart
      (fun n=>reciprocal_hullChart (hL n).1) (reciprocal_hullChart hx.1)
      (fun n=>(hL n).1.1) hx.1.1 x.1.isCompact (hConv_of_tendsto h1)
    exact h.tendsto_comp ((differentiableOn_recipChart (reciprocal_hullChart hx.1) hx.1.1).continuousOn _ hx.2)
      hx.2 (tendsto_nhdsWithin_iff.2 ⟨h2,Eventually.of_forall fun n=>(hL n).2⟩)
  obtain ⟨F,hFm,hFe⟩ := exists_measurable_eqOn hseq
  exact ⟨F,hFm,fun K hK z hz=>hFe (K,z) ⟨hK,hz⟩⟩

/-- Pointwise version of the compact chart code, valid on every
parameter for which the jointly Borel read is continuous on the compact. -/
theorem exists_pointwise_compact_code {Ω : Type} [MeasurableSpace Ω]
    {F : Ω× ℂ→ℂ} (hF : Measurable F) {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C : Ω→ C(K,ℂ),Measurable C ∧
      ∀ ω,ContinuousOn (fun z=>F (ω,z)) K→∀ z : K,C ω z=F (ω,z) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  letI : Nonempty K := hne.to_subtype
  let q := TopologicalSpace.denseSeq K
  let E (f : C(K,ℂ)) (n : ℕ) := f (q n)
  have hE : Measurable E := measurable_pi_iff.2 fun n=>ContinuousMap.measurable_eval (q n)
  have hi : Function.Injective E := by
    intro f g hfg
    apply ContinuousMap.ext
    intro z
    exact (closure_minimal (show range q⊆{z|f z=g z} from by
      rintro _ ⟨n,rfl⟩;exact congrFun hfg n) (isClosed_eq f.continuous g.continuous))
      (TopologicalSpace.denseRange_denseSeq K z)
  let e := hE.measurableEmbedding hi
  let C (ω : Ω) := e.invFun (fun n=>F (ω,q n))
  have hc : Measurable (fun ω n=>F (ω,q n)) :=
    measurable_pi_iff.2 fun n=>hF.comp (measurable_id.prodMk measurable_const)
  refine ⟨C,e.measurable_invFun.comp hc,?_⟩
  intro ω hω z
  let G : C(K,ℂ) := ⟨fun z=>F (ω,z),continuousOn_iff_continuous_restrict.1 hω⟩
  have hEq : C ω=G := e.leftInverse_invFun G
  exact congrArg (fun g : C(K,ℂ)=>g z) hEq

/-- A single joint Borel inverse on a fixed nonempty compact subset
of every parameter's injective continuous chart. -/
theorem pointwise_compact_inverse {Ω : Type} [MeasurableSpace Ω]
    {F : Ω× ℂ→ℂ} (hF : Measurable F) {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ A : Set (Ω× ℂ),MeasurableSet A ∧ ∃ I : Ω× ℂ→ℂ,Measurable I ∧
      ∀ ω,ContinuousOn (fun z=>F (ω,z)) K→ InjOn (fun z=>F (ω,z)) K→
        (∀ z,(ω,z)∈A↔z∈(fun z=>F (ω,z)) '' K) ∧
        ∀ z∈K,I (ω,F (ω,z))=z := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  letI : Nonempty K := hne.to_subtype
  obtain ⟨C,hC,hCe⟩ := exists_pointwise_compact_code hF hK hne
  obtain ⟨J,hJ,hJe⟩ := N4_6CompactInverse.exists_measurable_compact_inverse (X:=K) (Y:=ℂ)
  let P (x : Ω× ℂ) := (C x.1,x.2)
  have hP : Measurable P := (hC.comp measurable_fst).prodMk measurable_snd
  refine ⟨{x|x.2∈range (C x.1)},hP N25_5BankChartInverse.isClosed_mem_range.measurableSet,
    fun x=>(J (P x):ℂ),measurable_subtype_coe.comp (hJ.comp hP),?_⟩
  intro ω hc hi
  have hCinj : Function.Injective (C ω) := by
    intro z w h
    apply Subtype.ext
    exact hi z.2 w.2 (by simpa only [hCe ω hc] using h)
  constructor
  · intro z
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,w.2,(hCe ω hc w).symm.trans hw⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,hw⟩,hCe ω hc ⟨w,hw⟩⟩
  · intro z hz
    change (J (C ω,F (ω,z)):ℂ)=z
    rw [←hCe ω hc ⟨z,hz⟩,hJe (C ω) hCinj ⟨z,hz⟩]

end IGBlueprint.Lib.N24_3
