import IGBlueprint.Lib.N27_5GateFieldRead
import IGBlueprint.Lib.N4_6RandomEdge
import IGBlueprint.Lib.N4_1Seg
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Joint Borel stopped-curve reads of varying deterministic
launch charts. This preserves the actual path in the reference
completion even when its chart is selected from the observed
past. The inverse is constructed on the original compact cap. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
open IGBlueprint.Lib.CurveRepMeasurable

namespace IGBlueprint.Lib.N27_5MovingSegment
open N17_2Chart

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Membership of a varying query in the image of a fixed
compact chart is jointly Borel. -/
theorem measurable_compact_image {Ω : Type} [MeasurableSpace Ω]
    {K : Set Sph} (hK : IsCompact K) {f : Ω→SphereMap}
    (hf : ∀ x,ContinuousOn (f x) K)
    (hm : ∀ z∈K,Measurable fun x=>f x z) :
    MeasurableSet {p : Ω×Sph | p.2∈f p.1 '' K} := by
  by_cases hn : K.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.1 hn]
  letI : Nonempty K := hn.to_subtype
  obtain ⟨d,hd⟩ := exists_dense_seq K
  have hcl (x : Ω) : closure (range fun n=>f x (d n))=f x '' K := by
    refine Subset.antisymm (closure_minimal ?_ (hK.image_of_continuousOn (hf x)).isClosed) ?_
    · rintro _ ⟨n,rfl⟩
      exact ⟨d n,(d n).2,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have h := (continuousOn_iff_continuous_restrict.1 (hf x)).continuousAt
        (x:=(⟨z,hz⟩:K))
      have he := mem_closure_image h (hd ⟨z,hz⟩)
      rw [←range_comp] at he
      exact he
  have he : {p : Ω×Sph | p.2∈f p.1 '' K}=
      ⋂ k : ℕ,⋃ n : ℕ,{p : Ω×Sph | dist p.2 (f p.1 (d n))<1/((k:ℝ)+1)} := by
    ext p
    simp only [mem_setOf_eq,mem_iInter,mem_iUnion,←hcl,Metric.mem_closure_iff]
    constructor
    · intro hp k
      obtain ⟨_,⟨n,rfl⟩,hn⟩ := hp (1/((k:ℝ)+1)) (by positivity)
      exact ⟨n,hn⟩
    · intro hp ε hε
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨n,hn⟩ := hp k
      exact ⟨_,mem_range_self n,hn.trans hk⟩
  rw [he]
  exact MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun n=>
    measurableSet_lt (measurable_snd.dist ((hm (d n) (d n).2).comp measurable_fst)) measurable_const

/-- A jointly Borel inverse on a compact injective chart. It
agrees on the actual image with the frozen InverseOn. -/
theorem measurable_compact_inverse {Ω : Type} [MeasurableSpace Ω]
    {K : Set Sph} (hK : IsCompact K) {f : Ω→SphereMap}
    (hf : ∀ x,ContinuousOn (f x) K) (hi : ∀ x,InjOn (f x) K)
    (hm : ∀ z∈K,Measurable fun x=>f x z) :
    ∃ G : Ω→Sph→Sph,Measurable (fun p : Ω×Sph=>G p.1 p.2) ∧
      ∀ x,LeftInvOn (G x) (f x) K := by
  let G (x : Ω) := Function.invFunOn (f x) K
  refine ⟨G,?_,fun x=>(hi x).leftInvOn_invFunOn⟩
  refine measurable_of_isClosed fun C hC=>?_
  let d : Sph := Function.invFunOn (fun z : Sph=>z) ∅ pole
  have hI := measurable_compact_image hK hf hm
  have hIC := measurable_compact_image (hK.inter_right hC)
    (fun x=>(hf x).mono inter_subset_left) (fun z hz=>hm z hz.1)
  have he : (fun p : Ω×Sph=>G p.1 p.2)⁻¹' C=
      {p : Ω×Sph | p.2∈f p.1 '' (K∩C)} ∪
      ({p : Ω×Sph | p.2∈f p.1 '' K}ᶜ ∩ {p : Ω×Sph | d∈C}) := by
    ext p
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_setOf_eq]
    by_cases hp : p.2∈f p.1 '' K
    · rw [or_iff_left (fun h=>h.1 hp)]
      constructor
      · intro h
        exact ⟨_,⟨Function.invFunOn_mem hp,h⟩,Function.invFunOn_eq hp⟩
      · rintro ⟨z,⟨hz,hzc⟩,he⟩
        rw [←he,(hi p.1).leftInvOn_invFunOn hz]
        exact hzc
    · have hDef : G p.1 p.2=d := by
        unfold G d Function.invFunOn
        simp [show ¬∃ a∈K,f p.1 a=p.2 from hp]
      rw [hDef]
      exact ⟨fun h=>Or.inr ⟨hp,h⟩,fun h=>h.elim
        (fun h=>(hp (image_mono inter_subset_left h)).elim) And.right⟩
  rw [he]
  exact hIC.union (hI.compl.inter (MeasurableSet.const _))

/-- For every valid moving launch one Borel segment reader extends
to the ambient curve space and agrees on all geometrically valid
input curves, including curves crossing the varying edge. -/
theorem exists_segment_reader {Ω : Type} [MeasurableSpace Ω] {N : Nest}
    (hN : N.valid) (A : Ω→Launch) (hA : ∀ y,(A y).valid N)
    (hEmb : ∀ w : Sph,Measurable fun y=>(A y).embed w) :
    ∃ R : Ω×Curve→Curve,Measurable R ∧
      ∀ y c,c.start=pt 0→c.trace⊆closure half→R (y,c)=(A y).segment N c := by
  let K := closure (onSphere N.outer.inside)
  let E := closure (onSphere N.inner.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hE : IsCompact E := isClosed_closure.isCompact
  have hEK : E⊆K := N4_1.closure_inner_subset hN
  have hCont (y : Ω) : ContinuousOn (A y).embed K := (hA y).2.2.1
  have hInj (y : Ω) : InjOn (A y).embed K := (hA y).2.2.2.1
  obtain ⟨I,hI,hInv⟩ := measurable_compact_inverse hK hCont hInj (fun w _=>hEmb w)
  have hEdge : N.inner.edge.trace⊆K := by
    apply Subset.trans _ hEK
    apply Subset.trans _ frontier_subset_closure
    rw [N4_1.frontier_of_valid hN.1]
    exact subset_union_left
  let edge (y : Ω) : RawCurve := ⟨fun u=>(A y).embed (N.inner.edge.rep u),
    (hCont y).comp_continuous N.inner.edge.rep.continuous
      (fun u=>hEdge (rep_mem_trace _ u))⟩
  have hEdgeM : Measurable edge := ContinuousMap.measurable_iff_eval.2 fun u=>hEmb _
  have hEdgeEq (y : Ω) : range (edge y)=(A y).embed '' N.inner.edge.trace := by
    rw [N7_1C.trace_eq_range,←range_comp]
    rfl
  let S (p : Ω×Curve) := p.2.through (range (edge p.1))
  have hS : Measurable S := N4_6RandomEdge.measurable_through_edge.comp
    (measurable_snd.prodMk (hEdgeM.comp measurable_fst))
  let Good := {p : Ω×Curve | p.2.start=pt 0 ∧ p.2.trace⊆closure half}
  have hTrace (p : Good) : (S p.1).trace⊆(A p.1.1).embed '' E := by
    change (p.1.2.through (range (edge p.1.1))).trace⊆_
    rw [hEdgeEq]
    exact N4_1.segment_trace_subset hN (hA p.1.1) p.2.1 p.2.2
  let inv (y : Ω) := InverseOn (A y).embed K
  have hIeq (y : Ω) {z : Sph} (hz : z∈(A y).embed '' E) : inv y z=I y z := by
    obtain ⟨w,hw,rfl⟩ := hz
    change InverseOn (A y).embed K ((A y).embed w)=I y ((A y).embed w)
    rw [hInv y (hEK hw)]
    exact hInj y (Classical.epsilon_spec (show ∃ v∈K,(A y).embed v=(A y).embed w from
      ⟨w,hEK hw,rfl⟩)).1 (hEK hw) (Classical.epsilon_spec (show ∃ v∈K,
      (A y).embed v=(A y).embed w from ⟨w,hEK hw,rfl⟩)).2
  have hIcont (y : Ω) : ContinuousOn (inv y) ((A y).embed '' E) :=
    N4_1.continuousOn_inverseOn hN (hA y)
  let raw (p : Good) : RawCurve := ⟨fun u=>inv p.1.1 ((S p.1).rep u),
    (hIcont p.1.1).comp_continuous (S p.1).rep.continuous
      (fun u=>hTrace p (rep_mem_trace _ u))⟩
  have hRaw : Measurable raw := by
    refine ContinuousMap.measurable_iff_eval.2 fun u=>?_
    have he : (fun p : Good=>raw p u)=fun p=>I p.1.1 ((S p.1).rep u) :=
      funext fun p=>hIeq _ (hTrace p (rep_mem_trace _ u))
    rw [he]
    exact hI.comp ((measurable_fst.comp measurable_subtype_coe).prodMk
      ((ContinuousMap.measurable_eval u).comp (measurable_rep.comp (hS.comp measurable_subtype_coe))))
  let R₀ := Curve.ofRaw∘raw
  have hR₀ : Measurable R₀ := CurveBorel.continuous_ofRaw.measurable.comp hRaw
  obtain ⟨R,hR,hEq⟩ := hR₀.exists_eq_measurable_comp (f:=(Subtype.val : Good→Ω×Curve))
  refine ⟨R,hR,?_⟩
  intro y c h0 hc
  let p : Good := ⟨(y,c),h0,hc⟩
  have he := congrFun hEq p
  change Curve.ofRaw (raw p)=R (y,c) at he
  rw [←he]
  unfold Launch.segment
  have hMap := N17_2Chart.map_eq (hE.image_of_continuousOn ((hCont y).mono hEK))
    (hTrace p) (hIcont y)
  change (c.through (range (edge y))).map (inv y)=Curve.ofRaw (raw p) at hMap
  rw [hEdgeEq] at hMap
  exact hMap.symm

end IGBlueprint.Lib.N27_5MovingSegment

#print axioms IGBlueprint.Lib.N27_5MovingSegment.measurable_compact_inverse
#print axioms IGBlueprint.Lib.N27_5MovingSegment.exists_segment_reader
