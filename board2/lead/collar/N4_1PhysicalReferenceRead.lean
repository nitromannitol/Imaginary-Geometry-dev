import IGBlueprint.Lib.N4_1ReferenceObservation
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N37_3MC

/-! The common physical observation and the normalized reference
record are related by a compact chart and its Borel inverse reading. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

def targetPhysicalChart (A : Launch) (x : ℝ) (φ : ℂ → ℂ) (p : Sph) : Sph :=
  pt (targetInitialChart (A.wall x) φ (value (A.embed p)))

theorem target_physical_chart {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    let K := closure (onSphere N.inner.inside)
    let F := targetPhysicalChart A x φ
    let f := targetInitialChart (A.wall x) φ
    ContinuousOn F K ∧ InjOn F K ∧
      F '' K=pt '' (f '' launchClosedCap N A) ∧
      F '' N.inner.edge.trace=pt '' (f '' launchCapEdge N A) := by
  intro K F f
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hd,hi,hH,hR⟩ := targetInitialChart_local ha hlr hra hE hφ hclear
  have hsub : launchClosedCap N A⊆targetChartDomain (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside))∩Hbar :=
    fun z hz => ⟨hCU hz,hCH hz⟩
  have hfc : ContinuousOn f (launchClosedCap N A) := fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt
  have hfi : InjOn f (launchClosedCap N A) := hi.mono hsub
  have hp (z : Sph) (hz : z∈K) : A.embed z=pt (value (A.embed z)) :=
    embed_eq_pt_value hA (closure_inner_subset hN hz)
  have hmap : MapsTo (value ∘ A.embed) K (launchClosedCap N A) := by
    intro p hp'
    have h : pt (value (A.embed p))∈pt '' launchClosedCap N A := by
      rw [launchClosedCap_pt hN hA,← hp p hp']
      exact ⟨p,hp',rfl⟩
    exact OnePoint.coe_injective.mem_set_image.1 h
  have hval : ContinuousOn value (A.embed '' K) := by
    rintro _ ⟨p,hp',rfl⟩
    rw [hp p hp']
    exact (N1_1.continuousAt_value _).continuousWithinAt
  have hvc : ContinuousOn (value ∘ A.embed) K :=
    hval.comp (hA.2.2.1.mono (closure_inner_subset hN)) (mapsTo_image _ _)
  refine ⟨OnePoint.continuous_coe.comp_continuousOn (hfc.comp hvc hmap),?_,?_,?_⟩
  · intro p hp' q hq' he
    apply hA.2.2.2.1 (closure_inner_subset hN hp') (closure_inner_subset hN hq')
    rw [hp p hp',hp q hq']
    exact congrArg pt (hfi (hmap hp') (hmap hq') (OnePoint.coe_injective he))
  · have he : value '' (A.embed '' K)=launchClosedCap N A := by
      rw [← launchClosedCap_pt hN hA]
      exact (show value '' (pt '' launchClosedCap N A)=launchClosedCap N A by
        rw [image_image]
        change id '' launchClosedCap N A=launchClosedCap N A
        exact Set.image_id _)
    change (pt ∘ f ∘ value ∘ A.embed) '' K=_
    rw [Set.image_comp,Set.image_comp,Set.image_comp,he]
  · change (pt ∘ f ∘ value ∘ A.embed) '' N.inner.edge.trace=_
    rw [Set.image_comp,Set.image_comp,Set.image_comp]
    rfl

def compactCurveRead (K : Set Sph) (f : Sph → Sph) (c : Curve) : Curve := by
  classical
  exact if c.trace⊆K then c.map f else c

theorem measurable_compactCurveRead {K : Set Sph} (hK : IsCompact K) {f : Sph → Sph}
    (hf : ContinuousOn f K) : Measurable (compactCurveRead K f) := by
  classical
  convert (N17_2Chart.continuousOn_map hK hf).measurable_piecewise continuous_id.continuousOn
    (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet using 1
  ext c
  simp [compactCurveRead,Set.piecewise]

def referenceRecord (N : Nest) (F : Sph → Sph) (c : Curve) : Curve :=
  compactCurveRead (F '' closure (onSphere N.inner.inside))
    (Function.invFunOn F (closure (onSphere N.inner.inside))) (c.through (F '' N.inner.edge.trace))

theorem measurable_referenceRecord {N : Nest} (hN : N.valid) {F : Sph → Sph}
    (hc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hi : InjOn F (closure (onSphere N.inner.inside))) :
    Measurable (referenceRecord N F) := by
  have hJ : N.inner.edge.trace⊆closure (onSphere N.inner.inside) :=
    fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hK : IsCompact (closure (onSphere N.inner.inside)) := isClosed_closure.isCompact
  have hF := hK.image_of_continuousOn hc
  have hE := (isCompact_trace N.inner.edge).image_of_continuousOn (hc.mono hJ)
  exact (measurable_compactCurveRead hF (LiftedFuture.continuousOn_invFunOn hK hc hi)).comp
    (N37_3.measurable_through hE.isClosed)

theorem referenceRecord_exact {N : Nest} {F : Sph → Sph}
    (hc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hi : InjOn F (closure (onSphere N.inner.inside)))
    {c d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    (he : c.through (F '' N.inner.edge.trace)=d.map F) :
    referenceRecord N F c=d := by
  classical
  let K := closure (onSphere N.inner.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hF := hK.image_of_continuousOn hc
  let g := Function.invFunOn F K
  have hg := LiftedFuture.continuousOn_invFunOn hK hc hi
  have htr : (d.map F).trace⊆F '' K := N17_2Comp.trace_map_subset hK hd hc (mapsTo_image _ _) hF.isClosed
  rw [referenceRecord,he,compactCurveRead,if_pos htr]
  change (d.map F).map g=d
  have hEq : EqOn (g ∘ F) id K := fun z hz => hi.leftInvOn_invFunOn hz
  rw [N17_2Chart.map_map hK hF hd hc (mapsTo_image _ _) hg,
    N17_2Chart.map_congr hd hEq,N1_1.map_id]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_physical_chart
#print axioms IGBlueprint.Lib.N4_1.measurable_referenceRecord
#print axioms IGBlueprint.Lib.N4_1.referenceRecord_exact
