import IGBlueprint.Lib.N4_1PhysicalReferenceRead
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N6_1Curve
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N4_1ReferenceOriginalRead
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N4_1CommonTargetWords
import IGBlueprint.Lib.N4_1CommonBuffer

set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE

/-- A continuous injective sphere map preserves the directed cut at a closed set. -/
theorem through_map_injective {g : Sph → Sph} (hg : Continuous g) (hi : Function.Injective g)
    {E : Set Sph} (hE : IsClosed E) (c : Curve) :
    (c.map g).through (g '' E)=(c.through E).map g := by
  let τ := N6_1C.tau c E
  let p := c.rep
  let q := N17_2Chart.comp g p hg.continuousOn (fun _ => mem_univ _)
  have hp : ∀ u : unitInterval, u<τ → p u∉E := fun u hu => N6_1C.rep_not_mem_of_lt c E hu
  have he : p τ∈E ∨ τ=1 := by
    by_cases hex : ∃ u : unitInterval, c.rep u∈E
    · obtain ⟨u,hu,hm⟩ := N6_1C.exists_first hE c hex
      have h : u=τ := Subtype.ext hu
      exact Or.inl (h ▸ hm)
    · exact Or.inr (Subtype.ext (N6_1C.firstTime_eq_one (not_exists.1 hex)))
  have hq : ∀ u : unitInterval, u<τ → q u∉g '' E := fun u hu h =>
    hp u hu (hi.mem_set_image.1 h)
  have hqe : q τ∈g '' E ∨ τ=1 := he.imp (fun h => ⟨p τ,h,rfl⟩) id
  have hmap := N17_2Chart.map_eq (K:=univ) isCompact_univ (subset_univ c.trace) hg.continuousOn
  rw [hmap,N6_1.through_ofRaw q hq hqe,N6_1C.through_eq,N17_2Chart.map_ofRaw (K:=univ) isCompact_univ
    (fun _ => mem_univ _) hg.continuousOn]
  rfl

/-- The compact inverse reading is invariant when a globally injective
coordinate map is applied to the reference record inside the cap. -/
theorem referenceRecord_map_injective {N : Nest} (hN : N.valid) {F G g : Sph → Sph}
    (hFc : ContinuousOn F (closure (onSphere N.inner.inside)))
    (hFi : InjOn F (closure (onSphere N.inner.inside)))
    (hGc : ContinuousOn G (closure (onSphere N.inner.inside)))
    (hGi : InjOn G (closure (onSphere N.inner.inside)))
    (hg : Continuous g) (hi : Function.Injective g)
    (hGE : EqOn G (g ∘ F) (closure (onSphere N.inner.inside)))
    {c : Curve} (hc : (c.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside)) :
    referenceRecord N G (c.map g)=referenceRecord N F c := by
  classical
  let K := closure (onSphere N.inner.inside)
  let d := c.through (F '' N.inner.edge.trace)
  have hK : IsCompact K := isClosed_closure.isCompact
  have hJ : N.inner.edge.trace⊆K := fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hFK : IsCompact (F '' K) := hK.image_of_continuousOn hFc
  have hGK : IsCompact (G '' K) := hK.image_of_continuousOn hGc
  have hFE : IsClosed (F '' N.inner.edge.trace) := ((isCompact_trace N.inner.edge).image_of_continuousOn (hFc.mono hJ)).isClosed
  have hIm : G '' K=g '' (F '' K) := by rw [← image_comp]; exact hGE.image_eq
  have hEdge : G '' N.inner.edge.trace=g '' (F '' N.inner.edge.trace) := by rw [←image_comp]; exact (hGE.mono hJ).image_eq
  have hCut : (c.map g).through (G '' N.inner.edge.trace)=d.map g := by rw [hEdge,through_map_injective hg hi hFE]
  have hMaps : MapsTo g (F '' K) (G '' K) := hIm.symm ▸ mapsTo_image _ _
  have htrace : (d.map g).trace⊆G '' K := N17_2Comp.trace_map_subset hFK hc hg.continuousOn hMaps hGK.isClosed
  let iF := Function.invFunOn F K
  let iG := Function.invFunOn G K
  have hiG := LiftedFuture.continuousOn_invFunOn hK hGc hGi
  have hEq : EqOn (iG ∘ g) iF (F '' K) := by
    rintro _ ⟨z,hz,rfl⟩
    change iG (g (F z))=iF (F z)
    rw [←show G z=g (F z) from hGE hz,show iG (G z)=z from hGi.leftInvOn_invFunOn hz,
      show iF (F z)=z from hFi.leftInvOn_invFunOn hz]
  rw [referenceRecord,hCut,compactCurveRead,if_pos htrace,referenceRecord,compactCurveRead,if_pos hc]
  exact (N17_2Chart.map_map hFK hGK hc hg.continuousOn hMaps hiG).trans (N17_2Chart.map_congr hc hEq)

end IGBlueprint.Lib.N4_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper N4_1Cut

theorem reference_cut_trace {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {b : Stage} (hb : b.generated) (hpos : 0<b.life) (hW : Continuous b.W) :
    let F := targetPhysicalChart A x φ
    (b.path.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside) := by
  intro F
  let f := targetInitialChart (A.wall x) φ
  let K := closure (onSphere N.inner.inside)
  obtain ⟨T,hT,hTl,hbefore,hterm,hηC⟩ := reference_image_stop hN hA hx hL hLi hRi hRx hE hφ hb hpos
  obtain ⟨hFc,hFi,hFK,hFJ⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  let b' := actualStoppedStage b T
  have hb' : b'.generated := generated_actualStoppedStage hb hW hTl
  have hb'path : b'.path=(stopSt (stopF b.η T) T).path := path_congr rfl rfl
  have hfirst : ∀ t<T, pt (b.η t)∉F '' N.inner.edge.trace := by
    intro t ht
    rw [hFJ]
    exact fun h => hbefore t ht (OnePoint.coe_injective.mem_set_image.1 h)
  have hcut : b.path.through (F '' N.inner.edge.trace)=b'.path := by
    rw [hb'path]
    rcases hterm with ht|ht
    · have hfin : b.life≠⊤ := ht.symm ▸ ENNReal.coe_ne_top
      have he := path_stopSt_life hb hfin
      rw [← ht,ENNReal.toNNReal_coe] at he
      rw [←he]
      exact stopped_through_eq (N4_3Start.eta_continuous hb) hT hfirst
    · have ht' : pt (b.η T)∈F '' N.inner.edge.trace := hFJ.symm ▸ ⟨b.η T,ht,rfl⟩
      rw [← through_stopSt hb ht' hfirst le_rfl]
      exact stopped_through_eq (N4_3Start.eta_continuous hb) hT hfirst
  let γ := fun u : ℝ => pt (b.η ((T:ℝ)*u).toNNReal)
  have hγc : Continuous γ := OnePoint.continuous_coe.comp ((N4_3Start.eta_continuous hb).comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hγT : ∀ u∈unitInterval, ((T:ℝ)*u).toNNReal∈Icc 0 T := by
    intro u hu
    exact ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg hu.2)⟩
  have hγK : MapsTo γ unitInterval (F '' K) := by
    intro u hu
    rw [hFK]
    exact ⟨_,hηC ⟨_,hγT u hu,rfl⟩,rfl⟩
  have hraw : b'.path=Curve.ofFun γ := by
    rw [finite_stage_path_raw hb' hT rfl]
    symm
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    change pt (b.η (min T ((T:ℝ)*u).toNNReal))=γ u
    rw [min_eq_right (hγT u u.2).2]
  rw [hcut,hraw,trace_ofFun_closed hγc.continuousOn]
  exact image_subset_iff.2 hγK

theorem reference_cut_support {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {q : ℝ} (hq : 0<q) {u : Word} (hu : u.ready) :
    let F := targetPhysicalChart A x φ
    ∀ᵐ c ∂chordal q u, (c.through (F '' N.inner.edge.trace)).trace⊆F '' closure (onSphere N.inner.inside) := by
  intro F
  let K := closure (onSphere N.inner.inside)
  let E := F '' N.inner.edge.trace
  have hK : IsCompact K := isClosed_closure.isCompact
  have hJ : N.inner.edge.trace⊆K := fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  have hFK : IsClosed (F '' K) := (hK.image_of_continuousOn hFc).isClosed
  have hFE : IsClosed E := ((isCompact_trace N.inner.edge).image_of_continuousOn (hFc.mono hJ)).isClosed
  have hS : MeasurableSet {c : Curve | (c.through E).trace⊆F '' K} :=
    (N17_2Chart.isClosed_traceIn hFK).measurableSet.preimage (N37_3.measurable_through hFE)
  have hm := PathMeasurable.aemeasurable_path hq hu.1
  unfold chordal
  obtain ⟨e,X,hR,hXa,hmap⟩ := N2_6.isStageLaw_stageLaw hq hu.1
  rw [←hmap] at hm
  rw [←hmap,AEMeasurable.map_map_of_aemeasurable hm hXa,ae_map_iff (hm.comp_aemeasurable hXa) hS]
  obtain ⟨_,⟨G,B,_,hEv⟩,hfg⟩ := hR
  filter_upwards [hfg,hEv.2.2.2.2] with ω hfg hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h0,_⟩ := hp
  exact reference_cut_trace hN hA hx hL hLi hRi hRx hE hφ hfg.2
    (pos_iff_ne_zero.2 fun hz => hu.2 (h0 hz)) hfg.1.1

end IGBlueprint.Lib.N4_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

/-- Scaling the initial chart multiplies every retained force coordinate
and keeps its weight. -/
theorem prefixWord_dilate {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    N61_1.wdil c (prefixWord w hL hR (fun y => g y/c))=prefixWord w hL hR g := by
  unfold N61_1.wdil prefixWord
  congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext i <;> apply Prod.ext <;> dsimp <;> try rfl <;> field_simp [hc.ne']

/-- The common physical observation of a ready chordal reference is
invariant under a positive dilation of its chart and its force word. -/
theorem reference_law_dilate {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ)
    {c : ℝ} (hc : 0<c)
    (hchart : ∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z))
    {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready) :
    (chordal q (N61_1.wdil c w)).map (referenceRecord N (targetPhysicalChart B x ψ))=
      (chordal q w).map (referenceRecord N (targetPhysicalChart A x φ)) := by
  let K := closure (onSphere N.inner.inside)
  let F := targetPhysicalChart A x φ
  let G := targetPhysicalChart B x ψ
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hB hx hL hLi hRi hRx hF hψ
  have hd := N61_1.continuous_dilation hc.ne'
  have hdi : Function.Injective (dilation c) := Function.LeftInverse.injective (congrFun (N61_1.dil_inv_comp hc.ne'))
  have hEq : EqOn G (dilation c ∘ F) K := by
    intro p hp
    have hn : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hp)
    rcases p with _ | z
    · exact (hn rfl).elim
    · have hz : z∈closure (points N.inner.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact hp
      exact congrArg pt (hchart z hz)
  have hm := (N17_2Chart.continuous_mapCurve hd).measurable
  rw [N61_1.chordal_wdil' hq hw.1 hc,Measure.map_map (measurable_referenceRecord hN hGc hGi) hm]
  apply Measure.map_congr
  filter_upwards [reference_cut_support hN hA hx hL hLi hRi hRx hE hφ hq hw] with a ha
  exact referenceRecord_map_injective hN hFc hFi hGc hGi hd hdi hEq ha

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.prefixWord_dilate
#print axioms IGBlueprint.Lib.N4_1.reference_law_dilate
