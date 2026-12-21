import IGBlueprint.Lib.N4_1ReferenceOriginalRead
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.PathMeasurable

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
#print axioms IGBlueprint.Lib.N4_1.reference_cut_trace
#print axioms IGBlueprint.Lib.N4_1.reference_cut_support
