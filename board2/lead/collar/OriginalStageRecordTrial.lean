import IGBlueprint.Lib.N4_1LaunchRecordRead
import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.LiftedFuture

/-! The original physical cap observation is exactly the actual
stopped generated stage. The physical record map is injective
on curves in its compact chart domain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1Cut PathMeasurable N4_5ZF

theorem actual_launch_record_stage {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) {T : ℝ≥0}
    (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hbefore : ∀ t<T, pt (a.η t)∉A.embed '' N.inner.edge.trace)
    (hterminal : (T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈A.embed '' N.inner.edge.trace) :
    let b := actualStoppedStage a T
    b.generated ∧ b.path=launchRecordMap N A (A.segment N a.path) ∧
      b.path.trace⊆pt '' launchClosedCap N A ∧
      ∀ t∈Icc 0 T, a.η t∈launchClosedCap N A := by
  intro b
  have h0 : a.path.start=pt 0 := by simpa [realPt] using N4_3Start.path_start hg
  have hc := trace_path_subset hg
  have hmap := launchRecordMap_segment hN hA h0 hc
  have hcut : a.path.through (A.embed '' N.inner.edge.trace)=(stopSt (stopF a.η T) T).path := by
    rcases hterminal with ht|ht
    · have hl : a.life≠⊤ := ht.symm ▸ ENNReal.coe_ne_top
      have h := path_stopSt_life hg hl
      rw [← ht,ENNReal.toNNReal_coe] at h
      rw [← h]
      exact stopped_through_eq (N4_3Start.eta_continuous hg) hT hbefore
    · rw [← through_stopSt hg ht hbefore le_rfl]
      exact stopped_through_eq (N4_3Start.eta_continuous hg) hT hbefore
  have hpath : b.path=(stopSt (stopF a.η T) T).path := path_congr rfl rfl
  have he : b.path=launchRecordMap N A (A.segment N a.path) := by rw [hmap,hcut,hpath]
  have hgen := generated_actualStoppedStage hg hW hTl
  have htrace : b.path.trace⊆pt '' launchClosedCap N A := by
    rw [hpath,←hcut,launchClosedCap_pt hN hA]
    exact segment_trace_subset hN hA h0 hc
  refine ⟨hgen,he,htrace,?_⟩
  intro t ht
  have hmem : pt (b.η t)∈b.path.trace := by
    rw [path_eq_raw (good_of_generated hgen),N4_7Dim.trace_ofRaw]
    exact ⟨par t,raw_par hgen t⟩
  change pt (a.η (min T t))∈b.path.trace at hmem
  rw [min_eq_right ht.2] at hmem
  exact OnePoint.coe_injective.mem_set_image.1 (htrace hmem)

theorem launchRecordMap_injOn {N : Nest} {A : Launch} (hA : A.valid N) :
    InjOn (launchRecordMap N A) {d | d.trace⊆closure (onSphere N.outer.inside)} := by
  classical
  intro c hc d hd he
  change c.trace⊆closure (onSphere N.outer.inside) at hc
  change d.trace⊆closure (onSphere N.outer.inside) at hd
  rw [launchRecordMap,if_pos hc,launchRecordMap,if_pos hd] at he
  let K := closure (onSphere N.outer.inside)
  let f := A.embed
  let g := Function.invFunOn f K
  have hK : IsCompact K := isClosed_closure.isCompact
  have hf : ContinuousOn f K := hA.2.2.1
  have hi : InjOn f K := hA.2.2.2.1
  have hFK := hK.image_of_continuousOn hf
  have hg := LiftedFuture.continuousOn_invFunOn hK hf hi
  have hEq : EqOn (g ∘ f) id K := fun z hz => hi.leftInvOn_invFunOn hz
  have hc' := congrArg (fun d : Curve => d.map g) he
  change (c.map f).map g=(d.map f).map g at hc'
  rw [N17_2Chart.map_map hK hFK hc hf (mapsTo_image _ _) hg,
    N17_2Chart.map_map hK hFK hd hf (mapsTo_image _ _) hg,
    N17_2Chart.map_congr hc hEq,N17_2Chart.map_congr hd hEq,N1_1.map_id,N1_1.map_id] at hc'
  exact hc'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_launch_record_stage
#print axioms IGBlueprint.Lib.N4_1.launchRecordMap_injOn
