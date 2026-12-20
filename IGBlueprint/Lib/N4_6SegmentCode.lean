import IGBlueprint.Lib.N4_6InverseCurveCode
/-! Borel inverse observations for a compact receiving chart and its first
edge. The two observations compose to the frozen launch segment. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N4_6SegmentCode

open IGBlueprint IGBlueprint.Lib.N4_6CompactInverse IGBlueprint.Lib.N4_6ChartCode
open IGBlueprint.Lib.N4_6RandomMap IGBlueprint.Lib.N4_6RandomEdge
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The edge is a continuous raw curve after applying a continuous compact
chart. -/
def edgeImage {K : Set Sph} (e : Curve) (he : e.trace ⊆ K) (f : C(K,Sph)) : RawCurve :=
  ⟨fun u => f ⟨e.rep u,he (IGBlueprint.Lib.N17_2Chart.rep_mem_trace e u)⟩,
    f.continuous.comp (e.rep.continuous.subtype_mk _)⟩

theorem measurable_edgeImage {K : Set Sph} (e : Curve) (he : e.trace ⊆ K) :
    Measurable (edgeImage e he) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro u
  let q : K := ⟨e.rep u,he (IGBlueprint.Lib.N17_2Chart.rep_mem_trace e u)⟩
  change Measurable (fun f : C(K,Sph) => f q)
  exact ContinuousMap.measurable_eval q

theorem edgeImage_range {K : Set Sph} {f : C(K,Sph)} {e : Curve} {F : SphereMap}
    (he : ∀ z : K, f z = F z) (hEdge : e.trace ⊆ K) :
    range (edgeImage e hEdge f) = F '' e.trace := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨e.rep u,IGBlueprint.Lib.N17_2Chart.rep_mem_trace _ _,
      (he ⟨e.rep u,hEdge (IGBlueprint.Lib.N17_2Chart.rep_mem_trace e u)⟩).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu⟩ := IGBlueprint.Lib.N4_1.trace_eq_range e ▸ hw
    exact ⟨u,(he ⟨e.rep u,hEdge (IGBlueprint.Lib.N17_2Chart.rep_mem_trace e u)⟩).trans (congrArg F hu)⟩

/-- Borel first-edge stopping with a continuous chart code. -/
def edgeStop {K : Set Sph} (e : Curve) (he : e.trace ⊆ K)
    (p : C(K,Sph) × Curve) : Curve := p.2.through (range (edgeImage e he p.1))

theorem measurable_edgeStop {K : Set Sph} (e : Curve) (he : e.trace ⊆ K) :
    Measurable (edgeStop e he) := by
  have hEdgeCode : Measurable (fun p : C(K,Sph) × Curve => edgeImage e he p.1) :=
    (measurable_edgeImage e he).comp measurable_fst
  have hPair : Measurable (fun p : C(K,Sph) × Curve => (p.2,edgeImage e he p.1)) :=
    measurable_snd.prodMk hEdgeCode
  have h : Measurable ((fun q : Curve × RawCurve => q.1.through (range q.2)) ∘
      (fun p : C(K,Sph) × Curve => (p.2,edgeImage e he p.1))) :=
    measurable_through_edge.comp hPair
  exact h

/-- The total Borel inverse curve observation after hitting the compact edge
image, exact whenever the stopped arc stays in the chart image. -/
theorem exists_edge_inverse_code {K : Set Sph} (hK : IsCompact K) (a : K)
    {e : Curve} (hEdge : e.trace ⊆ K) :
    ∃ S : C(K,Sph) × Curve → Curve, Measurable S ∧
      ∀ (f : C(K,Sph)) (F : SphereMap), ContinuousOn F K → InjOn F K →
        (∀ z : K, f z = F z) → ∀ c : Curve,
        (c.through (F '' e.trace)).trace ⊆ F '' K →
        S (f,c) = (c.through (F '' e.trace)).map (InverseOn F K) := by
  obtain ⟨S,hSm,hS⟩ := exists_inverse_curve_code (K := K) hK a
  let stop := edgeStop e hEdge
  have hStop : Measurable stop := measurable_edgeStop e hEdge
  have hInput : Measurable (fun p : C(K,Sph) × Curve => (p.1,stop p)) := measurable_fst.prodMk hStop
  refine ⟨fun p => S (p.1,stop p),hSm.comp hInput,?_⟩
  intro f F hFc hFi he c hc
  have hh : range (edgeImage e hEdge f) = F '' e.trace := edgeImage_range he hEdge
  have hstop : stop (f,c) = c.through (F '' e.trace) := by simp [stop,edgeStop,hh]
  change S (f,stop (f,c)) = _
  rw [hstop]
  exact hS f F hFc hFi he _ hc

/-- In a valid launch, the stopped arc automatically stays in the image of
the closed outer cap. -/
theorem exists_segment_code {N : Nest} (hN : N.valid) :
    let K := closure (onSphere N.outer.inside)
    ∃ S : C(K,Sph) × Curve → Curve, Measurable S ∧
      ∀ (f : C(K,Sph)) (A : Launch), A.valid N → (∀ z : K, f z = A.embed z) →
        ∀ c, c.start = pt 0 → c.trace ⊆ closure half → S (f,c) = A.segment N c := by
  let K := closure (onSphere N.outer.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have h0 : pt 0 ∈ K := realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  let a : K := ⟨pt 0,h0⟩
  have hEdge : N.inner.edge.trace ⊆ K := by
    refine Subset.trans ?_ (closure_inner_subset hN)
    refine Subset.trans ?_ frontier_subset_closure
    rw [frontier_of_valid hN.1]
    exact subset_union_left
  obtain ⟨S,hSm,hS⟩ := exists_edge_inverse_code hK a hEdge
  refine ⟨S,hSm,?_⟩
  intro f A hA he c hc htrace
  have htr : (c.through (A.embed '' N.inner.edge.trace)).trace ⊆ A.embed '' K :=
    (segment_trace_subset hN hA hc htrace).trans (image_mono (closure_inner_subset hN))
  exact hS f A.embed hA.2.2.1 hA.2.2.2.1 he c htr

end IGBlueprint.Lib.N4_6SegmentCode
