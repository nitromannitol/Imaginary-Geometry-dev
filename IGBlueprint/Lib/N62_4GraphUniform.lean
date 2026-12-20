import IGBlueprint.Lib.N2_3Graph
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N4_6Receiving
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_1Stage
import LQGMetric.Field.StandardBorelRange

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N62_4
open N4_1 N5_2L

/-- Identity reference launch with the actual word and no angle shift. -/
def identityLaunch (w : Word) : Launch := ⟨w,id,fun _=>0⟩

theorem identityLaunch_matches_self (N : Nest) (k : ℝ) (w : Word) :
    (identityLaunch w).matchesOn N k (identityLaunch w) := by
  intro x hx
  exact ⟨Iff.rfl,⟨0,tendsto_const_nhds,tendsto_const_nhds⟩,fun _=>rfl⟩

theorem identityLaunch_segment {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    (identityLaunch w).segment N c=c.through N.inner.edge.trace := by
  have he := (launch_segment_map_spec hN (launch_valid_id hN hw) h0 hc).2
  change ((identityLaunch w).segment N c).map id=c.through (id '' N.inner.edge.trace) at he
  simpa only [N1_1.map_id,image_id] using he

/-- A single jointly Borel reference graph, indexed by the ready word,
works in each fixed nest and every matching coordinate. The graph comes
from the Borel joint kernel, and the local joint-law equivalence transfers
its identity to any matched launch. -/
theorem exists_uniform_reference_graph {k : ℝ} (hk : 0<k) (h41 : N4_6.Launch41 k)
    {N : Nest} (hN : N.valid) :
    ∃ G : Word × Fld N.middle.inside → Curve, Measurable G ∧
      ∀ w : Word, w.ready → ∀ B : Launch, B.valid N → (identityLaunch w).matchesOn N k B →
      ∀ᵐ z ∂paired k B.word, G (w,B.localField N k z.2)=B.segment N z.1 := by
  obtain ⟨L,hLm,hL⟩ := N2_3KK.exists_coupled_kernel
  let μ : Word → Measure (Stage × HField) := fun w=>coupled k w
  have hK : ProbKernelOn {w : Word | w.ready} μ := by
    refine ⟨⟨fun w=>L (k,w),hLm.comp (measurable_const.prodMk measurable_id),?_⟩,?_⟩
    · intro w hw
      exact hL k w hk hw.1
    · intro w hw
      exact N2_3KK.isProbabilityMeasure_coupled hk hw.1
  let F (w : Word) (x : Stage × HField) := (identityLaunch Word.bare).localField N k x.2
  let T (w : Word) (x : Stage × HField) := (Curve.ofRaw (PathMeasurable.raw x.1)).through N.inner.edge.trace
  have hmF : Measurable (Function.uncurry F) :=
    (measurable_localField hN (launch_valid_id hN N4_6.ready_bare) k).comp measurable_snd.snd
  have hmT : Measurable (Function.uncurry T) :=
    (N2_9.measurable_through (isCompact_trace N.inner.edge).isClosed).comp
      (PathMeasurable.measurable_path'.comp measurable_snd.fst)
  obtain ⟨G,hG,hGa⟩ := N2_3Graph.exists_uniform_graph hK hmF hmT
  refine ⟨G,hG,?_⟩
  intro w hw B hB hmatch
  let A := identityLaunch w
  have hA : A.valid N := launch_valid_id hN hw
  obtain ⟨_,I,hIm,hI,-⟩ := h41 N A A hN hA hA (identityLaunch_matches_self N k w)
  have hrec : Recovers (μ w) (F w) (T w) := by
    refine ⟨(hmF.comp (measurable_prodMk_left (x := w))).aemeasurable,I,hIm,?_⟩
    have hM : MeasurableSet {p : Curve × HField | I (A.localField N k p.2)=p.1.through N.inner.edge.trace} :=
      measurableSet_eq_fun (hIm.comp ((measurable_localField hN hA k).comp measurable_snd))
        ((N2_9.measurable_through (isCompact_trace N.inner.edge).isClosed).comp measurable_fst)
    have he : ∀ᵐ p ∂paired k w,p∈{p : Curve × HField | I (A.localField N k p.2)=p.1.through N.inner.edge.trace} := by
      filter_upwards [hI.1,ae_paired_geom hk hw.1] with p hp hg
      exact hp.trans (identityLaunch_segment hN hw hg.1 hg.2)
    unfold paired at he
    have he' := (ae_map_iff (aemeasurable_pathPair hk hw.1) hM).1 he
    filter_upwards [he',ae_good2 hk hw.1] with x hx hg
    change I (A.localField N k x.2)=x.1.path.through N.inner.edge.trace at hx
    change I (A.localField N k x.2)=(Curve.ofRaw (PathMeasurable.raw x.1)).through N.inner.edge.trace
    rwa [PathMeasurable.path_eq_raw hg.1] at hx
  have hAGraw := hGa w hw hrec
  have hAG : ∀ᵐ p ∂paired k w,G (w,A.localField N k p.2)=p.1.through N.inner.edge.trace := by
    have hM : MeasurableSet {p : Curve × HField | G (w,A.localField N k p.2)=p.1.through N.inner.edge.trace} :=
      measurableSet_eq_fun (hG.comp (measurable_const.prodMk ((measurable_localField hN hA k).comp measurable_snd)))
        ((N2_9.measurable_through (isCompact_trace N.inner.edge).isClosed).comp measurable_fst)
    unfold paired
    apply (ae_map_iff (aemeasurable_pathPair hk hw.1) hM).2
    filter_upwards [hAGraw,ae_good2 hk hw.1] with x hx hg
    change G (w,A.localField N k x.2)=x.1.path.through N.inner.edge.trace
    rw [PathMeasurable.path_eq_raw hg.1]
    exact hx
  let E : Set (Curve × Fld N.middle.inside) := {p | G (w,p.2)=p.1}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (hG.comp (measurable_const.prodMk measurable_snd)) measurable_fst
  have hmeas (D : Launch) (hD : D.valid N) : AEMeasurable
      (fun z : Curve × HField => (D.segment N z.1,D.localField N k z.2)) (paired k D.word) :=
    ((aemeasurable_segment_curve hk hN hD).comp_measurable measurable_fst).prodMk
      ((measurable_localField hN hD k).comp measurable_snd).aemeasurable
  have ha : ∀ᵐ p ∂A.experiment N k,p∈E := by
    apply (ae_map_iff (hmeas A hA) hE).2
    filter_upwards [hAG,ae_paired_geom hk hw.1] with p hp hg
    exact hp.trans (identityLaunch_segment hN hw hg.1 hg.2).symm
  exact (ae_map_iff (hmeas B hB) hE).1 ((h41 N A B hN hA hB hmatch).1.2.ae_le ha)

end IGBlueprint.Lib.N62_4
