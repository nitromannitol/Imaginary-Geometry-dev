import IGBlueprint.Lib.N4_1StoppedRecordRead
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_1StoppedThrough

/-! The observed physical directed record determines the finite
original capacity horizon and frozen continuous Loewner driver. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut

theorem exists_launch_record_read {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧ (∀ c, Continuous (R c).2) ∧
      ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 →
        0<T → (T:ℝ≥0∞)≤a.life →
        (∀ t<T, pt (a.η t)∉A.embed '' N.inner.edge.trace) →
        ((T:ℝ≥0∞)=a.life ∨ pt (a.η T)∈A.embed '' N.inner.edge.trace) →
        R (A.segment N a.path)=((T:ℝ≥0∞),fun t => a.W (min T t)) := by
  obtain ⟨R,hRm,hRc,hR⟩ := exists_stopped_record_read
  refine ⟨R ∘ launchRecordMap N A,hRm.comp (measurable_launchRecordMap hA),fun c => hRc _,?_⟩
  intro a T hg hW hw0 hT hTl hbefore hterminal
  have h0 : a.path.start=pt 0 := by simpa [realPt] using N4_3Start.path_start hg
  have hc : a.path.trace⊆closure half := by
    have h := (good2_of_generated hg (0 : HField)).2.2
    rwa [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)] at h
  have hmap := launchRecordMap_segment hN hA h0 hc
  let c := (stopSt (stopF a.η T) T).path
  have he : a.path.through (A.embed '' N.inner.edge.trace)=c := by
    rcases hterminal with ht|ht
    · have hl : a.life≠⊤ := ht.symm ▸ ENNReal.coe_ne_top
      have h := path_stopSt_life hg hl
      rw [← ht,ENNReal.toNNReal_coe] at h
      rw [← h]
      exact stopped_through_eq (N4_3Start.eta_continuous hg) hT hbefore
    · rw [← through_stopSt hg ht hbefore le_rfl]
      exact stopped_through_eq (N4_3Start.eta_continuous hg) hT hbefore
  change R (launchRecordMap N A (A.segment N a.path))=_
  rw [hmap,he]
  exact hR a T hg hW hw0 hTl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_launch_record_read
