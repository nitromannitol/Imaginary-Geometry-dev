import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N4_6ClosedHit

/-! The stopped curve at a moving compact edge is a Borel observation. This
permits the exit cap to be selected conditionally on the receiving geometry. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N4_6RandomEdge

open IGBlueprint IGBlueprint.Lib.N37_3 IGBlueprint.Lib.CurveRepMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Two raw curves have a common point before a given clock time on the first
curve on a closed event, by compactness of the two clock intervals. -/
theorem isClosed_meets_edge (a : ℝ) :
    IsClosed {p : RawCurve × RawCurve | ∃ u : unitInterval, (u : ℝ) ≤ a ∧ ∃ v : unitInterval, p.1 u = p.2 v} := by
  have hC : IsClosed {q : (RawCurve × RawCurve) × (unitInterval × unitInterval) |
      (q.2.1 : ℝ) ≤ a ∧ q.1.1 q.2.1 = q.1.2 q.2.2} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd.fst) continuous_const).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
        (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
  have h := isClosedMap_fst_of_compactSpace _ hC
  convert h using 1
  ext p
  simp only [mem_setOf_eq,mem_image,Prod.exists,exists_and_right,exists_eq_right]
  tauto

/-- The first hit of a varying compact curve range is jointly measurable. -/
theorem measurable_firstTime_edge : Measurable fun p : Curve × RawCurve => p.1.firstTime (range p.2) := by
  refine measurable_of_Iic fun a => ?_
  have he : (fun p : Curve × RawCurve => p.1.firstTime (range p.2)) ⁻¹' Iic a =
      {p | 1 ≤ a} ∪ (fun p : Curve × RawCurve => (p.1.rep,p.2)) ⁻¹'
        {p : RawCurve × RawCurve | ∃ u : unitInterval, (u : ℝ) ≤ a ∧ ∃ v : unitInterval, p.1 u = p.2 v} := by
    ext p
    rw [mem_preimage,mem_Iic,firstTime_le_iff (isCompact_range p.2.continuous).isClosed]
    simp only [mem_union,mem_setOf_eq,mem_preimage,mem_range]
    constructor
    · rintro (h | ⟨u,hu,v,hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u,hu,v,hv.symm⟩
    · rintro (h | ⟨u,hu,v,hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u,hu,v,hv.symm⟩
  rw [he]
  exact (MeasurableSet.const _).union (((measurable_rep.comp measurable_fst).prodMk measurable_snd)
    (isClosed_meets_edge a).measurableSet)

/-- A curve stopped at a moving compact edge is a Borel function of both
curves. -/
theorem measurable_through_edge : Measurable fun p : Curve × RawCurve => p.1.through (range p.2) := by
  have he : (fun p : Curve × RawCurve => p.1.through (range p.2)) =
      (Curve.ofRaw ∘ cutRaw) ∘ (fun p : Curve × RawCurve => (p.1.rep,p.1.firstTime (range p.2))) :=
    funext fun p => through_eq p.1 (range p.2)
  rw [he]
  exact (CurveBorel.continuous_ofRaw.comp continuous_cutRaw).measurable.comp
    ((measurable_rep.comp measurable_fst).prodMk measurable_firstTime_edge)

end IGBlueprint.Lib.N4_6RandomEdge
