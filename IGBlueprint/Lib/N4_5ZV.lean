import IGBlueprint.Lib.N4_5ZQ
import IGBlueprint.Lib.N4_5M

/-! Compact inclusion in a component of the complement of the trace is a measurable observation.
A connected finite union of rational closed balls detects the inclusion. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open IGBlueprint

namespace IGBlueprint.Lib.N4_5ZV

open IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5M IGBlueprint.Lib.N4_5ZQ

/-- The compact sets contained in the open complement of a chord are detected by the trace. -/
theorem measurableSet_compact_subset_offTr {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {c : Curve | K ⊆ (offTr c : Set ℂ)} := by
  by_cases hKH : K ⊆ H
  · have e : {c : Curve | K ⊆ (offTr c : Set ℂ)} =
        (fun c : Curve => c.finiteTrace) ⁻¹'
          {S : Set ℂ | Disjoint K (InteractingSLE.LocalSets.relClosureH S)} := by
      ext c
      change K ⊆ QuantumZipper.H \ c.finiteTrace ↔
        Disjoint K (InteractingSLE.LocalSets.relClosureH c.finiteTrace)
      rw [← diff_relClosureH]
      rw [Set.disjoint_left]
      exact ⟨fun h _ hz => (h hz).2, fun h _ hz => ⟨hKH hz, h hz⟩⟩
    rw [e]
    exact measurable_finiteTrace (InteractingSLE.LocalSets.measurableSet_disjoint_relClosureH hK hKH)
  · have e : {c : Curve | K ⊆ (offTr c : Set ℂ)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun c hc => hKH (hc.trans (offTr_sub c))
    rw [e]
    exact MeasurableSet.empty

/-- Compact inclusion in the component containing a fixed point is a measurable event. -/
theorem measurableSet_compact_subset_component {K : Set ℂ} (hK : IsCompact K) (x : ℂ) :
    MeasurableSet {c : Curve | K ⊆ connectedComponentIn (offTr c : Set ℂ) x} := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  have e : {c : Curve | K ⊆ connectedComponentIn (offTr c : Set ℂ) x} =
      ⋃ s : Finset (ℚ × ℚ × ℚ),
        {c : Curve | K ⊆ Kc s ∧ x ∈ Kc s ∧ IsPreconnected (Kc s) ∧ Kc s ⊆ (offTr c : Set ℂ)} := by
    ext c
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      have hx := connectedComponentIn_nonempty_iff.1 ⟨y, h hy⟩
      obtain ⟨s, hKs, hsU, hsc, hxs⟩ := exists_Kc (offTr c).isOpen.connectedComponentIn
        isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) hK h
      exact ⟨s, hKs, hxs, hsc, hsU.trans (connectedComponentIn_subset _ _)⟩
    · rintro ⟨s, hKs, hxs, hsc, hsU⟩
      exact hKs.trans (hsc.subset_connectedComponentIn hxs hsU)
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  exact ((MeasurableSet.const (K ⊆ Kc s)).inter
    ((MeasurableSet.const (x ∈ Kc s)).inter
      ((MeasurableSet.const (IsPreconnected (Kc s))).inter
        (measurableSet_compact_subset_offTr (isCompact_Kc s)))))

/-- In particular the containing component is measurable in the compact-ball tests used by the
measurable normalized Riemann-map theorem. -/
theorem measurableSet_closedBall_subset_component (x z : ℂ) (r : ℝ) :
    MeasurableSet {c : Curve | Metric.closedBall z r ⊆ connectedComponentIn (offTr c : Set ℂ) x} :=
  measurableSet_compact_subset_component (isCompact_closedBall z r) x

end IGBlueprint.Lib.N4_5ZV
