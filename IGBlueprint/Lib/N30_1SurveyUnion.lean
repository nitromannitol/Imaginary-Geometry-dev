import IGBlueprint.Lib.N30_1FiniteRecordGeometry
import IGBlueprint.CompactExits

/-! The actual stopped-record union in Section 30 agrees with the
finite union of the observed compact curve traces whenever all cuts
are finite and remain in the domain. -/

set_option autoImplicit false
noncomputable section

open Set Topology

namespace IGBlueprint.Lib.N30_1SurveyUnion

/-- Finite traces are closed, including for a nonsimple curve. -/
theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace := by
  have h : IsCompact c.trace := isCompact_Icc.image (N17_2Window.continuous_run c)
  exact h.isClosed.preimage OnePoint.continuous_coe

/-- For actual positive finite schedule cuts, the bookkeeping in
Survey.arc and RayCut.pointsSeen reads the same curve trace. -/
theorem seen_eq_arc_trace {n m : ℕ} (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m)
    (hcut : ∀ j, ∃ t, (s j).atCut = .cut t) (i : Fin m) :
    (s i).seen d.b.U d.z γ = (d.arc γ (s i)).finiteTrace := by
  obtain ⟨t,ht⟩ := hcut i
  unfold Request.seen RayCut.pointsSeen Survey.arc
  rw [ht]

/-- Thus closure and restriction to the domain in Schedule.union
do not change the union of the actual compact stopped traces. -/
theorem union_eq_arc_traces {n m : ℕ} (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m)
    (hcut : ∀ j, ∃ t, (s j).atCut = .cut t)
    (hinside : ∀ j, (d.arc γ (s j)).finiteTrace ⊆ points d.b.U) :
    Schedule.union d.b.U d.z γ s = ⋃ j, (d.arc γ (s j)).finiteTrace := by
  unfold Schedule.union
  have he : (⋃ j, (s j).seen d.b.U d.z γ) = ⋃ j, (d.arc γ (s j)).finiteTrace := by
    congr 1
    funext j
    exact seen_eq_arc_trace d γ s hcut j
  rw [he,(isClosed_iUnion_of_finite fun i => isClosed_finiteTrace (d.arc γ (s i))).closure_eq]
  exact inter_eq_right.2 (iUnion_subset hinside)

end IGBlueprint.Lib.N30_1SurveyUnion
