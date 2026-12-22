import IGBlueprint.Lib.N42_1InitialGeometry
import IGBlueprint.Lib.N42_1Completion
import IGBlueprint.Lib.N42_1ExecuteExact
import IGBlueprint.Lib.N42_1InitialLaw
import IGBlueprint.Lib.N42_1Complete

/-! The initial actual outward state and its finite Borel code satisfy
the initial geometric and field invariants. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1InitialInvariant
open N42_1InitialGeometry N42_1FlowAdvance N42_1LiveChart
open N42_1Iteration N42_1ExecuteExact N42_1InitialLaw

theorem initial_geometry {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    (u : BoundaryPlan) (g : HField) : Geometry k b u (Outward.initial k b g) := by
  let c := Outward.initial k b g
  have hC := initial_chart k b g
  have hT := initial_trace k b g
  have hStart : c.state.past.start=realPt 0 :=
    mem_singleton_iff.1 (hT ▸ N9_8.run_mem_trace c.state.past (0:unitInterval))
  have hEnd : c.state.past.finish=realPt 0 :=
    mem_singleton_iff.1 (hT ▸ N9_8.run_mem_trace c.state.past (1:unitInterval))
  have hLive : LiveChart c.state.toCursor := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · change ContinuousOn c.state.chart (closure half)
      rw [hC];exact continuous_id.continuousOn
    · change MapsTo c.state.chart (closure half) (closure half)
      rw [hC];exact mapsTo_id _
    · change InjOn c.state.chart half
      rw [hC];exact injOn_id _
    · intro z hz
      change c.state.chart z∉c.state.past.trace
      rw [hC,hT]
      intro h
      exact N15_6P.realPt_not_half 0 ((mem_singleton_iff.1 h) ▸ hz)
    · change c.state.chart (realPt 0)=c.state.past.finish
      rw [hC,hEnd];rfl
    · change c.state.chart pole=pole
      rw [hC];rfl
    · change pole∉c.state.past.trace
      rw [hT,mem_singleton_iff]
      exact OnePoint.infty_ne_coe _
  refine ⟨hStart,?_,?_,?_,?_,fun _=>⟨hLive,initial_profile k b g,initial_origin k b g,
    N5_2.word_ordered b k 0 0,initial_heights hk hb u g⟩⟩
  · rw [hT];exact singleton_subset_iff.2 (N1_1.pt_mem_cl (by simp))
  · intro h
    rw [Curve.Nontrivial,hT] at h
    exact False.elim (Set.not_nontrivial_iff.2 Set.subsingleton_singleton h)
  · intro s t ht v hv htv x hx y hy htx hvy
    have hx' : realPt x∈c.state.past.trace := ⟨t,ht,htx⟩
    rw [hT,mem_singleton_iff] at hx'
    have hx0 := N61_1.realPt_injective hx'
    cases s <;> simp [hx0,Side.ray,Side.sign] at hx
  · intro h
    change false=true at h
    contradiction

theorem initial_state_matches (k : ℝ) (b : Steps) (g : HField) :
    StateMatches (initial k b g) (Outward.initial k b g) :=
  ⟨initial_matches k b g,(initial_field k b g).symm⟩

/-- Geometry plus actual current vertex exclusion is precisely the
geometric invariant required by the numbered assertion. -/
theorem stage_geometry {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward}
    (hc : Geometry k b u c) (hAvoid : c.avoidsVertices k u) :
    N42_1Complete.StageGeometry k b u c :=
  ⟨hc.start,hc.closed,hc.simple,hc.records,hc.completed,hAvoid,fun hl=>(hc.live hl).2.2.2.2⟩

end IGBlueprint.Lib.N42_1InitialInvariant

#print axioms IGBlueprint.Lib.N42_1InitialInvariant.initial_geometry
#print axioms IGBlueprint.Lib.N42_1InitialInvariant.initial_state_matches
#print axioms IGBlueprint.Lib.N42_1InitialInvariant.stage_geometry
