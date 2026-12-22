import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail

set_option autoImplicit false

/-! 9.3/44. The full pocket beside a middle curve. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base

theorem FullPocket {M : Curve} (hc : halfChord M) (hs : M.Simple) {s : Side}
    (hd : Disjoint M.trace s.physicalRay) :
    let q := incident M s.sign
    StripChart q.chart (onSphere q.dom) (pt 0) pole ∧ onSphere q.dom ⊆ half ∧
      bank q.chart s = s.physicalRay ∧ bank q.chart s.opp = M.openTrace := by
  intro q
  have h := N7_3ActiveStep.full_ray_pocket_ext hs hc hd
  dsimp only at h
  obtain ⟨_, hof, hside, hbase, h0, h1, _, _⟩ := h
  change q.ofChord M at hof
  change q.side = s at hside
  change q.base = s.physicalRay at hbase
  change q.first = 0 at h0
  change q.last = 1 at h1
  refine ⟨?_, (N7_3Pocket.dom_in hof).trans diff_subset, ?_, ?_⟩
  · have hsc : StripChart q.chart (onSphere q.dom) (M.run q.first) (M.run q.last) := hof.2.2.2.2.1
    rw [h0, h1] at hsc
    have e0 : M.run 0 = pt 0 := hc.1
    have e1 : M.run 1 = pole := hc.2.1
    rwa [e0, e1] at hsc
  · unfold Pocket.base at hbase
    rwa [hside] at hbase
  · have hr := N7_3Geometry.retained_bank (s := s.opp) hs hc (by rwa [show s.opp.opp = s by cases s <;> rfl])
    rwa [show s.opp.opp = s by cases s <;> rfl] at hr

end IGBlueprint.Lib.N9_3
