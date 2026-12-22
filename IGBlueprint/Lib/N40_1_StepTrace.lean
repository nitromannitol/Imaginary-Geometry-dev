import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N40_1_MappedStage

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! One step adds at most the mapped full path of its strand, and exactly that when the threshold is never reached. -/

theorem StepTrace (d : SwitchState) (k : ℝ) (i : Switch) (h : (ContinuousOn d.chart (closure half) ∧ MapsTo d.chart half half ∧
      d.past.finish = d.chart (pt 0)) ∧
    (d.runs k i.1 → let a := d.strand k i.1; a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life)) :
    let a := d.strand k i.1
    let T := d.past.trace ∪ {z | d.runs k i.1 ∧ z ∈ (a.path.map d.chart).trace}
    (SwitchState.step k d i).past.trace ⊆ T ∧
    (i.2 d.record a = ⊤ → (SwitchState.step k d i).past.trace = T) := by
  intro a T
  by_cases hr : d.runs k i.1
  · have hag : a.generated := (h.2 hr).1
    have hT : T = d.past.trace ∪ (a.path.map d.chart).trace := by
      ext z
      simp only [T, mem_union, mem_setOf_eq, hr, true_and]
    have M := MappedStage a hag d.chart h.1.1
    have hstep : SwitchState.step k d i = d.advance k i a := if_pos hr
    rw [hstep, hT]
    by_cases hm : min (i.2 d.record a) a.life = ⊤
    · have e : (d.advance k i a).past = d.past.join (a.path.map d.chart) := by
        have : d.advance k i a = ⟨d.complete a.path, i.1, d.record ++ [(i.1, a)]⟩ := by
          unfold SwitchState.advance
          exact if_pos hm
        exact congrArg (fun c : SwitchState => c.past) this
      have hinc : d.past.finish = (a.path.map d.chart).start := by rw [h.1.2.2, M.1]
      rw [e, N42_1JoinGeometry.trace_join hinc]
      exact ⟨subset_rfl, fun _ => rfl⟩
    · obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = (min (i.2 d.record a) a.life).toNNReal := ⟨_, rfl⟩
      have e : (d.advance k i a).past = d.past.join ((a.segment t).map d.chart) := by
        unfold SwitchState.advance
        dsimp only
        rw [if_neg hm, ht]
      have hinc : d.past.finish = ((a.segment t).map d.chart).start := by rw [h.1.2.2, (M.2 t).1]
      rw [e, N42_1JoinGeometry.trace_join hinc]
      refine ⟨union_subset_union subset_rfl (M.2 t).2.2.1, fun htop => ?_⟩
      have hml : min (i.2 d.record a) a.life = a.life := by rw [htop, min_eq_right le_top]
      have hlt : a.life = (t : ℝ≥0∞) := by
        rw [ht, ENNReal.coe_toNNReal hm, hml]
      rw [(M.2 t).2.2.1.antisymm ((M.2 t).2.2.2 hlt)]
  · have hstep : SwitchState.step k d i = {d with done := true} := if_neg hr
    have hT : T = d.past.trace := by
      ext z
      simp only [T, mem_union, mem_setOf_eq, hr, false_and, or_false]
    rw [hstep, hT]
    exact ⟨subset_rfl, fun _ => rfl⟩

end IGBlueprint.Lib.N40_1
