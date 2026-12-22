import IGBlueprint.Lib.N8_1Words
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N8_1_PassSites

/-!
# Readiness and emptiness of the ray do not change along words of one pass (8.1, card 07).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base

theorem pass_cases {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word}
    (hw : PassWordOK k s w) (hv : ∀ n, PassWordOK k s (v n)) (hm : PassMoving w v) :
    (∀ n, (v n).ready ↔ w.ready) ∧
    (∀ n, (v n).sites s ∩ s.ray = ∅ ↔ w.sites s ∩ s.ray = ∅) ∧
    (w.ready → Moving w v ∧ AllowedSplits k w v) := by
  obtain ⟨f, -, -, he, -⟩ := pass_sites hw.1 hm
  have hz : ∀ n d, ∀ p ∈ w.atSide d, (f n p.1 = 0 ↔ p.1 = 0) := by
    intro n d p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h := hm.2.1 n d i
    have hi' : i < ((v n).atSide d).length := by rw [he n d, List.length_map]; exact hi
    have e1 : pos w d i = ((w.atSide d)[i]).1 := by
      unfold pos; rw [List.getD_eq_getElem _ _ hi]
    have e2 : pos (v n) d i = f n ((w.atSide d)[i]).1 := by
      unfold pos; rw [List.getD_eq_getElem _ _ hi']; simp only [he n d, List.getElem_map]
    rw [e1, e2] at h
    exact h.symm
  have hcum : ∀ n d, (v n).cum d 0 = w.cum d 0 := by
    intro n d
    rw [N61_1.cum_eq, N61_1.cum_eq, he n d, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [Function.comp, abs_nonpos_iff, hz n d p hp]
  have hready : ∀ u : Word, u.ordered →
      (u.ready ↔ -2 < u.cum .left 0 ∧ -2 < u.cum .right 0) := by
    intro u hu
    simp only [Word.ready, ForceWord.ThresholdCondition, not_or, not_le]
    rw [N61_1.sum_filter_left, N61_1.sum_filter_right]
    exact and_iff_right hu
  have hr : ∀ n, (v n).ready ↔ w.ready := by
    intro n
    rw [hready _ (hv n).1, hready _ hw.1, hcum, hcum]
  have hray : ∀ u : Word, u.ordered → (u.sites s ∩ s.ray = ∅ ↔ ∀ p ∈ u.atSide s, p.1 = 0) := by
    intro u hu
    rw [eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      by_contra h0
      refine h p.1 ⟨⟨p.2, hp⟩, ?_⟩
      have h1 := (N61_1.entry_props hu hp).2
      have h2 : s.sign * p.1 ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.sign]) h0
      exact lt_of_le_of_ne h1 h2.symm
    · rintro h x ⟨⟨b, hb⟩, hx⟩
      have h0 : x = 0 := h _ hb
      simp [Side.ray, h0] at hx
  have hemp : ∀ n, (v n).sites s ∩ s.ray = ∅ ↔ w.sites s ∩ s.ray = ∅ := by
    intro n
    rw [hray _ (hv n).1, hray _ hw.1, he n s]
    constructor
    · intro h p hp
      exact (hz n s p hp).mp (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    · intro h q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact (hz n s p hp).mpr (h p hp)
  refine ⟨hr, hemp, fun hw' => ⟨⟨hw', fun n => (hr n).mpr hw', hm.1, hm.2.1, hm.2.2.1⟩, ?_⟩⟩
  intro x hx
  obtain ⟨hx0, d, i, j, hi, hj, n, hne⟩ := hx
  have h0 : pos w d i ≠ 0 := by
    rw [show pos w d i = x from hi]; exact hx0
  exact absurd (hm.2.2.2 d i j h0 (hi.trans hj.symm) n) hne

end IGBlueprint.Lib.N8_1StageAlign
