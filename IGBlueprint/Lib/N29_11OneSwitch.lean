import IGBlueprint.Lib.N29_11Switch

/-!
# Node 29.11: a directed persistent contact switches once
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1

variable {f q : ℝ → ℂ}

theorem oneSwitch (hf : ProperLine f) (hq : Continuous q)
    (hp : Persists f q) (hd : Directed f q) : {t | Swap f q t}.Subsingleton := by
  obtain ⟨S, T, hTS, hall, hno⟩ : ∃ S T : Set ℂ, SidePair f T S ∧
      (∀ t, Swap f q t → Switches q S T t) ∧ ∀ t, ¬ Switches q T S t := by
    rcases hd with h | h
    · exact ⟨downSet f, upSet f, Or.inl ⟨rfl, rfl⟩, fun t ht => ht.resolve_left (h t), h⟩
    · exact ⟨upSet f, downSet f, Or.inr ⟨rfl, rfl⟩, fun t ht => ht.resolve_right (h t), h⟩
  have key : ∀ s t, s < t → Switches q S T s → Switches q S T t → False := by
    intro s t hst hs ht
    obtain ⟨a, haT, hat⟩ := (hs.2.and_eventually
      ((eventually_lt_nhds hst).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨b, hbS, hab⟩ := (ht.1.and_eventually
      ((eventually_gt_nhds hat).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨x, hx⟩ := exists_switch_of_persists hf hq hp hTS hab haT hbS
    exact hno x hx
  intro s hs t ht
  rcases lt_trichotomy s t with h | h | h
  · exact (key s t h (hall s hs) (hall t ht)).elim
  · exact h
  · exact (key t s h (hall t ht) (hall s hs)).elim

end IGBlueprint.Lib.N29_11
