import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_ReceiverStrip

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem StripWindow {a : Passage} {s T : ℝ} {f : Flattening}
    (ha : a.isolatedIn (a.I ∩ Iic T) s) (ht : s < T) (hf : f.straight a s)
    {l r : ℝ} (hs : s ∈ Ioo l r) (h : arcStrip a f T l r) :
    ∀ᶠ z in 𝓝 (a.pos s), z ∈ a.earlier T →
      z ∈ a.pos '' Ioo l r ∧ z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r)) := by
  obtain ⟨-, -, hav⟩ := ha
  obtain ⟨-, hcont, hinj, -⟩ := h
  have hA := hav (Ioo l r) (Ioo_mem_nhds hs.1 hs.2)
  have hlr : l ≤ r := (hs.1.trans hs.2).le
  have hsIcc := Ioo_subset_Icc_self hs
  have h1 : a.pos s ≠ a.pos l := fun h => hs.1.ne' (hinj hsIcc (left_mem_Icc.2 hlr) h)
  have h2 : a.pos s ≠ a.pos r := fun h => hs.2.ne (hinj hsIcc (right_mem_Icc.2 hlr) h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hA, isOpen_ne.mem_nhds h1,
    isOpen_ne.mem_nhds h2] with z hz hzl hzr hzT
  refine ⟨?_, hz⟩
  have hsub : a.pos '' (a.I ∩ Iic T) ⊆
      a.pos '' ((a.I ∩ Iic T) \ Ioo l r) ∪ a.pos '' Icc l r := by
    rintro _ ⟨v, hv, rfl⟩
    by_cases h : v ∈ Ioo l r
    · exact Or.inr ⟨v, Ioo_subset_Icc_self h, rfl⟩
    · exact Or.inl ⟨v, ⟨hv, h⟩, rfl⟩
  have h := closure_mono hsub hzT
  rw [closure_union, (isCompact_Icc.image_of_continuousOn hcont).isClosed.closure_eq] at h
  rcases h with h | ⟨v, hv, rfl⟩
  · exact absurd h hz
  · refine ⟨v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, rfl⟩
    · intro e
      exact hzl (by rw [e])
    · intro e
      exact hzr (by rw [e])

end IGBlueprint.Lib.N27_1
