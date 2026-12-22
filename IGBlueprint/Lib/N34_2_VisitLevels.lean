import IGBlueprint.S34InwardData

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

/-- 34.2/04. -/
theorem VisitLevels (e : Inward) (he : e.chain) (b : ℕ → ℂ)
    (hd : ∀ u ∈ e.I, ∀ v ∈ e.I, u < v → ∃ j, e.occurs (b j) ∧ e.visit (b j) ∈ Ioo u v)
    (s t : ℝ) (hst : s < t) :
    ∃ j, e.occurs (b j) ∧ e.level (b j) ∈ Ioo s t := by
  have hm : MonotoneOn e.A e.I := he.1.2.2.2.2.2.1
  have himg : e.A '' e.I = univ := he.1.2.2.2.2.2.2.1
  have h1 : s + (t-s)/3 ∈ e.A '' e.I := himg ▸ mem_univ _
  have h2 : s + 2*(t-s)/3 ∈ e.A '' e.I := himg ▸ mem_univ _
  obtain ⟨u, hu, hAu⟩ := h1
  obtain ⟨v, hv, hAv⟩ := h2
  have huv : u < v := by
    by_contra h
    have := hm hv hu (le_of_not_gt h)
    linarith
  obtain ⟨j, hj, hmem⟩ := hd u hu v hv huv
  have hvis : e.visit (b j) ∈ e.I := hj.1.1
  have hl := hm hu hvis hmem.1.le
  have hr := hm hvis hv hmem.2.le
  refine ⟨j, hj, ?_, ?_⟩
  · show s < e.A (e.visit (b j))
    linarith
  · show e.A (e.visit (b j)) < t
    linarith

end IGBlueprint.Lib.N34_2
