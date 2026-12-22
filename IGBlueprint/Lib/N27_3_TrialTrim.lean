import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- A zero trial in a small tube is a short matched helper piece. -/
theorem trial_trim {a b : Passage} {k T r u v : ℝ} {e : Side} {V O : Set ℂ}
    (h : a.trial b k e T V) (hO : V ⊆ O)
    (hV : ∀ s ∈ a.I ∩ Iic T, a.pos s ∈ V → s ∈ Ioo r u)
    (hc : a.earlier v ∩ V ⊆ a.pos '' (a.I ∩ Iic T))
    (hr : ∀ T s t, a.firstAt b T s t → a.rule b k s t) :
    ∃ s ∈ Ioo r u, ∃ t ∈ b.I, b.fresh t ∧ a.pos s = b.pos t ∧ b.earlier t ⊆ O ∧
      Disjoint (b.pos '' (b.I ∩ Iio t)) (a.earlier v) ∧ a.matchedOut b k s t := by
  obtain ⟨s, t, hfa, hsub, hsig, -⟩ := h
  have hfa' := hfa
  obtain ⟨hTI, hsT, hiso, hfr, hpos, hdis⟩ := hfa'
  have htI : t ∈ b.I := hfr.2.1.1
  have htE : b.pos t ∈ b.earlier t :=
    subset_closure (mem_image_of_mem _ ⟨htI, self_mem_Iic⟩)
  have hsV : a.pos s ∈ V := hpos ▸ hsub htE
  have hsru : s ∈ Ioo r u := hV s hiso.2.1 hsV
  refine ⟨s, hsru, t, htI, hfr, hpos, hsub.trans hO, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro y hy hya
    have hyE : y ∈ b.earlier t :=
      subset_closure (image_mono (inter_subset_inter_right _ Iio_subset_Iic_self) hy)
    exact Set.disjoint_left.1 hdis hy (hc ⟨hya, hsub hyE⟩)
  · have h0 := (hr T s t hfa).2.1 e 0 hsig
    exact h0.2.2.2.1.1 (by simp)

end IGBlueprint.Lib.N27_3
