import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

/-- A tube around an isolated point which the stopped receiver visits only
in the given time interval. -/
theorem clear_tube {a : Passage} {x r u v T : ℝ} {z : ℂ} {O : Set ℂ}
    (hx : a.isolatedIn (a.I ∩ Iic T) x) (hi : x ∈ Ioo r u) (hz : a.pos x ≠ z)
    (ho : O ∈ 𝓝 (a.pos x)) (hv : v ≤ T)
    (hc : a.earlier v ⊆ insert z (a.pos '' (a.I ∩ Iic v))) :
    ∃ V ∈ 𝓝 (a.pos x), V ⊆ O ∧
      (∀ s ∈ a.I ∩ Iic T, a.pos s ∈ V → s ∈ Ioo r u) ∧
      a.earlier v ∩ V ⊆ a.pos '' (a.I ∩ Iic T) := by
  set K := closure (a.pos '' ((a.I ∩ Iic T) \ Ioo r u)) with hK
  have hxK : a.pos x ∉ K := hx.2.2 (Ioo r u) (Ioo_mem_nhds hi.1 hi.2)
  refine ⟨O ∩ (Kᶜ ∩ {z}ᶜ), inter_mem ho (inter_mem
    (isClosed_closure.isOpen_compl.mem_nhds hxK) (isOpen_compl_singleton.mem_nhds hz)),
    inter_subset_left, ?_, ?_⟩
  · intro s hs hsV
    by_contra hcon
    exact hsV.2.1 (subset_closure (mem_image_of_mem _ ⟨hs, hcon⟩))
  · rintro y ⟨hy, -, -, hyz⟩
    rcases hc hy with h | ⟨w, hw, rfl⟩
    · exact absurd h hyz
    · exact ⟨w, ⟨hw.1, le_trans hw.2 hv⟩, rfl⟩

end IGBlueprint.Lib.N27_3
