import IGBlueprint.Lib.N27_1_PatchRegion
import IGBlueprint.Lib.N27_1_PatchShore
import IGBlueprint.Lib.N27_1_PatchSelect

/-! Node 27.1, card 84: a bounded observation window with two small contacts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem PatchObs {x y : ℝ} {P : ℝ → Prop} (hx : ∀ᶠ t in 𝓝 x, P t) (hy : ∀ᶠ t in 𝓝 y, P t)
    (f : ℂ → ℂ) (a : ℂ → ℝ) :
    ∃ obs : Window, IsRegion (points obs) ∧ IsCompact (closure (points obs)) ∧
      points obs ⊆ IGBlueprint.H ∧ x ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
      y ∈ interior (Corridor.mk hWin obs x y f a).contacts ∧
      ∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ d : ℝ, 0 < d ∧
        ∀ t ∈ Ioo (u-d) (u+d), P t := by
  obtain ⟨r, hr, hsel⟩ := PatchSelect hx hy
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max |x| |y| + r + 1 := ⟨_, rfl⟩
  have hxR : |x| + r < R := by have := le_max_left |x| |y|; linarith
  have hyR : |y| + r < R := by have := le_max_right |x| |y|; linarith
  obtain ⟨hreg, hcpt, hsub⟩ := PatchRegion hr hxR hyR
  refine ⟨⟨joinedPatch x y r R, hreg.1⟩, hreg, hcpt, hsub, ?_, ?_,
    fun u hu => hsel u (PatchShore hr hu)⟩
  · exact mem_interior_contacts hr
      (show contactPatch x r ⊆ joinedPatch x y r R from
        subset_union_right.trans subset_union_left)
  · exact mem_interior_contacts hr
      (show contactPatch y r ⊆ joinedPatch x y r R from subset_union_right)

end IGBlueprint.Lib.N27_1
