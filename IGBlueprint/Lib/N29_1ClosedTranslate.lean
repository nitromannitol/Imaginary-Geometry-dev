import IGBlueprint.Lib.N29_1SideTranslate

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Translating both directed paths preserves containment on one closed side. -/
theorem closedSide_translate {f b F B : ℝ → ℂ} (hf : ProperLine f) (hF : ProperLine F) {w : ℂ}
    (hfr : range F = (fun z => z+w) '' range f) (hbr : ∀ t, B t = b t+w)
    (hside : range b ⊆ closure (upSet f) ∨ range b ⊆ closure (downSet f)) :
    range B ⊆ closure (upSet F) ∨ range B ⊆ closure (downSet F) := by
  have h (S T : Set ℂ) (hST : ∀ z ∈ S, z+w ∈ T) (hs : range b ⊆ closure S) : range B ⊆ closure T := by
    rintro _ ⟨t,rfl⟩
    rw [hbr]
    apply closure_mono (image_subset_iff.2 hST)
    exact image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨b t,hs (mem_range_self t),rfl⟩
  exact hside.imp (h _ _ fun z hz => (sides_translate hf hF hfr z).1.2 hz)
    (h _ _ fun z hz => (sides_translate hf hF hfr z).2.2 hz)

end IGBlueprint.Lib.N29_1
