import IGBlueprint.Lib.N11_4TffArc

/-! # Node 11.4, the middle comparison: `FrameStep`

**The frame of one chord from a core of the three gates in the alternative chart**, for every shape. The core and the third gate of the chord are the
images of those of the alternative chord under the change of charts. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tff
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- **`FrameStep` for every shape.** -/
theorem frameStep (κ : Shape) : FrameStep κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ _ _ ρ _ N₀ B₀ N B alt phys g₀ g₁ G x ok _ hf hg core γ hl hc S
  have H : Sit J₀ J₁ κ r₀ r₁ ρ N₀ B₀ N B alt phys g₀ g₁ G γ x := ⟨E, a₀, a₁, ok, hf, hg, hl, hc⟩
  obtain ⟨φ, F⟩ := H.exists_phi
  have S' : Cor J₀ J₁ κ g₁ γ x (core (trim J₀ J₁ κ x)) := S
  exact ⟨φ ∘ core (trim J₀ J₁ κ x), trio (g₀ x) (φ ∘ γ (trim J₀ J₁ κ x)),
    { part₀ := H.part₀ F S'
      part₁ := H.part₁ S'
      enclosed₀ := H.enc₀ F S'
      enclosed₁ := H.enc₁ S'
      common := fun z hz => F.eq (H.core_dom S' hz)
      boundary := fun z hz hw => H.boundary F S' hz hw
      goalSide := Or.inr ⟨2, H.cap₀ F, H.cap₁⟩
      place₀ := H.place₀ F
      place₁ := H.place₁
      rails := H.rails F
      arcs := fun m hm => H.arcs F S' hm
      short := H.short S' }⟩

/-- The part of the redrawing. -/
theorem frameStep_redraw : FrameStep .redraw := frameStep .redraw

end IGBlueprint.Lib.N11_4Tff
