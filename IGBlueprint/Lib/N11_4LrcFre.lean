import IGBlueprint.Lib.N11_4LrcWrd
import IGBlueprint.Lib.N11_4JnsFree

/-! # Node 11.4: the middle comparison between the walls, for junctions with room

`MiddleAtL`, `MiddleAtUL` are `MiddleAt`, `MiddleAtU` (`N11_4JnsDefs`) for junctions with the room clause. The walls of `blank J` all read `0`, so its room
clause beside the shields is that of `J` beside the walls (`room_blank`), and `middleFreeL : MiddleAtL .redraw → MiddleAtUL .free`.
The proofs are the same as there; copy made by a script. -/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Lrc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Jns

/-- `MiddleAt κ`, for junctions with room. -/
def MiddleAtL (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ → J₀.Room κ → J₁.Room κ → MiddleOn J₀ J₁ κ

/-- `MiddleAtU κ`, for junctions with room. -/
def MiddleAtUL (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → EdgesUsed J₀ → EdgesUsed J₁ → J₀.allows κ → J₁.allows κ →
    J₀.Room κ → J₁.Room κ → MiddleOn J₀ J₁ κ

/-- The room clause beside the walls is the one beside the shields of the junction with zero walls. -/
theorem room_blank (J : Junction) (h : J.Room .free) : (blank J).Room .redraw := by
  have e : ∀ s, (blank J).roomBlock .redraw s = J.roomBlock .free s := fun s => by
    unfold Junction.roomBlock
    simp only [blank_flank]
    rfl
  have g : ∀ s, (blank J).roomGoal .redraw s = J.roomGoal .free s := fun s => by
    unfold Junction.roomGoal
    rw [blank_flank]
    rfl
  obtain ⟨hK, ⟨τ, hτ, H⟩, hF⟩ := h
  refine ⟨hK, ⟨τ, hτ, fun s => ?_⟩, hF⟩
  obtain ⟨γ, t₀, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H s
  exact ⟨γ, t₀, h0, h1, h2, h3, h4, (e s).symm ▸ h5, (g s).symm ▸ h6, h7, h8⟩

/-- **The comparison with a trimmed reference gives the one with the whole record.** -/
theorem middleAtL_of_trim {κ : Shape} (h : MiddleTrimAtL κ) : MiddleAtL κ := by
  intro J₀ J₁ E a₀ a₁ hL₀ hL₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, -, -, -, h5, h6, h7⟩ :=
    h J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀ hL₀ hL₁
  have mτ := meas_tr E.ok₀ E.ok₁ a₀ a₁
  have mτ' : Measurable fun q : ((ℝ × ℝ) × Key) × Curve => (tr J₀ J₁ κ q.1, q.2) := (mτ.comp measurable_fst).prodMk measurable_snd
  refine ⟨N, B, δ, hB, hδ, C, fun z => alt (tr J₀ J₁ κ z), place, h1.comp mτ, fun k hk => ?_, fun x hx hs => ?_,
    fun x y hx hy hsx hsy e => (h7 x y hx hy hsx hsy e).1⟩
  · obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h5 k hk
    refine ⟨R.comap _ mτ, fun q => rd (tr J₀ J₁ κ q.1, q.2), fun q => phys (tr J₀ J₁ κ q.1, q.2),
      (fun q => (tr J₀ J₁ κ q.1, q.2)) ⁻¹' Kp, inferInstance, f2.comp mτ', f3.comp mτ', f4.preimage mτ', fun x hx hs => ?_⟩
    obtain ⟨b1, b2, b3, -, b4, b5, b6⟩ := f5 x hx hs
    exact ⟨b1, b2, b3, b4, b5, b6⟩
  · obtain ⟨b1, b2, b3, b4, -, -, -, b5⟩ := h6 x hx hs
    exact ⟨b1, b2, b3, b4, b5⟩

/-- **The middle comparison between the walls from the one between the shields**, where the shield labels are used and there is room beside the walls. -/
theorem middleFreeL (h : MiddleAtL .redraw) : MiddleAtUL .free := by
  intro J₀ J₁ E u₀ u₁ _ _ hL₀ hL₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, hB, hδ, C, alt, place, h1, h2, h3, h4⟩ :=
    h (blank J₀) (blank J₁) (blank_ends E u₀ u₁) trivial trivial (room_blank J₀ hL₀) (room_blank J₁ hL₁) r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  simp only [blank_arc] at h2 h3
  refine ⟨N, B, δ, hB, hδ, C, alt, place, h1, fun k hk => ?_, fun x hx hs => h3 x (blank_chord hx) hs,
    fun x y hx hy hsx hsy e => h4 x y (blank_chord hx) (blank_chord hy) hsx hsy e⟩
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h2 k hk
  exact ⟨R, rd, phys, Kp, f1, f2, f3, f4, fun x hx hs => f5 x (blank_chord hx) hs⟩

end IGBlueprint.Lib.N11_4Lrc
