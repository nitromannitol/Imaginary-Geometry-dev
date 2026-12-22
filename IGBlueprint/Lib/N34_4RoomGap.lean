import IGBlueprint.Lib.N34_4RoomDefs

/-! The gap between the two walls of a cell is open and `exp` is injective on it. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1

theorem gap_facts (k : ℝ) (d : Walls) (e : Side) (hw : WallLines k d e) :
    let b := incidentPair k d e
    IsOpen (b.1.gapRegion b.2) ∧ InjOn Complex.exp (b.1.gapRegion b.2) := by
  intro b
  obtain ⟨h1, h2, h12, h3⟩ : b.1.line ∧ b.2.line ∧ N29_1.Above b.1.pos b.2.pos ∧
      N29_1.Above b.2.pos (N29_5.deckLine b.1 1) := hw
  have p1 := N29_5.properLine_of_line h1
  have p2 := N29_5.properLine_of_line h2
  refine ⟨p1.sides.1.inter p2.sides.2.1, ?_⟩
  have hsub : b.1.gapRegion b.2 ⊆ N29_5.deckGap b.1 0 := by
    intro u hu
    have hd : u ∈ downSet (N29_5.deckLine b.1 1) :=
      N29_1.Above.down_subset p2 (N29_5.proper_deckLine h1 1) h3 hu.2
    refine ⟨?_, ?_⟩
    · rw [N29_5.deckLine_zero]
      exact hu.1
    · rw [zero_add]
      exact hd
  have hpair : N29_5.DeckPair b.1 { b.1 with pos := N29_5.deckLine b.1 1 } :=
    ⟨h1, rfl, N29_1.Above.trans p1 p2 h12 h3⟩
  exact (N29_5.exp_injOn_gap hpair).mono hsub

end IGBlueprint.Lib.N34_4
