import IGBlueprint.Lib.N34_4BandLift
import IGBlueprint.Lib.N34_4RoomLines
import IGBlueprint.Lib.N34_4RoomSides
import IGBlueprint.Lib.N34_4RoomCorners
import IGBlueprint.Lib.N34_4RoomBetween

/-! # 34.4 `room_ends`: the two cell lines leave every room through its entry and its exit. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1

variable {Ω : Type} [MeasurableSpace Ω]

/-! ## The derivation -/

theorem room_ends (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∃ c0 c1 : ℂ, l.entry = packed c0 ∧ l.exit = packed c1 ∧
        RoomEnds ((incidentPair k (wallData L R x) e).1.gapRegion
          (incidentPair k (wallData L R x) e).2) (points l.dom) c0 c1 := by
  filter_upwards [hg, cellLines k P z h L R @n28_3 (by linarith) hu hp hl hr] with x hR hW
  intro e l hwall
  obtain ⟨-, -, hrooms⟩ := hR e
  obtain ⟨hcpt, -, -⟩ := hrooms l hwall
  obtain ⟨ha, hc, hac, -⟩ := hW e
  obtain ⟨c0, c1, s0, s1, t0, t1, he0, he1, hr⟩ := room_corners l _ _ ha hc hwall.1 hcpt
  obtain ⟨V0, W0, h0⟩ := exists_cutSides ha hc hac hr.a0 hr.b0
  obtain ⟨V1, W1, h1⟩ := exists_cutSides ha hc hac hr.a1 hr.b1
  exact ⟨c0, c1, he0, he1, room_sides _ _ ha hc hac _ hwall.1.2.1 c0 c1 s0 s1 t0 t1 hr V0 W0 V1 W1
    h0 h1 (room_between _ _ ha hc hac _ hwall.1.2.1 c0 c1 s0 s1 t0 t1 hr V0 W0 V1 W1 h0 h1)⟩

end IGBlueprint.Lib.N34_4
