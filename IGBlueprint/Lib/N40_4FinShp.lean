import IGBlueprint.Lib.N40_4FinCmp
import IGBlueprint.Lib.N40_4FinClb
import IGBlueprint.Lib.N40_4FinVis

/-!
# Node 40.4: the gaps between the two walls

`ContactStep`: the walls do not meet for `8 ≤ K` and meet far out on both sides for `K < 8`.
`shapeStep_of`: `ShapeStep` follows from `ContactStep`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N40_3Fin (wl)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap)
open IGBlueprint.Lib.N29_2 (properLine_deck)

variable {p : Seed} {K : ℝ} {f g : ℝ → ℂ}

/-- **The contacts of the two walls.** -/
def ContactStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ᵐ h ∂wpField p.r,
  (8 ≤ K → range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep) = ∅) ∧
  (K < 8 → atBothEnds (range (wl p (π/2) h.rep) ∩ range (wl p (3*π/2) h.rep)))

theorem range_deck (m : ℤ) : range (deck m ∘ f) ∩ range (deck m ∘ g) = deck m '' (range f ∩ range g) := by
  rw [range_comp, range_comp, image_inter fun a b hab => by simpa [deck] using hab]

theorem atBothEnds_deck {Z : Set ℂ} (h : atBothEnds Z) (m : ℤ) : atBothEnds (deck m '' Z) := by
  have hre : ∀ z, (deck m z).re = z.re := fun z => by simp [deck]
  refine ⟨fun b => ?_, fun b => ?_⟩
  · obtain ⟨z, hz, hb⟩ := h.1 b
    exact ⟨_, mem_image_of_mem _ hz, by rwa [hre]⟩
  · obtain ⟨z, hz, hb⟩ := h.2 b
    exact ⟨_, mem_image_of_mem _ hz, by rwa [hre]⟩

/-- Everything about the gap except the contacts. -/
theorem Two.deck_two (h : Two f g) (m : ℤ) : Two (deck m ∘ f) (deck m ∘ g) := by
  have e : deck 1 ∘ (deck m ∘ f) = deck m ∘ (deck 1 ∘ f) := by
    funext t; simp only [Function.comp, deck]; ring
  refine ⟨properLine_deck h.lo m, properLine_deck h.up m, below_shift h.lo h.up h.le m, ?_, ?_⟩
  · rw [e]; exact below_shift h.up (properLine_deck h.lo 1) h.next m
  · obtain ⟨z, h1, h2⟩ := h.gap
    have a := (N29_5Fin.side_deck h.lo 0 m z).1
    have b := (N29_5Fin.side_deck h.up 0 m z).2
    rw [zero_add, N29_5Fin.deck_zero_comp] at a b
    exact ⟨deck m z, a.2 h1, b.2 h2⟩

theorem shapeStep_of (hC : ContactStep) : ShapeStep := by
  intro K p hp
  filter_upwards [ae_two hp, hC K p hp, ae_origin_line hp (π/2), ae_origin_line hp (3*π/2)] with h a1 a2 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p h
  have e1 : (wallLines p (walls p h)).1.pos = deck m ∘ wl p (π/2) h.rep := by
    show (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, wl_eq a3.1]; exact (a3.2 m).2
  have e2 : (wallLines p (walls p h)).2.pos = deck m ∘ wl p (3*π/2) h.rep := by
    show (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, wl_eq a4.1]; exact (a4.2 m).2
  have k1 : LineP (wallLines p (walls p h)).1 := by
    show LineP (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0)
    rw [hm, (a3.2 m).1]; exact lineP_sheet (a3.1.addIndex m) p _
  have k2 : LineP (wallLines p (walls p h)).2 := by
    show LineP (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0)
    rw [hm, (a4.2 m).1]; exact lineP_sheet (a4.1.addIndex m) p _
  have hT : Two (wallLines p (walls p h)).1.pos (wallLines p (walls p h)).2.pos := by
    rw [e1, e2]; exact a1.deck_two m
  have hlens : ∀ U, IsComp ((wallLines p (walls p h)).1.gapRegion (wallLines p (walls p h)).2) U →
      ∃ l : Lens, l.occupied p (walls p h) ∧ l.scaled ∧ points l.dom = U := by
    rintro U ⟨z, hz, rfl⟩
    obtain ⟨l, hl, hd⟩ := exists_incident hT.lo hT.up hT.le hT.next hz
    obtain ⟨j, h1, h2, h3, h4⟩ := exists_occupied k1 k2 hT.le hl
    exact ⟨j, ⟨h1, h2⟩, h4, by rw [h3, hd]⟩
  refine ⟨?_, ?_, hT.gap, gap_injOn hT.lo hT.le hT.next, hlens, fun h8 => ?_, fun h8 => ?_⟩
  · exact ⟨k1.I, hT.lo.cont, hT.lo.inj, hT.lo.lo, hT.lo.hi⟩
  · exact ⟨k2.I, hT.up.cont, hT.up.inj, hT.up.lo, hT.up.hi⟩
  · have hZ : range (wallLines p (walls p h)).1.pos ∩ range (wallLines p (walls p h)).2.pos = ∅ := by
      rw [e1, e2, range_deck, a2.1 h8, image_empty]
    exact ⟨hZ, gap_connected hT.lo hT.up hT.le hZ hT.gap⟩
  · have hZ : atBothEnds (range (wallLines p (walls p h)).1.pos ∩ range (wallLines p (walls p h)).2.pos) := by
      rw [e1, e2, range_deck]; exact atBothEnds_deck (a2.2 h8) m
    refine ⟨hZ, ?_⟩
    rintro U ⟨z, hz, rfl⟩
    exact gap_compact hT.lo hT.up hT.le hZ hz

end IGBlueprint.Lib.N40_4Fin
