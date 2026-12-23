import IGBlueprint.Lib.N40_4FinArc
import IGBlueprint.Lib.N40_4FinOri
import IGBlueprint.Lib.N40_4FinPrt

/-!
# Node 40.4: a switched ray runs through each gap, in order

`visitStep`: `VisitStep` from the shared statement of node 40.3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt n40_2_rep)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3 wl ae_ln ae_lines tipProps_of_proper)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below NoShare below_of_up below_of_down side_deck)
open IGBlueprint.Lib.N29_2 (properLine_deck)

variable {p : Seed} {K : ℝ} {f g : ℝ → ℂ}

theorem deck_neg (m : ℤ) (z : ℂ) : deck m (deck (-m) z) = z := by simp only [deck]; push_cast; ring

/-- The order of two lines on another sheet. -/
theorem below_shift (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (m : ℤ) : Below (deck m ∘ f) (deck m ∘ g) := by
  have a := fun z => side_deck hf 0 m (deck (-m) z)
  have b := fun z => side_deck hg 0 m (deck (-m) z)
  simp only [deck_neg, zero_add, N29_5Fin.deck_zero_comp] at a b
  exact ⟨fun z hz => (b z).2.2 (h.1 ((a z).2.1 hz)), fun z hz => (a z).1.2 (h.2 ((b z).1.1 hz))⟩

theorem noShare_shift (h : NoShare f g) (m : ℤ) : NoShare (deck m ∘ f) (deck m ∘ g) := fun x y x' y' h1 h2 h3 => by
  rw [image_comp, image_comp] at h3
  exact h x y x' y' h1 h2 (image_injective.2 (fun a b hab => by simpa [deck] using hab) h3)

/-- **`VisitStep` from node 40.3.** -/
theorem visitStep (h403 : Repaired40_3) : VisitStep := by
  intro K p u hp hu
  have hbt := h403 K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)
  have hpr := (n40_2_rep K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  filter_upwards [hbt, hpr, ae_ln n40_2_rep hp hu, ae_lines hp, no_arc hp hu, ae_origin_line hp (π/2),
    ae_origin_line hp (3*π/2), shiftStep K p u hp hu] with h a1 a2 a3 a4 a5 a6 a7 a8
  have t1 := tipProps_of_proper (a2 u rfl).2
  have b1 := a1 u rfl
  have w1 : wl p (π/2) h.rep = (originRay p (π/2) h.rep).tipLog := by
    rw [show wl p (π/2) h.rep = _ from (N29_7Fin.sheet_line a6.1 p (π/2) 0).2.1, N29_5Fin.deck_zero_comp]
  have w2 : wl p (3*π/2) h.rep = (originRay p (3*π/2) h.rep).tipLog := by
    rw [show wl p (3*π/2) h.rep = _ from (N29_7Fin.sheet_line a7.1 p (3*π/2) 0).2.1, N29_5Fin.deck_zero_comp]
  have c1 : Below (wl p (π/2) h.rep) (run u p h.rep).e.tipLog := below_of_up a4.1 a3.line fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).1
  have c2 : Below (run u p h.rep).e.tipLog (wl p (3*π/2) h.rep) := below_of_down a3.line a4.2 fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).2
  have n1 : NoShare (wl p (π/2) h.rep) (run u p h.rep).e.tipLog := fun x y x' y' _ h2 h3 =>
    (a5 x' y' h2).1 (h3 ▸ image_subset_range _ _)
  have n2 : NoShare (wl p (3*π/2) h.rep) (run u p h.rep).e.tipLog := fun x y x' y' _ h2 h3 =>
    (a5 x' y' h2).2 (h3 ▸ image_subset_range _ _)
  obtain ⟨m, hm⟩ := sector_shift p h
  have e1 : (wallLines p (walls p h)).1.pos = deck m ∘ wl p (π/2) h.rep := by
    show (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w1]; exact (a6.2 m).2
  have e2 : (wallLines p (walls p h)).2.pos = deck m ∘ wl p (3*π/2) h.rep := by
    show (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w2]; exact (a7.2 m).2
  have e3 : (line u p (sectorField p h)).pos = deck m ∘ (run u p h.rep).e.tipLog := by
    show (sheets p u.first (run u p (sectorField p h)).e.sequence 0).pos = _
    rw [hm, a8 m]
    have := N29_1.logLine_pos t1 m 0 ⊤ rfl p u.first
    rwa [add_zero] at this
  have ha : ProperLine (wallLines p (walls p h)).1.pos := e1 ▸ properLine_deck a4.1 m
  have hc : ProperLine (wallLines p (walls p h)).2.pos := e2 ▸ properLine_deck a4.2 m
  have hb : ProperLine (line u p (sectorField p h)).pos := e3 ▸ properLine_deck a3.line m
  have h1 : Below (wallLines p (walls p h)).1.pos (line u p (sectorField p h)).pos := by
    rw [e1, e3]; exact below_shift a4.1 a3.line c1 m
  have h2 : Below (line u p (sectorField p h)).pos (wallLines p (walls p h)).2.pos := by
    rw [e2, e3]; exact below_shift a3.line a4.2 c2 m
  have k1 : NoShare (wallLines p (walls p h)).1.pos (line u p (sectorField p h)).pos := by
    rw [e1, e3]; exact noShare_shift n1 m
  have k2 : NoShare (wallLines p (walls p h)).2.pos (line u p (sectorField p h)).pos := by
    rw [e2, e3]; exact noShare_shift n2 m
  exact ⟨fun l hl => crosses_of ha hb hc h1 h2 k1 k2 l hl.1,
    fun l j hl hj hlj => (order_of ha hb hc h1 h2 hl.1 hj.1 hlj).2⟩

end IGBlueprint.Lib.N40_4Fin
