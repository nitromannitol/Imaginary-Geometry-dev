import IGBlueprint.Lib.N42_4FinCpt
import IGBlueprint.Lib.N40_4FinVis
import IGBlueprint.Lib.N40_4FinCts

/-!
# Node 42.4: the walls and the lines of the plans in the sector

`Fct p u h`: the line of the plan `u` in the field `h` is a proper line between the two walls which has no arc on them, and its
exponential is the ray. `ae_fct`: this holds for the field on the ground sheet (from node 40.3). `ae_wls`: the walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt n40_2_rep)
open IGBlueprint.Lib.N40_3Fin (Repaired40_3 wl ae_ln ae_lines tipProps_of_proper)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls Two LineP ae_two wl_eq lineP_sheet ae_origin_line shiftStep no_arc sector_shift below_shift turned)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below below_of_up below_of_down)
open IGBlueprint.Lib.N29_2 (properLine_deck)

/-- The lower wall. -/
def lw (p : Seed) (h : PlaneField) : Passage := (wallLines p (sectorWalls p h)).1

/-- The upper wall. -/
def uw (p : Seed) (h : PlaneField) : Passage := (wallLines p (sectorWalls p h)).2

/-- The facts about the two walls. -/
structure Wls (p : Seed) (h : PlaneField) : Prop where
  two : Two (lw p h).pos (uw p h).pos
  low : LineP (lw p h)
  upp : LineP (uw p h)

/-- The facts about the line of one plan. -/
structure Fct (p : Seed) (u : StrictPlan) (h : PlaneField) : Prop where
  line : ProperLine (line u p h).pos
  lo : Below (lw p h).pos (N40_4Fin.line u p h).pos
  up : Below (N40_4Fin.line u p h).pos (uw p h).pos
  free : ∀ a b, a < b → ¬ (N40_4Fin.line u p h).pos '' Icc a b ⊆ range (lw p h).pos ∧
    ¬ (N40_4Fin.line u p h).pos '' Icc a b ⊆ range (uw p h).pos
  exp : ∀ t, Complex.exp ((N40_4Fin.line u p h).pos t) = (run u p h).e.η t

variable {p : Seed} {K : ℝ} {f g : ℝ → ℂ}

theorem deck_inj (m : ℤ) : Function.Injective (deck m) := fun a b h => by simpa [deck] using h

theorem free_deck (m : ℤ) {a b : ℝ} (h : ¬ f '' Icc a b ⊆ range g) : ¬ (deck m ∘ f) '' Icc a b ⊆ range (deck m ∘ g) := by
  rw [image_comp, range_comp, image_subset_image_iff (deck_inj m)]; exact h

theorem exp_deck (m : ℤ) (z : ℂ) : Complex.exp (deck m z) = Complex.exp z := by
  unfold deck
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨m, by unfold fullTurn; push_cast; ring⟩

/-- The walls on the ground sheet. -/
theorem ae_wls (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, Wls p (sectorField p x) := by
  filter_upwards [ae_two hp, ae_origin_line hp (π/2), ae_origin_line hp (3*π/2)] with h a1 a3 a4
  obtain ⟨m, hm⟩ := sector_shift p h
  have e1 : (lw p (sectorField p h)).pos = deck m ∘ wl p (π/2) h.rep := by
    show (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, wl_eq a3.1]; exact (a3.2 m).2
  have e2 : (uw p (sectorField p h)).pos = deck m ∘ wl p (3*π/2) h.rep := by
    show (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, wl_eq a4.1]; exact (a4.2 m).2
  refine ⟨by rw [e1, e2]; exact a1.deck_two m, ?_, ?_⟩
  · show LineP (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0)
    rw [hm, (a3.2 m).1]; exact lineP_sheet (a3.1.addIndex m) p _
  · show LineP (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0)
    rw [hm, (a4.2 m).1]; exact lineP_sheet (a4.1.addIndex m) p _

/-- **The line of a plan on the ground sheet.** -/
theorem ae_fct (h403 : Repaired40_3) (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, Fct p u (sectorField p x) ∧ ∃ m : ℤ, sectorField p x = shift x.rep (m * p.r) ∧
      run u p (sectorField p x) = turned m (run u p x.rep) ∧
      (line u p (sectorField p x)).pos = deck m ∘ (run u p x.rep).e.tipLog := by
  have hbt := h403 K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)
  have hpr := (n40_2_rep K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  filter_upwards [hbt, hpr, ae_ln n40_2_rep hp hu, ae_lines hp, no_arc hp hu, ae_origin_line hp (π/2),
    ae_origin_line hp (3*π/2), shiftStep K p u hp hu] with h a1 a2 a3 a4 a5 a6 a7 a8
  have t1 := tipProps_of_proper (a2 u rfl).2
  have b1 := a1 u rfl
  have w1 : wl p (π/2) h.rep = (originRay p (π/2) h.rep).tipLog := wl_eq a6.1
  have w2 : wl p (3*π/2) h.rep = (originRay p (3*π/2) h.rep).tipLog := wl_eq a7.1
  have c1 : Below (wl p (π/2) h.rep) (run u p h.rep).e.tipLog := below_of_up a4.1 a3.line fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).1
  have c2 : Below (run u p h.rep).e.tipLog (wl p (3*π/2) h.rep) := below_of_down a3.line a4.2 fun z hz => by
    rw [← a3.pos] at hz; exact (b1 hz).2
  obtain ⟨m, hm⟩ := sector_shift p h
  have e1 : (lw p (sectorField p h)).pos = deck m ∘ wl p (π/2) h.rep := by
    show (sheets p (π/2) (originRay p (π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w1]; exact (a6.2 m).2
  have e2 : (uw p (sectorField p h)).pos = deck m ∘ wl p (3*π/2) h.rep := by
    show (sheets p (3*π/2) (originRay p (3*π/2) (sectorField p h)).sequence 0).pos = _
    rw [hm, w2]; exact (a7.2 m).2
  have e3 : (line u p (sectorField p h)).pos = deck m ∘ (run u p h.rep).e.tipLog := by
    show (sheets p u.first (run u p (sectorField p h)).e.sequence 0).pos = _
    rw [hm, a8 m]
    have := N29_1.logLine_pos t1 m 0 ⊤ rfl p u.first
    rwa [add_zero] at this
  refine ⟨⟨e3 ▸ properLine_deck a3.line m, ?_, ?_, fun a b hab => ?_, fun t => ?_⟩, m, hm, by rw [hm]; exact a8 m, e3⟩
  · rw [e1, e3]; exact below_shift a4.1 a3.line c1 m
  · rw [e2, e3]; exact below_shift a3.line a4.2 c2 m
  · rw [e1, e2, e3]; exact ⟨free_deck m (a5 a b hab).1, free_deck m (a5 a b hab).2⟩
  · rw [e3, hm, a8 m]
    show Complex.exp (deck m _) = (run u p h.rep).e.η t
    rw [exp_deck, ← a3.pos]
    exact ((a2 u rfl).2.2.2 t).2.1

end IGBlueprint.Lib.N42_4Fin
