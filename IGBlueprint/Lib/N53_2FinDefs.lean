import IGBlueprint.OuterArcs
import IGBlueprint.Lib.N53_1FinDefs
import IGBlueprint.Lib.N50_2FinDefs
import IGBlueprint.Lib.N53_2FinDat

/-!
# Node 53.2: remaining intervals between successive tips: the statement and its steps

All objects are written for a filling `G` in place of `plainFill K`, as in `Lib/N53_1FinDefs.lean`.

`Typed`: the text of the shared repository. The only input is the last clause of 53.1, `N53_1Fin.atField`, at the filling `N36_2Fin.plainFill`.

The steps; each of them stands alone:
* `CellStep` (almost surely, for all cuts of all sections at once): the cut lies in the logarithmic plane as in `Cell`: the lifted past `T`
  is a closed set
  between the two walls, contains exactly the tails of the walls from the two feet, and its translates have the lift of the domain at zero
as a complementary
  component; the normalizing map of the half plane of the cut, taken to the logarithmic plane, is a `Flank`.
* `WallStep` (almost surely, for all sections at once): the contacts of the upper wall with the next lower wall: none for `r ≥ 2 lam`, at
  arbitrarily late
  times for `r < 2 lam`, and equality of the two lines for `r = period / 2`.
* `ViewStep` (deterministic): a marked cut with these facts has an outer view.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.ThinCut (driver feet)
export IGBlueprint.OuterView (fresh circleAt)

/-! ### The view of a cut, with the driver of the shared repository -/

/-- `OuterView.valid`, for a filling `G`. -/
def valid (G : HGraph) (o : OuterView) (c : ThinCut) :=
  N53_1Fin.valid G c ∧ feet c ∧ normalizedDisk (N53_1Fin.dom G c) o.time o.f ∧
    ContinuousOn o.f (closure disc) ∧ Continuous o.impression ∧
    o.w - o.v ∈ Icc 0 fullTurn ∧ ∀ j, circleAt o c j

/-! ### The statements -/

/-- The conclusion of 53.2 for a filling `G`. -/
def views (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) : Prop :=
  let d := N53_1Fin.lowVisits K G p z
  ∀ᵐ h ∂wpField p.r, ∀ i, h ∈ d.visited i → ∀ n, ∃ o : OuterView, valid G o (d.thinAt K h i n)

/-- **53.2 in the wording of the shared repository.** -/
def Typed : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  views K (N36_2Fin.plainFill K) p z

/-- **The input from 53.1**: its last clause, in the wording of the shared repository. -/
def Used53_1 : Prop := ∀ (K : ℝ) (p : Seed) (z : SeedList), narrow K → p.sector K → DenseRange z → (∀ i, z i ≠ 0) →
  ∀ᵐ h ∂wpField p.r, N53_1Fin.atField K (N36_2Fin.plainFill K) p z h

/-! ### The steps -/

/-- The lower wall of the sector of a cut. -/
def lo (c : ThinCut) : ℝ → ℂ := (wallLines c.p c.d).1.pos

/-- The upper wall. -/
def up (c : ThinCut) : ℝ → ℂ := (wallLines c.p c.d).2.pos

/-- **The cut in the logarithmic plane**, with the domain `U`, the lifted past `T`, and the times `l`, `h` of the feet on the two walls. -/
structure Cell (c : ThinCut) (U : Window) (T : Set ℂ) (l h : ℝ) : Prop where
  raw : Raw (lo c) (up c) T l h
  flank : Flank U (lo c) (up c) T l h (Fl c.l c.cut) (fun t => Fl c.l c.cut t) (c.newEdge .left) (c.newEdge .right)
  dom : Dom U (Ex T)
  cut : CCut c.cut (driver c)
  log : ∀ z : ℂ, 0 ≤ z.im → c.C (c.cut.hydroChart (pt z)) = pt (N29_5Fin.pk (Fl c.l c.cut z))
  trc : ∀ z : ℂ, pt (N29_5Fin.pk z) ∈ c.raw.trace ↔ z ∈ T
  one : pt 1 ∈ c.raw.trace
  neg : pt (-1) ∉ c.raw.trace
  sub : ∀ x ∈ c.raw.trace, x = pt (-1) ∨ x = pt 1 ∨ ∃ z, x = pt (N29_5Fin.pk z)

/-- **The contacts of the upper wall with the next lower wall.** -/
structure Contacts (p : Seed) (d : Walls) : Prop where
  far : p.r < 2 * lam p.q → ∀ M : ℝ, ∃ s ≥ M, ∃ t ≥ M, (wallLines p d).2.pos s = deck 1 ((wallLines p d).1.pos t)
  none : 2 * lam p.q ≤ p.r → ∀ s t : ℝ, (wallLines p d).2.pos s ≠ deck 1 ((wallLines p d).1.pos t)
  same : p.r = period p.q / 2 → ∀ j : ℤ, (wallLines p d).2.packedLine.map (packedDeck j) = (wallLines p d).1.packedLine.map (packedDeck (j + 1))

/-- **The cuts in all sections.** -/
def CellStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed), narrow K → p.sector K → ∀ᵐ x ∂wpField p.r, ∀ (n : ℤ) (u : ℂ),
  N53_1Fin.valid G ⟨K, p, shift x.rep (n * p.r), u⟩ →
    ∃ T l h, Cell ⟨K, p, shift x.rep (n * p.r), u⟩ (N53_1Fin.dom G ⟨K, p, shift x.rep (n * p.r), u⟩) T l h

/-- **The contacts of the walls in all sections.** -/
def WallStep : Prop := ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → ∀ᵐ x ∂wpField p.r, ∀ n : ℤ,
  Contacts p (sectorWalls p (shift x.rep (n * p.r)))

/-- **The outer view of a cut.** -/
def ViewStep : Prop := ∀ (G : HGraph) (c : ThinCut) (T : Set ℂ) (l h : ℝ), N53_1Fin.valid G c → Cell c (N53_1Fin.dom G c) T l h →
  Contacts c.p c.d → ∃ o : OuterView, valid G o c

/-- **The assembly.** -/
theorem assemble (h1 : CellStep) (h2 : WallStep) (h3 : ViewStep) (h4 : Used53_1) : Typed := by
  intro K p z hK hp hz h0
  filter_upwards [h1 K (N36_2Fin.plainFill K) p hK hp, h2 K p hK hp, h4 K p z hK hp hz h0] with x x1 x2 x3 i hi n
  have hv := ((x3.2 n).2.2.2 i hi).1
  obtain ⟨T, l, h, hC⟩ := x1 n _ hv
  exact h3 _ _ T l h hv hC (x2 n)

end IGBlueprint.Lib.N53_2Fin
