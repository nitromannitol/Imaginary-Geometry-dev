import MoT.ForCut

/-!
# Piece 28.K1, words: crossings of the pieces, one lift with its two walls

Text: `paper/parts/42-general.tex`, proof of Theorem 28.2. The word for a wall is `For.IsConeWall`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28K1

open MoT.For

/-- `b` is the part of the curve `c` which runs through the piece `p`, read in the chart of `p`: a chord from `0` to `∞`. These are the
words of `For.IsMiddle`. -/
def IsCrossing (p : Piece) (c b : Curve) : Prop := IsChord half (pt 0) pole b ∧ b.map p.F = c.inBlock p.U

/-- The part of `c` in the piece `p`, in the chart (unique where it is used: `ChordsIn`). -/
def crossing (p : Piece) (c : Curve) : Curve := Classical.epsilon (IsCrossing p c)

/-- Under the law `ν` the curve crosses every piece of the sector with the walls `A` once, and its parts in different pieces, read in *any*
charts of the pieces, are independent chords with law `μ`. -/
def ChordsIn (A : Side → Curve) (μ : Measure Curve) (ν : Measure Curve) : Prop :=
  (∀ᵐ c ∂ν, ∀ p, IsPiece planeRegion A p → ∃! b, IsCrossing p c b) ∧
  (∀ p, IsPiece planeRegion A p → HasLawOn ν (crossing p) μ) ∧
  ∀ (n : ℕ) (p : Fin n → Piece), (∀ i, IsPiece planeRegion A (p i)) → Function.Injective (fun i => (p i).U) →
    iIndepFun (fun i => crossing (p i)) ν

/-- The closed set below the left line and above the right line, without the lines: the open band between the two walls of one lift. -/
def band (ℓ : ℝ → ℂ) (v : Side → ℝ → ℂ) : Set ℂ := {z | ∀ s, z ∉ beyond ℓ s ∧ z ∉ v s '' Ioo 0 1}

/-- The projection of the logarithmic plane. -/
def proj (z : ℂ) : Sph := pt (Complex.exp z)

/-- **One lift `ℓ` of the curve `c` with its two walls.** `v .left` and `v .right` are simple proper lines, lifts of the two projected walls,
and bound the unbounded components of the complement of the *same* lift. The components between them are bounded and project
injectively and disjointly; they are exactly the pieces of the sector `coneMid`. -/
structure OneLift (c : Curve) (ℓ : ℝ → ℂ) (v : Side → ℝ → ℂ) : Prop where
  lift : IsLift c ℓ
  wall : ∀ s, IsLift (coneWall c s) (v s)
  simple : ∀ s, InjOn (v s) (Ioo 0 1)
  start : ∀ s, Tendsto (fun t => (v s t).re) (𝓝[>] 0) atBot
  finish : ∀ s, Tendsto (fun t => (v s t).re) (𝓝[<] 1) atTop
  frontier : ∀ s, _root_.frontier (beyond ℓ s) = v s '' Ioo 0 1
  /-- all other components of the complement of the lift are bounded and lie between the walls -/
  bounded : ∀ U, IsComp (ℓ '' Ioo 0 1)ᶜ U → (∀ s, U ≠ beyond ℓ s) → Bornology.IsBounded U ∧ U ⊆ band ℓ v
  /-- the band projects injectively: its components project injectively and to disjoint sets -/
  inj : InjOn proj (band ℓ v)
  /-- the components of the band are bounded; their projections are the pieces between the walls -/
  comp : ∀ U, IsComp (band ℓ v) U → Bornology.IsBounded U ∧ ∃ p, IsPiece planeRegion (coneWall c) p ∧ p.U = proj '' U
  piece : ∀ p, IsPiece planeRegion (coneWall c) p → ∃ U, IsComp (band ℓ v) U ∧ p.U = proj '' U

/-- **The two walls and the pieces, for one curve.** -/
structure ConeCut (c : Curve) : Prop where
  walls : ∀ s, ∃! w, IsConeWall c s w
  cover : ∃ ℓ v, OneLift c ℓ v
  /-- the curve crosses every piece between the walls once -/
  cross : ∀ p, IsPiece planeRegion (coneWall c) p → ∃! b, IsCrossing p c b
  /-- the pieces have one order: on the left wall, on the right wall, along the curve -/
  order : ∀ p p', IsPiece planeRegion (coneWall c) p → IsPiece planeRegion (coneWall c) p' →
    (p.a .left < p'.a .left ↔ p.a .right < p'.a .right) ∧ (p.a .left < p'.a .left ↔ c.lastIn p.U ≤ c.firstIn p'.U)
  /-- every component of the complement of the two walls is a piece between the walls or a piece of the background -/
  mid_or_rest : ∀ U, IsComp (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace)) U →
    (∃ p, IsPiece planeRegion (coneWall c) p ∧ p.U = U) ∨
      ∃ p, IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p ∧ p.U = U
  /-- the pieces of the background are such components, and none of them is a piece between the walls -/
  rest : ∀ p, IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p →
    IsComp (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace)) p.U ∧
      ∀ p', IsPiece planeRegion (coneWall c) p' → p'.U ≠ p.U

end MoT.S28K1
