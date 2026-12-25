import MoT.ForCut

/-!
# Piece 28.C1, words: the shape of the two walls, the second wall given the first, the critical pieces

The walls `wall c .left`, `wall c .right` of `ForCut` run from `0` to `∞`, as the counterflow line `c` does. The text gives their laws
as seen from `∞`: `changeEnds w` is the reversed curve in the chart `z ↦ -1/z`. In this chart the left wall is the right one of the two
flow lines, and conversely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C1

open MoT.For

/-- The two walls of a counterflow line. -/
def bothWalls (c : Curve) : Curve × Curve := (wall c .left, wall c .right)

/-- A pair of walls as a family over the sides (the form used by `IsPiece`). -/
def pair (a : Curve × Curve) (s : Side) : Curve := s.select a.1 a.2

/-- The part of `c` in the piece `p`, from the first to the last visit, read in the chart of the piece. -/
def pieceRead (p : Piece) (c : Curve) : Curve := (c.inBlock p.U).map (InverseOn p.F (closure half))

/-- **The shape of a counterflow line `c` with its two walls** (text 28.1, "Here are the geometric inputs"). -/
structure WallShape (c : Curve) : Prop where
  /-- the walls exist: simple curves from `0` to `∞` -/
  isWall : ∀ s, IsWall c s (wall c s)
  /-- and are unique -/
  unique : ∀ s w, IsWall c s w → w = wall c s
  /-- "the extended walks are proper simple lines contained in the extended range" -/
  inside : ∀ s, (wall c s).trace ⊆ c.trace
  /-- "which lies in their closed band": outside the wall of side `s` there is no point of `c`, so none of the other wall -/
  outside : ∀ s U, Outer (wall c s) s U → Disjoint U c.trace
  /-- the complete statement of the library on order, contacts and traversals, as seen from `∞` -/
  order : frontierOrder (changeEnds (wall c .right)) (changeEnds (wall c .left)) (c.map exchange)
  /-- every component off the walls lies outside one of them, or it is a piece of the middle -/
  comps : ∀ U, IsComp (half \ ((wall c .left).trace ∪ (wall c .right).trace)) U →
    (∃ s, Outer c s U) ∨ ∃ p, IsPiece half (wall c) p ∧ p.U = U
  /-- `c` runs through each piece from its opening to its closing point, and stays in its closure -/
  through : ∀ p, IsPiece half (wall c) p → c.firstIn p.U < c.lastIn p.U ∧ (c.inBlock p.U).start = p.F (pt 0) ∧
    (c.inBlock p.U).finish = p.F pole ∧ (c.inBlock p.U).trace ⊆ closure p.U
  /-- the pieces are run through one after the other, in the order in which they lie along both walls -/
  ordered : ∀ p q, IsPiece half (wall c) p → IsPiece half (wall c) q → p.U ≠ q.U →
    (c.lastIn p.U ≤ c.firstIn q.U ∧ ∀ s, p.b s ≤ q.a s) ∨ (c.lastIn q.U ≤ c.firstIn p.U ∧ ∀ s, q.b s ≤ p.a s)
  /-- "these traversals determine the full curve by continuity on their dense time union" -/
  dense : ∀ t u : ℝ, 0 ≤ t → t < u → u ≤ 1 →
    ∃ p, IsPiece half (wall c) p ∧ (Ioo t u ∩ Ioo (c.firstIn p.U) (c.lastIn p.U)).Nonempty

/-- **The law `μ` of the second flow line given the first one `A`**, on the side `s` of `A`: in every component of this side it is a
chordal `SLE_k(a;b)`, independently, and it follows `A` along the rest. -/
def SecondWall (k a b : ℝ) (s : Side) (A : Curve) (μ : Measure Curve) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ y ∂μ, Pasted A y s) ∧
    (∀ p : Pocket, p.ofChord A → p.side = s → HasLawOn μ p.branch (adjLaw k a b)) ∧
    Across μ (fun p => p.ofChord A ∧ p.side = s) Pocket.branch

/-- **The law `μ` of the counterflow line given its walls `a`**: its parts in the pieces between the walls, read from the opening to
the closing point, are independent critical chords `SLE_K(K/2-4; K/2-4)`. -/
def CriticalBetween (K : ℝ) (a : Curve × Curve) (μ : Measure Curve) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ p, IsPiece half (pair a) p → HasLawOn μ (pieceRead p) (critical K) ∧
      ∀ᵐ c ∂μ, IsChord half (pt 0) pole (pieceRead p c) ∧ (pieceRead p c).map p.F = c.inBlock p.U) ∧
    ∀ (n : ℕ) (f : Fin n → Piece), Function.Injective (fun i => (f i).U) → (∀ i, IsPiece half (pair a) (f i)) →
      iIndepFun (fun i => pieceRead (f i)) μ

end MoT.S28C1
