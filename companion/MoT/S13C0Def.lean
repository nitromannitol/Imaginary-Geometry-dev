import MoT.SrfCut

/-!
# 13.C0, words: walls which determine the pieces between them (text §12, set-up before 12.2; §13, first paragraph)

A piece carries times on its two walls. For arbitrary curves the domain does not determine them (a wall may
run twice around the same domain). `GoodWalls` is what is needed: each wall has, in every interval of time,
a point which it visits once only, and the two walls do not run through a common arc in opposite directions.
It holds for simple walls whose contacts have the same order on both, and for the slit plane, where both walls
are one curve which may touch itself.
-/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint

namespace MoT.S13C0

/-- In every interval of time the curve is at a point which it visits at no other time. A simple curve has this
property; a curve which touches itself has it if the times of its double points contain no interval. -/
def OnceDense (c : Curve) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b, ∀ u ∈ Icc (0 : ℝ) 1, c.run u = c.run t → u = t

/-- No arc of the curve `c` is run through by `c'` in the opposite direction. -/
def NoReverse (c c' : Curve) : Prop :=
  ∀ (a b : ℝ) (u v : ℝ → ℝ), a < b → ContinuousOn u (Ioo a b) → ContinuousOn v (Ioo a b) →
    StrictMonoOn u (Ioo a b) → StrictAntiOn v (Ioo a b) → MapsTo u (Ioo a b) (Icc 0 1) →
    MapsTo v (Ioo a b) (Icc 0 1) → ∃ x ∈ Ioo a b, c.run (u x) ≠ c'.run (v x)

/-- The two walls of a sector determine the pieces between them (`IsPiece.determined`). -/
structure GoodWalls (A : Side → Curve) : Prop where
  once : ∀ s, OnceDense (A s)
  along : NoReverse (A .left) (A .right)

/-- "Contacts on each real ray progress strictly outwards" (the clause `order` of `Weldable` and of `ChordGeom`). -/
def Outwards (c : Curve) (s : Side) : Prop :=
  ∀ a ∈ s.ray, ∀ b ∈ s.ray, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    c.run t = realPt a → c.run u = realPt b → (t < u ↔ |a| < |b|)

/-- Different beads of a chain have different labels: they are totally ordered. -/
def Labelled {X : Type} (r : RawChain X) : Prop :=
  ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j

end MoT.S13C0
