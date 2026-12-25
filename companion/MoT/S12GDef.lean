import IGBlueprint.Pockets

/-!
# 12-G, words: geometry of a forced chord and of its components (text §12, "Geometry and local removability")

`c` is a chord of the half-plane from `0` to `∞`. A component of `ℍ \ c` is described by a pocket
`p` of the library (`p.ofChord c`): its side `p.side`, the times `p.first < p.last` at which `c`
opens and closes it, a chart `p.chart` from the closed half-plane, a homeomorphism onto the closure
of the component, which takes `0, ∞` to the two marks `c (p.first)`, `c (p.last)`, one ray to the
open real interval `p.base` and the other ray to the open arc of `c` between the two times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint

namespace MoT.S12G

/-- `A` is a component of `ℍ \ c` on the side `s` of the chord `c`. -/
def OnSide (c : Curve) (s : Side) (A : Set ℂ) : Prop :=
  ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ A = points p.dom

/-- The shape of one component: a Jordan domain, whose boundary is the arc of `c` from its first to
its last point (two distinct marks) and a closed real interval on its side, possibly unbounded. -/
structure PocketShape (c : Curve) (p : Pocket) : Prop where
  jordan : JordanDisk (onSphere p.dom)
  /-- `c` is on the closure of the component exactly from the first to the last time. -/
  times : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure (onSphere p.dom) ↔ t ∈ Icc p.first p.last
  marks : c.run p.first ≠ c.run p.last
  front : frontier (onSphere p.dom) = c.run '' Icc p.first p.last ∪ closure p.base
  /-- The real interval `[x, ∞]` or `[x, y]`, with the distances from `0` measured on the side. -/
  interval : ∃ x : ℝ, 0 ≤ p.side.sign * x ∧ c.run p.first = realPt x ∧
    ((p.last = 1 ∧ p.base = realPt '' {z | p.side.sign * x < p.side.sign * z} ∧
        closure p.base = insert pole (realPt '' {z | p.side.sign * x ≤ p.side.sign * z})) ∨
      (p.last < 1 ∧ ∃ y : ℝ, p.side.sign * x < p.side.sign * y ∧ c.run p.last = realPt y ∧
        p.base = realPt '' {z | p.side.sign * x < p.side.sign * z ∧
          p.side.sign * z < p.side.sign * y} ∧
        closure p.base = realPt '' {z | p.side.sign * x ≤ p.side.sign * z ∧
          p.side.sign * z ≤ p.side.sign * y}))

/-- **Geometry of a chord** with weight `w s` on the side `s`. All clauses are for both sides. -/
structure ChordGeom (k : ℝ) (w : Side → ℝ) (c : Curve) : Prop where
  simple : c.Simple
  /-- from `0` to `∞` in the closed half-plane -/
  chord : halfChord c
  null : volume c.realTrace = 0
  /-- Contacts with a ray are visited in the order of their distance from `0`. -/
  order : ∀ s : Side, ∀ x ∈ s.ray, ∀ y ∈ s.ray, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    c.run t = realPt x → c.run u = realPt y → (t < u ↔ |x| < |y|)
  pocket : ∀ A, IsComp (H \ c.finiteTrace) A → ∃ p : Pocket, p.ofChord c ∧ A = points p.dom
  shape : ∀ p : Pocket, p.ofChord c → PocketShape c p
  /-- The component determines its side and its two times. -/
  same : ∀ p q : Pocket, p.ofChord c → q.ofChord c → p.dom = q.dom →
    p.side = q.side ∧ p.first = q.first ∧ p.last = q.last
  /-- Two components on one side have disjoint time intervals. -/
  apart : ∀ p q : Pocket, p.ofChord c → q.ofChord c → p.side = q.side → p.dom ≠ q.dom →
    p.last ≤ q.first ∨ q.last ≤ p.first
  /-- The open real intervals of the components leave exactly the contacts uncovered on the ray. -/
  cover : ∀ s : Side, (⋃ p : Pocket, ⋃ _ : p.ofChord c ∧ p.side = s, p.base) =
    s.physicalRay \ c.trace
  /-- Weight at least `k/2 - 2`: no contact, one component, whose real interval is the ray. -/
  one : ∀ s : Side, avoid k ≤ w s → Disjoint c.trace s.physicalRay ∧ (∃! A, OnSide c s A) ∧
    ∀ p : Pocket, p.ofChord c → p.side = s →
      p.first = 0 ∧ p.last = 1 ∧ p.base = s.physicalRay
  /-- Weight below `k/2 - 2`: infinitely many components, each bounded and away from `0`;
  contacts accumulate at `0` and at `∞`. -/
  many : ∀ s : Side, w s < avoid k → {A | OnSide c s A}.Infinite ∧
    (∀ p : Pocket, p.ofChord c → p.side = s → 0 < p.first ∧ p.last < 1 ∧
      Bornology.IsBounded (points p.dom) ∧ (0 : ℂ) ∉ closure (points p.dom)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace) ∧
    ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace
  /-- Only finitely many components have spherical diameter above `δ`. -/
  small : ∀ δ : ℝ, 0 < δ →
    {A | IsComp (H \ c.finiteTrace) A ∧ δ < sDiam (pt '' A)}.Finite

end MoT.S12G
