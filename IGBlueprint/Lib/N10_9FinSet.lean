import IGBlueprint.Lib.N10_9FinOne
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.S10TestData

/-!
# Node 10.9: the good views

Four recentred curves (two middles, two shields) are good if they have none of finitely many open patterns: near
loops, returns, closeness of two curves or of a curve and a wall, small disks at the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint
open IGBlueprint.Lib.N9_4Fin (GP rd)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The curve recentred at the level `h`. -/
def zm (h : ℝ) (c : Curve) : I → Sph := fun t => dilation (Real.exp (-h)) (c.rep t)

/-- Two curves have a pair of points in `O`. -/
def Mt (f g : I → Sph) (O : Set (Sph × Sph)) : Prop := ∃ s t : I, (f s, g t) ∈ O

/-- All three points lie in `K`. -/
def OnP (K : Set Sph) : Set Tr := {x | x.1 ∈ K ∧ x.2.1 ∈ K ∧ x.2.2 ∈ K}

/-- Near loops with ends in the window `A` that stay in the window `A'`. -/
def LpP (A A' : ℝ) (ρ : ℕ → ℝ) : Set Tr := {x | x.1 ∈ Wd A ∧ x.2.2 ∈ Wd A ∧ x.2.1 ∈ Wd A' ∧
  ∃ n : ℕ, dist x.1 x.2.2 < ρ n ∧ (1 / ((n : ℝ) + 1) < dist x.1 x.2.1 ∨ 1 / ((n : ℝ) + 1) < dist x.2.2 x.2.1)}

/-- Returns at the levels of a finite list. -/
def RtP (Λ : Finset ℝ) (g : ℝ) : Set Tr := {x | ∃ ℓ ∈ Λ, x ∈ Rt ℓ g}

/-- The points of the window close to `K`. -/
def NrP (A δ : ℝ) (K : Set Sph) : Set Sph := {p | p ∈ Wd A ∧ ∃ y ∈ K, dist p y < δ}

/-- The points of the window in one of the small disks at the wall `s`. -/
def DkP (A : ℝ) (s : Side) (r : ℕ → ℝ) : Set Sph := {p | p ∈ Wd A ∧ ∃ n : ℕ, dist p (logPoint (wp s n)) < r n}

/-- Two close points in the window. -/
def PrP (A δ : ℝ) : Set (Sph × Sph) := {x | x.1 ∈ Wd A ∧ x.2 ∈ Wd (A + 1) ∧ dist x.1 x.2 < δ}

/-- The parameters of the test: windows, gap and levels of the returns, moduli of the middles and of the shields,
radii at the walls, distance of curves. -/
structure Pr where
  A : ℝ
  A' : ℝ
  g : ℝ
  Λ : Finset ℝ
  ρM : ℕ → ℝ
  ρS : ℕ → ℝ
  r : ℕ → ℝ
  δ : ℝ

structure Pr.Pos (q : Pr) : Prop where
  A : 0 < q.A
  g : 0 < q.g
  ρM : ∀ n, 0 < q.ρM n
  ρS : ∀ n, 0 < q.ρS n
  r : ∀ n, 0 < q.r n
  δ : 0 < q.δ

/-- The bad patterns of a middle. -/
def PM (q : Pr) : Set Tr := LpP q.A q.A' q.ρM ∪ RtP q.Λ q.g ∪
  OnP (NrP q.A q.δ (closure Side.left.physicalRay ∪ closure Side.right.physicalRay))

/-- The bad patterns of the shield on the side `s`; `z s`: the shield is the wall there. -/
def PS (q : Pr) (z : Side → Prop) (s : Side) : Set Tr := LpP q.A q.A' q.ρS ∪ RtP q.Λ q.g ∪
  OnP (if z s then Wd q.A \ closure s.physicalRay else NrP q.A q.δ (closure s.opp.physicalRay) ∪ DkP q.A s q.r)

/-- **The good views at the level `h`.** -/
structure Gd (q : Pr) (z : Side → Prop) (h : ℝ) (v : Visible) : Prop where
  old : ¬ Occ (zm h v.1) (PM q)
  new : ¬ Occ (zm h v.2.2) (PM q)
  shl : ∀ s : Side, ¬ Occ (zm h (s.select v.2.1.1 v.2.1.2)) (PS q z s)
  ps : ∀ s : Side, ¬ Mt (zm h v.1) (zm h (s.select v.2.1.1 v.2.1.2)) (PrP q.A q.δ)
  ns : ∀ s : Side, ¬ Mt (zm h v.2.2) (zm h (s.select v.2.1.1 v.2.1.2)) (PrP q.A q.δ)
  lr : ¬ Mt (zm h v.2.1.1) (zm h v.2.1.2) (PrP q.A q.δ)

end IGBlueprint.Lib.N10_9Fin
