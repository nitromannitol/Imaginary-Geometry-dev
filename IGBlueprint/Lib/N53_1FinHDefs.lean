import IGBlueprint.Lib.N53_1FinDefs
import IGBlueprint.Lib.N53_1FinHTai

/-!
# Node 53.1: the two steps about the arms in the logarithmic plane

`HitStep` and `OrderStep` do not follow from `ArmStep`, which speaks of the arms in the plane only. They are proved from:
* `LandStep`: the arms of a label in the band end on the two walls of the band, arm 1 on the lower wall and arm 2 on the upper wall.
* `SideStep`: in the logarithmic plane the past of a label is bounded by the two arms, and lies to the left of arm 1 and to the right of arm 2.

The left bank of a simple arc `e` is the positive half-line in the chart `e.slitChart`, as in `Curve.bankMark`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The first arm ends on the lower wall and the second arm on the upper wall. (`Tl x f t σ`: from the time `t` on, `x s = f (σ s)` with a continuous
increasing clock `σ` which tends to infinity.) -/
def Land (p : Seed) (g : PlaneField) (u : ℂ) : Prop :=
  (∃ t ≥ 0, ∃ σ, Tl (regularArms p g u).1.u (wallLines p (sectorWalls p g)).1.pos t σ) ∧
  ∃ t ≥ 0, ∃ σ, Tl (regularArms p g u).2.u (wallLines p (sectorWalls p g)).2.pos t σ

/-- **The arms of a label in the band end on its two walls.** -/
def LandStep : Prop := ∀ (K : ℝ) (p : Seed) (v : ℂ), narrow K → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  deck j v.log ∈ sectorInterior p (sectorWalls p (shift h.rep (n * p.r))) → Land p (shift h.rep (n * p.r)) (deck j v.log)

/-- The points of an arm in the logarithmic plane. -/
def armPts (a : OffRay) : Set ℂ := a.u '' Ici 0

/-- The half disk of radius `r` at the point `x` of the bank of `e`. -/
def bankDisk (e : Curve) (x r : ℝ) : Set Sph := (fun z : ℂ => e.slitChart (pt (z + x))) '' halfDisk r

/-- A half disk at a bank of a simple piece of the path `a` which does not meet `B` is in `P` exactly if the bank has the sign `s`. -/
def BankSide (a : OffRay) (B P : Set ℂ) (s : ℝ) : Prop := ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → InjOn a.u (Icc t₁ t₂) → ∀ x r : ℝ, 0 < r → r < |x| →
  bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' Bᶜ → (bankDisk (N28_2Fin.arc a.u t₁ t₂) x r ⊆ pt '' P ↔ 0 < s * x)

/-- The set `P` is bounded by the two paths, to the left of `a` and to the right of `b`. -/
structure Between (a b : OffRay) (P : Set ℂ) : Prop where
  bdry : frontier P ⊆ armPts a ∪ armPts b
  arms : armPts a ∪ armPts b ⊆ P
  left : BankSide a (armPts a ∪ armPts b) P 1
  right : BankSide b (armPts a ∪ armPts b) P (-1)

/-- The past of the point `u` in the logarithmic plane. -/
def pastSet (Y : Curve) (u : ℂ) : Set ℂ := {z | packed z ∈ (Y.through {packed u}).trace}

/-- **The past of a label lies between its two arms**, in the logarithmic plane. -/
def SideStep : Prop := ∀ (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ), Inp K G → p.sector K → v ≠ 0 → ∀ᵐ h ∂wpField p.r, ∀ n j : ℤ,
  let g := shift h.rep (n * p.r)
  let u := deck j v.log
  u ∈ sectorInterior p (sectorWalls p g) → Between (regularArms p g u).1 (regularArms p g u).2 (pastSet (lowInterpolation K G p g) u)

end IGBlueprint.Lib.N53_1Fin
