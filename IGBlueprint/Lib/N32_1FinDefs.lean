import IGBlueprint.S31WindingData
import IGBlueprint.Lib.N31_6FinArm
import IGBlueprint.Lib.N31_1FinN4BHub
import IGBlueprint.Lib.N31_2FinDefs

/-!
# Node 32.1: definitions and steps

`World k e e' S`: what is used of the rays `e u` (angle `π/2`) and `e' u` (angle `-π/2`) from the points `u` of a countable
set `S`, all read from one plane field. It is symmetric in the two families (`World.swap`).
`Lt e u v`: the ray from `u` follows the lower wall of the strip about `v`, so it merges with the ray from `v` on the left.

The steps, each a `def … : Prop`; all but the last three are deterministic.
* `AntiStep`, `TransStep`: `Lt` is a strict total order (a local comparison of charts at the merger).
* `RightStep`: the other family gives the same order.
* `BetweenStep`, `FarStep`: points of any dense set lie between two seeds, and on both sides of a seed far away.
* `WindStep`, `BoundStep`: the winding of the walk, and bounded intervals.
* `BracketStep`: the points of a disc are bracketed, from the finite nets of 31.1 for the dyadic points.
* `WorldStep`, `NetsStep`: these hypotheses hold almost surely.
* `CodeStep`: the order is a Borel function of the geometries of both families.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (Nets)

/-- The path of the ray from `u`. -/
abbrev pth (e : ℂ → PlaneRay) (u : ℂ) : ℝ → ℂ := pos (e u) u

/-- The directed curve of the ray from `u`. -/
abbrev cv (e : ℂ → PlaneRay) (u : ℂ) : Curve := crv (pth e u) u

/-- The rays of two opposite angles from the points of `S`, in one plane field. -/
structure World (k : ℝ) (e e' : ℂ → PlaneRay) (S : Set ℂ) : Prop where
  flow : flowing k
  nL : ∀ u ∈ S, Nice (e u)
  nR : ∀ u ∈ S, Nice (e' u)
  alt : ∀ u ∈ S, ∃ d, Alt (e u) (e' u) d
  cL : ∀ u ∈ S, ∀ v ∈ S, ∀ s t, pth e u s = pth e v t → CR (pth e u) (pth e v) s t
  cR : ∀ u ∈ S, ∀ v ∈ S, ∀ s t, pth e' u s = pth e' v t → CR (pth e' u) (pth e' v) s t
  oL : ∀ v ∈ S, ∀ u ∈ S, ∀ s t, pth e v s = pth e' u t → NR k (hd k 0 (0 + π)) (pth e v) (pth e' u) s t
  oR : ∀ v ∈ S, ∀ u ∈ S, ∀ s t, pth e' v s = pth e u t → NR k (hd k 0 (0 + π)) (pth e' v) (pth e u) s t
  neL : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ t, pth e u t ≠ v
  neR : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ t, pth e' u t ≠ v
  mL : ∀ u ∈ S, ∀ v ∈ S, ∃ s t, Mat (pth e u) (pth e v) s t
  mR : ∀ u ∈ S, ∀ v ∈ S, ∃ s t, Mat (pth e' u) (pth e' v) s t

/-- The ray from `u` follows the wall `i` of the strip `c` about `v`. -/
def Idx (e : ℂ → PlaneRay) (c : ℤ) (u v : ℂ) (i : Fin 2) : Prop := Attached (e v) v c (cv e u) i

def Lt (e : ℂ → PlaneRay) (u v : ℂ) : Prop := u ≠ v ∧ Idx e 0 u v 0

/-- The closed walk `[u,v]` in the first family and `[v,u]` in the second one. -/
def wlk (e e' : ℂ → PlaneRay) (u v : ℂ) : Curve :=
  ((cv e u).joinPath (cv e v)).join ((cv e' v).joinPath (cv e' u))

section Steps

def AntiStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (Lt e u v ↔ ¬ Lt e v u)

def TransStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, Lt e u v → Lt e v w → Lt e u w

/-- The strips may be numbered from any wall, and exactly one wall is followed. -/
def ShiftStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
  (∀ c i, Idx e c u v i ↔ Idx e 0 u v i) ∧ ∃! i, Idx e 0 u v i

/-- The other family gives the same order. -/
def RightStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (Idx e' 0 u v 1 ↔ Lt e u v)

def BetweenStep : Prop := ∀ k e e' S, World k e e' S → ∀ A ⊆ S, Dense A → ∀ u ∈ S, ∀ v ∈ S, Lt e u v →
  ∃ w ∈ A, Lt e u w ∧ Lt e w v

def FarStep : Prop := ∀ k e e' S, World k e e' S → ∀ A ⊆ S, Dense A → ∀ v ∈ S, ∀ ρ : ℝ,
  ∃ u ∈ A, ∃ w ∈ A, ρ < ‖u‖ ∧ ρ < ‖w‖ ∧ Lt e u v ∧ Lt e v w

open scoped Classical in
def WindStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, ∀ a ∈ S, u ≠ v → u ≠ a → v ≠ a →
  a ∉ (wlk e e' u v).finiteTrace ∧ (wlk e e' u v).winds a ((if Lt e u a then 0 else 1) - if Lt e v a then 0 else 1)

def BoundStep : Prop := ∀ k e e' S, World k e e' S → ∀ u ∈ S, ∀ v ∈ S, Lt e u v →
  Bornology.IsBounded {a ∈ S | Lt e u a ∧ Lt e a v}

def BracketStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → Nets (pth e) → Nets (pth e') →
  ∀ A ⊆ S, Dense A → ∀ (o : ℂ) (t : ℝ), 0 < t →
    ∃ u ∈ A, ∃ w ∈ A, Lt e u w ∧ ∀ l ∈ S, l ∈ Metric.ball o t → Lt e u l ∧ Lt e l w

/-- The rays of the angle `θ` read from the field. -/
abbrev rays {k : ℝ} (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (h : PlaneField) : ℂ → PlaneRay := fun u => ray F θ u h

def WorldStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ S : Set ℂ, S.Countable → ∀ᵐ h ∂plaw (sd k), World k (rays F (π / 2) h) (rays F (-π / 2) h) S

def NetsStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ θ : ℝ, ∀ᵐ h ∂plaw (sd k), Nets (pth (rays F θ h))

/-- The limits of the stopped geometries. -/
def lim (Z : ℕ → OpenPath) (i : ℕ) : Curve := Classical.epsilon (directedLimit atTop (Z i))

open scoped Classical in
/-- The order read from the winding of the walks about the seeds. -/
def code (z : ℕ → ℂ) (Z Z' : ℕ → OpenPath) (i j : ℕ) : Bool :=
  decide (i ≠ j ∧ ∃ a, a ≠ i ∧ a ≠ j ∧
    (((lim Z i).joinPath (lim Z j)).join ((lim Z' j).joinPath (lim Z' i))).winds (z a) (-1))

def CodeStep : Prop := ∀ z : ℕ → ℂ, Measurable fun q : (ℕ → OpenPath) × (ℕ → OpenPath) => code z q.1 q.2

end Steps

end IGBlueprint.Lib.N32_1Fin
