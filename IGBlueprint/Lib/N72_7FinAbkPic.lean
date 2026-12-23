import IGBlueprint.Lib.N72_7FinAbkMov
import IGBlueprint.Lib.N72_7FinAbnDefs
import IGBlueprint.Lib.N72_3FinLapSph

/-!
# Node 72.7, `AbsBankN`: the open part, in the angle coordinate at the time `v`

At a late time `v` the collision point has the angle `α`. `AbkPic`: for `y` just beyond `α` the path from `v` up to the time when `y` is cut off, and the left bank near the start
of the lap, are as in `PicD`, as close to `α` as one likes. No word, no field, no chord, no chart of `Near`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_3Fin.Lap (dn)
open IGBlueprint.Lib.N23_1 (radialCoverInv)

namespace Abk

/-- The angle coordinate of the closed disc. -/
def ex : SphereMap := fun z => pt (Complex.exp (Complex.I * value z))

/-- A half disc about the angle `α`. -/
def hb (α ε : ℝ) : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ < ε}

/-- The angle `α` of the collision point at the time `v`: beyond all marks, not on the circle, and on the sheet of the lap. -/
structure Ang (p : ConeProfile) (x : DiskPair) (P : Sph) (v : ℝ≥0) (α : ℝ) : Prop where
  lt : v < T p x.1
  mem : α ∈ Ioo (x.1.W v) (x.1.W v + 2 * π)
  mark : ∀ i : (markedWord p).Idx, x.1.W v < x.1.V i v ∧ x.1.V i v < α
  tip : (x.1.rest v).tip (T p x.1 - v) = cis α
  lap : dn (radialCoverInv x.1.W v α) = P
  up : 0 < (radialCoverInv x.1.W v α).im

/-- **The picture at the angle `α`.** `s` is the time when `y` is cut off from `0`; `C` is the left bank on both sides of the start of the lap, in the angle coordinate. -/
structure Pkt (p : ConeProfile) (x : DiskPair) (t : ℝ) (v : ℝ≥0) (α ε₀ z₀ ε y : ℝ) (s : ℝ≥0) (l r : ℝ) (C : Curve) (O : Set Sph) : Prop where
  before_cut : ∀ s' < s, cis y ∈ closure ((x.1.rest v).dom s')
  free : cis z₀ ∈ closure (connectedComponentIn ((x.1.rest v).dom s \ (fun ζ : ℂ => Complex.exp (Complex.I * ζ)) '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ - α‖ ≤ ε₀}) 0) \ (x.1.rest v).trace s
  before : l ∈ Ioo (0 : ℝ) t
  after : r ∈ Ioo t 1
  simple : C.Simple
  sub : C.trace ⊆ hb α ε
  bank : C.map (fun z => dn (radialCoverInv x.1.W v (value z))) = (banks p x .left).part l r
  pic : PicD (x.1.W v) y ((x.1.rest v).arc s) (ex '' hb α ε) (C.map ex) O

end Abk

/-- **The open part of `AbsBankN`**: the path and the left bank near the collision point. -/
def AbkPic : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ v₁ < T p x.1, ∀ (v : ℚ≥0) (α : ℝ), v₁ < v → Abk.Ang p x d.lap.start v α →
        ∃ ε₀ > 0, ∃ z₀ ∈ Ioo (α + ε₀) (x.1.W v + 2 * π), ∀ ε > 0, ∃ y₁ > α, ∀ y : ℚ, α < y → (y : ℝ) < y₁ →
          ∃ (s : ℝ≥0) (l r : ℝ) (C : Curve) (O : Set Sph), Abk.Pkt p x t v α ε₀ z₀ ε y s l r C O

end IGBlueprint.Lib.N72_7Fin
