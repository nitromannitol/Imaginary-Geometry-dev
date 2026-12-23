import IGBlueprint.Lib.N72_7FinGeo
import IGBlueprint.Lib.N72_5FinJou

/-!
# Node 72.7, `AboveStep`: the parts

The path is cut at a rational time `v` shortly before the collision. In the domain at `v` the collision point is a point of the boundary, on a free arc beyond all marks.
`Near`: a small half disc about a point `y` of that arc, brought to the half-plane by `mE` of 72.5 and lifted to the cover. The walk of the left bank starts at the
rational point `y`, just beyond the collision point, so it needs no journey, and its boundary data are the constant `beta`: ONE program for all samples.

The parts, each a `def … : Prop` which stands alone:
* `AbvField`: near `y` the passage field is the field of the constant data, seen on a half disc; so it extends to a field in any given full set.
* `AbvSide`: the walk from `y` runs along the left bank through the start of the lap.
* `AbvTurn`: the argument of the chart which is calibrated along that walk gives the passage field the boundary value `beta`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField Calibrated mE)

/-- The boundary value of the passage field on the arc beyond the marks, on the sheet of the left bank. -/
def beta (p : ConeProfile) : ℝ := -lam (dual p.K) - p.c * lam p.K + 3 * π / 2 * chi (dual p.K)

/-- The constant boundary data. -/
def flat (p : ConeProfile) : Steps := ⟨fun _ => beta p, ∅⟩

/-- The program of one turn: the left walk. -/
def lft : BoundaryPlan := [foreverTurn Side.left.θ .left]

/-- The walk in the field `G`. -/
def wlk (p : ConeProfile) (G : HField) : Curve := (Outward.result (dual p.K) (flat p) lft G).state.past

/-- The part of the plane where the fields are compared. The half disc of `Near` has the real diameter `(-1/2, 1/2)` in this coordinate. -/
def cap : Window := hCap (1 / 4)

/-- **The chart of a small half disc** about the point `y` of the circle of the domain at the time `v`, lifted to the cover. The closed half disc has no mark and no tip
on its diameter, and its image does not touch the circle. -/
structure Near (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (y ρ : ℝ) (f : SphereMap) : Prop where
  pos : 0 < ρ
  chart : ChordChart f (f '' half) (f (pt 0)) (f pole)
  sub : f '' half ⊆ half
  inj : InjOn coneProjection (f '' half)
  cov : ∀ z ∈ closure half, coneProjection (f z) = pt (x.1.inv v (Complex.exp (Complex.I * ((y : ℂ) + ρ * mE z))))
  off : ∀ z ∈ closure half, coneProjection (f z) ∈ disc \ {pt 0}
  tip : ∀ θ ∈ Icc (y - ρ) (y + ρ), cis θ ≠ cis (x.1.W v)
  mark : ∀ θ ∈ Icc (y - ρ) (y + ρ), ∀ i : (markedWord p).Idx, cis θ ≠ cis (x.1.V i v)

/-- The path goes from the time `v` on to the point `s` of the diameter, at the collision, and this is the start of the lap: `s` lies before the centre. -/
def Lands (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (y ρ : ℝ) (f : SphereMap) (P : Sph) : Prop := ∃ s ∈ Ioo (-(1 / 2) : ℝ) 0,
  f (realPt s) = P ∧ (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s)))

/-- **The field near a free arc.** If the passage field in the chart has the boundary value `beta`, then it extends from the smaller half disc to a field in `A`, a given full
set of the constant data. -/
def AbvField : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ A : Set HField, (∀ᵐ G ∂(flat p).law, G ∈ A) → ∀ᵐ x ∂markedLaw p,
  ∀ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap) (a : ℂ → ℝ), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f → Lift H (localCoord f) a →
    boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
      ∃ G ∈ A, restrictField cap G = restrictField cap (passageField p x f a)

/-- **The walk runs along the left bank through the start of the lap.** `A` does not depend on the sample. -/
def AbvSide : Prop := ∀ p, Fit p → crit p.K < p.c → ∃ A : Set HField, (∀ᵐ G ∂(flat p).law, G ∈ A) ∧
  ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
    ∀ d : ConeCollision, Cur p S x d → ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap), (v : ℝ≥0) < T p x.1 ∧ Near p x v y ρ f ∧
        Lands p x v y ρ f d.lap.start ∧
        ∀ a, Lift H (localCoord f) a → boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) →
          ∀ G ∈ A, restrictField cap G = restrictField cap (passageField p x f a) →
            (wlk p G).Simple ∧ halfChord (wlk p G) ∧ ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, ∃ q w : ℝ, 0 ≤ q ∧ q < w ∧ w ≤ 1 ∧
              ((wlk p G).part q w).trace ⊆ pt '' Metric.ball 0 (1 / 4) ∧ ((wlk p G).part q w).map f = (banks p x .left).part l r

/-- **The turn.** The chart has an argument which gives the passage field the value `beta`, and it is the turn between any simple chord from `0` which runs along the bank
through the start of the lap, and the bank. -/
def AbvTurn : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∀ (v : ℚ≥0) (y ρ : ℚ) (f : SphereMap), (v : ℝ≥0) < T p x.1 → Near p x v y ρ f → Lands p x v y ρ f d.lap.start →
        ∃ a, Lift H (localCoord f) a ∧ boundaryValue (passageField p x f a) (Ioo (-(1 / 2)) (1 / 2)) (beta p) ∧
          ∀ R : Curve, R.Simple → halfChord R → ∀ l ∈ Ioo (0 : ℝ) t, ∀ r ∈ Ioo t 1, ∀ q w : ℝ, 0 ≤ q → q < w → w ≤ 1 →
            (R.part q w).map f = (banks p x .left).part l r → Calibrated f a (banks p x .left) R (Ioo l r) (Ioo q w)

end IGBlueprint.Lib.N72_7Fin
