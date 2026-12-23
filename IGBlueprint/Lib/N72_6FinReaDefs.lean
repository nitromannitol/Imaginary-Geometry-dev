import IGBlueprint.Lib.N72_6FinPts
import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N66_1FinRVal

/-!
# Node 72.6, `ReadStep`: the pieces

The outward field in a cell is the passage field of 72.5 in the chart of the cell. So the heights near a bank come from a single walk which passes there.

* `Clear`: `Passes` of 72.5 with one more clause: near the piece the domain of the walk has no boundary but the real line. Without it the walk could run along a
  slit, and then it says nothing about the other side of the slit.
* `ClearAt`: off countably many times each bank follows such a walk. For the banks of 72.6 this is what the proofs of 72.5, 72.7 and 72.8 construct.
* `goodWalk`, `WalkStep`: what is used of one single walk, and that it holds almost surely in the own field of the walk.
* `CarryStep` (not random): from the walk to the cells.
* `GenStep`: the heights on the traced intervals, from the values of the field on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_5Fin (passageField SecantLift Calibrated)
open IGBlueprint.Lib.N62_8Fin (Banked)

/-- `N72_5Fin.Passes` with the clause that the real points near the piece go to the boundary of the half-plane. -/
def Clear (p : ConeProfile) (T : WalkTests) (x : DiskPair) (θ : ℝ) (B : Curve) (l r : ℝ) : Prop :=
  ∃ (U : Region) (f : SphereMap) (a : ℂ → ℝ) (b : Steps) (u : BoundaryPlan)
    (O : Region) (V : Window) (G : HField),
    ChordChart f U (f (pt 0)) (f pole) ∧ U ⊆ half ∧ InjOn coneProjection U ∧
    Lift H (localCoord f) a ∧ b.valid ∧ u.valid ∧ b.permits (dual p.K) u ∧
    (∀ y ∉ b.changes, ∀ t : ℝ, f (realPt y) = realPt t → ¬p.realMark t →
      Tendsto a (𝓝[H] (y : ℂ)) (𝓝 (a y)) ∧ b.value y = p.coverHeight t-chi (dual p.K)*a y) ∧
    (∀ y t : ℝ, f (realPt y) = realPt t → p.realMark t → y ∈ b.changes) ∧
    (∀ y : ℝ, realPt y ∈ O → f (realPt y) ∈ frontier half) ∧
    IsOpen O ∧ onSphere V = O ∩ half ∧ G ∈ T b u ∧
    restrictField V G = restrictField V (passageField p x f a) ∧
    ∃ n < u.length, (∀ i ∈ u.drop n, i.θ = θ-π) ∧
      let R := (Outward.result (dual p.K) b u G).state.past
      let C := (Outward.result (dual p.K) b (u.take n) G).state.past
      ∃ c ∈ unitInterval, ∃ q ∈ Icc c 1, ∃ w ∈ Icc q 1, R.part 0 c = C ∧
        (R.part q w).trace ⊆ O ∧ (R.part q w).map f = B.part l r ∧
        Calibrated f a B R (Ioo l r) (Ioo q w)

/-- **Off countably many times each bank follows a clear walk of its angle.** -/
def ClearAt (p : ConeProfile) : Prop := ∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p, ∀ s : Side,
  ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ E → ∃ l ∈ Ioo (0 : ℝ) t, ∃ r ∈ Ioo t 1, Clear p T x (s.θ+π) (banks p x s) l r

/-- The curve in the plane. -/
def crv (R : Curve) (t : ℝ) : ℂ := value (R.run t)

/-- **What is used of one walk** `R` of the field `G`. If it moves at all it is simple. Let its last part, after the time `c`, have the angle `θ`. Off countably many
times, over the half-plane the field has the flow line heights on both sides, for the normalised secants, without extra turns; and at a real contact which is not in the
interior of a line piece the field has one value in each half disc along the walk. -/
def goodWalk (k : ℝ) : WalkTests := fun b u => {G |
  let R := (Outward.result k b u G).state.past
  ((∃ t ∈ Icc (0 : ℝ) 1, R.run t ≠ R.run 0) → R.Simple) ∧
  ∀ n < u.length, ∀ θ : ℝ, (∀ i ∈ u.drop n, i.θ = θ) →
  ∀ c ∈ unitInterval, R.part 0 c = (Outward.result k b (u.take n) G).state.past → R.Simple → ∀ β, SecantLift R β →
    ∃ E : Set ℝ, E.Countable ∧ ∀ v ∈ Ioo c 1, v ∉ E →
      (R.run v ∈ half → Banked k G ⟨Ioo 0 1, crv R, β, -θ * chi k⟩ v) ∧
      (R.run v ∈ range realPt → v ∉ interior {o | R.run o ∈ range realPt} → ∀ Ξ A r σ κ, N66_1Fin.Disc (crv R) v Ξ A r σ κ →
        ∃ h, ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Ξ A (chi k) G) (Ioo (-r') r') h)}

/-- **One walk almost surely is good.** -/
def WalkStep : Prop := ∀ K : ℝ, 4 < K → Full (dual K) (goodWalk (dual K))

/-- **From the walk to the cells** (not random). At all but countably many times of the piece, in each cell of the band: over the half-plane the field has the value of
the side; at a contact which is not traced it has one value. -/
def CarryStep : Prop := ∀ p : ConeProfile, p.good → ∀ (x : DiskPair) (Z : BankPair), shape p x Z → ∀ (s : Side) (l r : ℝ), 0 < l → l < r → r < 1 →
  Clear p (goodWalk (dual p.K)) x (s.θ+π) (Z s) l r → ∃ E : Set ℝ, E.Countable ∧ ∀ C ∈ Z.disks, ∀ d : RoundCell, Cell p Z C d →
    ∀ y ∈ s.ray, ∀ t ∈ Ioo l r, t ∉ E → (Z s).run t = d.f (realPt y) →
      (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)) ∧
      (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)

/-- **The heights on the traced intervals.** -/
def GenStep : Prop := ∀ p : ConeProfile, p.good → ∀ᵐ x ∂markedLaw p, ∀ Z, shape p x Z → ∀ C ∈ Z.disks, ∀ d : RoundCell, Z.fits C d.f → d.grounded Z →
  ∀ y ∈ ConeProfile.cellGenuine d, ∀ t : ℝ, d.f (realPt y) = realPt t → ¬p.realMark t → Tendsto d.arg (𝓝[H] (y : ℂ)) (𝓝 (d.arg y)) →
    ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (p.coverHeight t - chi (dual p.K) * d.arg y)

/-- `ReadStep` for one profile. -/
def ReadAt (p : ConeProfile) : Prop :=
  ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∀ d, Cell p (banks p x) C d → N66_1Fin.Heights d.b (outC p d x)

end IGBlueprint.Lib.N72_6Fin
