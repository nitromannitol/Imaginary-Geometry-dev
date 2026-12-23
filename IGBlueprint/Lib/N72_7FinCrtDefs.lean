import IGBlueprint.Lib.N72_7FinDefs

/-!
# Node 72.7, `CriticalStep`: the corner at the start of the lap

At the critical weight the left bank comes down a wall to a point of the circle, the start of the lap, and leaves it as the old left side. `Corner` is the picture in a small chart:
the origin goes to the point, the negative line to an unmarked arc of the circle, the positive line runs up the wall. There the field is a free field with two boundary values, and
the bank goes on as its walk from the origin.

* `cornerSteps h`: the two values. `edgeSteps h`: the same with the corner at `-1`; its walk starts on the wall, runs down to the corner, and goes on.
* `CornerStep`: the random part. The rest is not random.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (passageField)

/-- The height of the wall: seen from the walk of the angle of the left bank it is the walk itself. -/
def wallHeight (k : ℝ) : ℝ := lam k - π / 2 * chi k

/-- The value `h` on the arc and the height of the wall beyond the origin. -/
def cornerSteps (k h : ℝ) : Steps := ⟨fun y => if y < 0 then h else wallHeight k, {0}⟩

/-- The same with the corner at `-1`. -/
def edgeSteps (k h : ℝ) : Steps := ⟨fun y => if y < -1 then h else wallHeight k, {-1}⟩

/-- The walk of the left bank from the corner. -/
def cornerWalk (k h : ℝ) (G : HField) : Curve := (Outward.result k (cornerSteps k h) [foreverTurn (π / 2) .left] G).state.past

/-- The half disc of radius 2. -/
def capWin : Window := ⟨Metric.ball 0 2 ∩ H, Metric.isOpen_ball.inter N59_2Fin.isOpen_uh⟩

/-- **The corner.** `B` comes down a wall to the real point `realPt t₀` at the time `t`, and goes on as its walk. -/
structure Corner (p : ConeProfile) (S : WalkTests) (x : DiskPair) (B : Curve) (t t₀ : ℝ) (Φ : SphereMap) (U : Region) (a : ℂ → ℝ) (h : ℝ) (G : HField) : Prop where
  chart : ChordChart Φ U (realPt t₀) (Φ pole)
  inj : InjOn Φ (closure half)
  fin : ∀ y ∈ closure half, Φ y ≠ pole
  sub : U ⊆ half
  cone : InjOn coneProjection U
  lift : Lift H (localCoord Φ) a
  /-- The negative line goes to an unmarked arc of one height. -/
  arc : ∀ y : ℝ, y < 0 → ∃ q : ℝ, Φ (realPt y) = realPt q ∧ ¬p.realMark q ∧ p.coverHeight q = h
  flat : ∀ y : ℝ, y < 0 → a y = 0 ∧ Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0)
  /-- The positive line stays off the circle. -/
  wall : ∀ y : ℝ, 0 < y → Φ (realPt y) ∉ range realPt
  permits : (cornerSteps (dual p.K) h).permits (dual p.K) [foreverTurn (π / 2) .left]
  /-- The bank comes down the wall. -/
  down : ∃ l ∈ Ioo (0 : ℝ) t, (linePiece 1 0).map Φ = B.part l t
  mem : G ∈ S (cornerSteps (dual p.K) h) [foreverTurn (π / 2) .left]
  field : restrictField capWin G = restrictField capWin (passageField p x Φ a)
  /-- The bank goes on as the walk from the corner. -/
  away : ∃ σ ∈ Ioo (0 : ℝ) 1, ((cornerWalk (dual p.K) h G).part 0 σ).trace ⊆ pt '' Metric.ball 0 2 ∧
    ∃ r ∈ Ioo t 1, ((cornerWalk (dual p.K) h G).part 0 σ).map Φ = B.part t r

/-- **The corner at the start of the lap** (the random part of `CriticalStep`). `S` are the tests of the old sides, `S'` those of the walk from the corner. -/
def CornerStep : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S S' : WalkTests, Full (dual p.K) S → Full (dual p.K) S' → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start →
      ∃ t₀ : ℝ, d.lap.start = realPt t₀ ∧ ∃ Φ U a h G, Corner p S' x (banks p x .left) t t₀ Φ U a h G

end IGBlueprint.Lib.N72_7Fin
