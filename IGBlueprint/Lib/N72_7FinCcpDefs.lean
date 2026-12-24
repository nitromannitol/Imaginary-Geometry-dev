import IGBlueprint.Lib.N72_7FinCrtCap
import IGBlueprint.Lib.N72_7FinAbsTri
import IGBlueprint.Lib.N72_3FinLapSph

/-!
# Node 72.7, `CapStep`: the parts

The path is cut at a rational time `v` shortly before the collision `T`. In the domain at `v` the start of the lap is the last mark `corA = V_last v`: below it lies an unvisited
arc of the circle, above it the right side of the older path (the wall). At the critical weight the path from `v` to `T` is a whole chord from the tip to this point, and its left
side is the old left bank. So the parts speak of one chord and its left side, seen from the target.

The chart is explicit: `hdc` takes the half-plane to the upper half disc, `0` to `0`, the negative line to `(-1, 0)`; then `corA + ρ * hdc`, the lifted map of the domain, and `-1/z`.

* `CcpPic` (geometry): the chart has the clauses of `Corner` which do not speak of the field or the walk.
* `CcpField` (random): the field in the chart extends to a field in a given full set of the corner data. The height `h` is fixed.
* `CcpCut` (random): the path from `v` to `T` is the chord of a legal word, and what holds almost surely for each legal word holds for it.
* `CcpNear` (one word, no cone): near its start the walk from the target of the chord is the walk from the corner.
* `CcpBank` (geometry): the left side of this chord is the left bank after the start of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good i1)
open IGBlueprint.Lib.N72_5Fin (passageField mE)
open IGBlueprint.Lib.N47_2Fin.Wal (Tri)

/-! ### The chart -/

/-- The half-plane as the upper half disc: `0` to `0`, `pole` to `-1`, the negative line to `(-1, 0)`. It is `mE` after `z ↦ z / (16 - 2 z)`. -/
def hdc (z : Sph) : ℂ := mE (exchange (translate 2 (dilation 16 (exchange z))))

/-- The start of the lap in the domain at the time `v`: the last mark. -/
def corA (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) : ℝ := x.1.V (i1 p) v

/-- **The chart of the corner.** -/
def corF (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (ρ : ℝ) : SphereMap := fun z =>
  N72_3Fin.Lap.dn (N23_1.radialCoverInv x.1.W v ((corA p x v : ℂ) + ρ * hdc z))

/-- The half disc of radius `ρ` about the last mark meets no other mark and not the tip. -/
structure ArcAt (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  one : ρ < 1
  low : x.1.W v < corA p x v - ρ
  top : corA p x v + ρ < x.1.W v + 2 * π
  mark : ∀ i : (markedWord p).Idx, x.1.V i v = corA p x v ∨ x.1.V i v < corA p x v - ρ

/-- **The path from `v` to the collision goes to the last mark on the right side of `0`.** `mark`: the last mark is not cut off from `0` before the collision. (Before the last contact
with the circle on the side of the wall the path cuts it off, and is no chord to it.) `way`: at the collision `0` is still joined to the wall beyond the half disc, by a way which
avoids the path and the half disc. So the path has not come to the half disc round the other side of `0`, where the field has another sheet. -/
structure Kept (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (ρ : ℝ) : Prop where
  mark : ∀ u ∈ Ico v (T p x.1), corA p x u < x.1.W u + 2 * π
  way : ∃ z ∈ Ioo (corA p x v + ρ) (x.1.W v + 2 * π),
    cis z ∈ closure (connectedComponentIn ((x.1.rest v).dom (T p x.1 - v) \ nbh (corA p x v) ρ) 0) \ (x.1.rest v).trace (T p x.1 - v)

/-- The argument of the chart which vanishes on the negative line. There is at most one on `H`. -/
def FlatArg (Φ : SphereMap) (a : ℂ → ℝ) : Prop := Lift H (localCoord Φ) a ∧ ∀ y : ℝ, y < 0 → a y = 0 ∧ Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0)

/-- The negative line goes to an unmarked arc of the circle of the height `h`. -/
def ArcHeight (p : ConeProfile) (Φ : SphereMap) (h : ℝ) : Prop := ∀ y : ℝ, y < 0 → ∃ q : ℝ, Φ (realPt y) = realPt q ∧ ¬p.realMark q ∧ p.coverHeight q = h

/-- **The clauses of `Corner` without field and walk.** -/
structure CorPic (p : ConeProfile) (B : Curve) (t t₀ : ℝ) (Φ : SphereMap) (a : ℂ → ℝ) (h : ℝ) : Prop where
  chart : ChordChart Φ (Φ '' half) (realPt t₀) (Φ pole)
  inj : InjOn Φ (closure half)
  fin : ∀ y ∈ closure half, Φ y ≠ pole
  sub : Φ '' half ⊆ half
  cone : InjOn coneProjection (Φ '' half)
  arg : FlatArg Φ a
  arc : ArcHeight p Φ h
  wall : ∀ y : ℝ, 0 < y → Φ (realPt y) ∉ range realPt
  down : ∃ l ∈ Ioo (0 : ℝ) t, (linePiece 1 0).map Φ = B.part l t

/-! ### The chord -/

/-- From the coordinate of the corner to the outward coordinate of the chord. `τ` is the cotangent of half the angle from the last mark to the tip. -/
def kc (ρ τ : ℝ) : SphereMap := fun z =>
  let t := Complex.tan (ρ * hdc z / 2)
  pt (t / (1 - τ * t))

/-- Near `0` the outward data of the word are the two values of the corner, and the tip is not on the closed arc. -/
def CorClean (p : ConeProfile) (h : ℝ) (w : Word) (ρ τ : ℝ) : Prop :=
  (∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)) ∧
    ∀ s ∈ Ioo (-2 : ℝ) 2, s ≠ 0 → ∀ u : ℝ, kc ρ τ (realPt s) = realPt u →
      u ∉ (w.outerSteps p.K).changes ∧ (w.outerSteps p.K).value u = (cornerSteps (dual p.K) h).value s

/-- The field `F` in the coordinate of the corner is the outward field of the chord. -/
def CorReads (k ρ τ : ℝ) (F : Fld capWin) (g : HField) : Prop := ∃ b : ℂ → ℝ, Lift H (localCoord (kc ρ τ)) b ∧
  (∀ s ∈ Ioo (-2 : ℝ) 2, Tendsto b (𝓝[H] (s : ℂ)) (𝓝 0)) ∧ F = coordField capWin (localCoord (kc ρ τ)) b (chi k) (centeredOut k g)

/-- **The path from `v` to the collision is the whole chord.** -/
def Whole (p : ConeProfile) (x : DiskPair) (v : ℝ≥0) (τ : ℝ) (w : Word) (g : HField) : Prop :=
  circ (corA p x v) τ pole = cpt (x.1.W v) ∧ (x.1.rest v).arc (T p x.1 - v) = (crd p.K w g).map (circ (corA p x v) τ ∘ exchange)

/-! ### The parts -/

/-- **The picture.** For all `v` close to `T` and all small `ρ`. -/
def CcpPic : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → Good p x.1 → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t₀ : ℝ, (banks p x .left).run t = d.lap.start → d.lap.start = realPt t₀ → FreeBefore (banks p x .left) t →
      ∃ v₀ < T p x.1, ∀ v ∈ Ioo v₀ (T p x.1), ∃ ρ₀ > 0, ∀ ρ ∈ Ioo (0 : ℝ) ρ₀,
        ArcAt p x v ρ ∧ Kept p x v ρ ∧ ∃ a h, CorPic p (banks p x .left) t t₀ (corF p x v ρ) a h

/-- **The field near the corner.** One height, one full set. -/
def CcpField : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ (h : ℝ) (A : Set HField), (∀ᵐ G ∂(cornerSteps (dual p.K) h).law, G ∈ A) → ∀ᵐ x ∂markedLaw p,
  ∀ (v : ℚ≥0) (ρ : ℚ) (a : ℂ → ℝ), (v : ℝ≥0) < T p x.1 → ArcAt p x v ρ → FlatArg (corF p x v ρ) a → ArcHeight p (corF p x v ρ) h →
    ∃ G ∈ A, restrictField capWin G = restrictField capWin (passageField p x (corF p x v ρ) a)

/-- **The cut.** `Q` holds almost surely for each legal word with the data of the corner, so it holds for the word at the time `v`. -/
def CcpCut : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ (h : ℝ) (ρ : ℚ), 0 < ρ → ρ < 1 → ∀ Q : Set ((Word × ℝ) × HField), Wide p.K Q →
  (∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) → ∀ᵐ x ∂markedLaw p,
    x.1.fullFusion (markedWord p) (T p x.1) → ∀ v : ℚ≥0, (v : ℝ≥0) < T p x.1 → ArcAt p x v ρ → Kept p x v ρ → ArcHeight p (corF p x v ρ) h →
      ∃ (w : Word) (τ : ℝ) (g : HField), w.legal ∧ CorClean p h w ρ τ ∧ ((w, τ), g) ∈ Q ∧ Whole p x v τ w g ∧
        ∀ a, FlatArg (corF p x v ρ) a → CorReads (dual p.K) ρ τ (restrictField capWin (passageField p x (corF p x v ρ) a)) g

/-- **The walk near its start is read from the field there** (one word, no cone). -/
def CcpNear : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ (h : ℝ) (ρ : ℚ), 0 < ρ → ρ < 1 → ∃ A : Set HField, (∀ᵐ G ∂(cornerSteps (dual p.K) h).law, G ∈ A) ∧
  ∃ Q : Set ((Word × ℝ) × HField), Wide p.K Q ∧
    (∀ (w : Word) (τ : ℝ), w.legal → CorClean p h w ρ τ → ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Q) ∧
    ∀ (w : Word) (τ : ℝ) (g : HField), w.legal → CorClean p h w ρ τ → ((w, τ), g) ∈ Q →
      Tri (twk p.K .left ((w, τ), g)) (twk p.K .right ((w, τ), g)) (crd p.K w g) →
        ∀ G ∈ A, CorReads (dual p.K) ρ τ (restrictField capWin G) g →
          ∀ c ∈ Ioo (0 : ℝ) 1, ((twk p.K .left ((w, τ), g)).part 0 c).trace ⊆ kc ρ τ '' (pt '' Metric.ball 0 1 ∩ closure half) →
            ∃ σ ∈ Ioo (0 : ℝ) 1, ((cornerWalk (dual p.K) h G).part 0 σ).trace ⊆ pt '' Metric.ball 0 2 ∩ closure half ∧
              ((cornerWalk (dual p.K) h G).part 0 σ).map (kc ρ τ) = (twk p.K .left ((w, τ), g)).part 0 c

/-- **The left side of the chord is the left bank.** `L` is the left side of any chord which is the path from `v` to the collision. -/
def CcpBank : Prop := ∀ p, Fit p → p.c = crit p.K → ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂markedLaw p,
  x.1.fullFusion (markedWord p) (T p x.1) → Good p x.1 → shape p x (banks p x) → ∀ d : ConeCollision, Cur p S x d →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t₀ : ℝ, (banks p x .left).run t = d.lap.start → d.lap.start = realPt t₀ → FreeBefore (banks p x .left) t →
      ∃ v₀ < T p x.1, ∀ v ∈ Ioo v₀ (T p x.1), ∃ ρ₀ > 0, ∀ ρ ∈ Ioo (0 : ℝ) ρ₀, ArcAt p x v ρ → Kept p x v ρ →
        ∀ (h : ℝ) (w : Word) (τ : ℝ) (g : HField), w.legal → CorClean p h w ρ τ → Whole p x v τ w g → ∀ L R' : Curve, Tri L R' (crd p.K w g) →
          ∃ c ∈ Ioo (0 : ℝ) 1, (L.part 0 c).trace ⊆ kc ρ τ '' (pt '' Metric.ball 0 1 ∩ closure half) ∧
            ∀ (R : Curve), ∀ σ ∈ Ioo (0 : ℝ) 1, (R.part 0 σ).trace ⊆ pt '' Metric.ball 0 2 ∩ closure half → (R.part 0 σ).map (kc ρ τ) = L.part 0 c →
              ∃ r ∈ Ioo t 1, (R.part 0 σ).map (corF p x v ρ) = (banks p x .left).part t r

end IGBlueprint.Lib.N72_7Fin
