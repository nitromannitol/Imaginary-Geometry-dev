import IGBlueprint.Lib.N72_8FinGo
import IGBlueprint.Lib.N62_8FinStRes

/-!
# Node 72.8, `GoInner`: the pieces

`Ride`: near its time `t` the curve `A` is the conformal image of a piece of ONE strand `X`, on both sides of `t`, and at almost every capacity time of the piece the
restart of the strand is a sample of a fixed carrier. `RideStep` (random, one single walk): almost surely a walk with an arbitrary plan has this at all its times over the
half-plane after the first turns. `TwinStep` (not random): two curves with a common past and with rides at its end go on together.
`N72_8FinGoiAsm`: `GoInner` from the two pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Goi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads later)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

/-- **Near its time `t` the curve `A` rides on the strand `X`** of the word `v` in the field `h`. The clock `κ` sends the capacity times in `[s₀ - ε, s₀ + ε]` to times of `A`,
with `κ s₀ = t`. The map `φ` is conformal on the disc of radius `ρ` about the point of the strand at the time `s₀`, which is in the open half-plane; the strand stays in this
disc, and `φ` sends it to `A`. The field `h` is the field `g` in the map `φ`, with the angle `θ`. At almost every time of the piece the rest of the strand, with its word and
its field, is a sample in `C`. -/
structure Ride (C : Set Sample) (k θ : ℝ) {W : Window} (g : Fld W) (A : Curve) (t : ℝ) (v : Word) (X : Stage) (h : HField) (φ : ℂ → ℂ) (a : ℂ → ℝ)
    (s₀ ρ ε : ℝ) (κ : ℝ → ℝ) : Prop where
  ready : v.ready
  reg : Reg v X
  rad : 0 < ρ
  eps : 0 < ε
  low : ε < s₀
  high : ENNReal.ofReal (s₀ + ε) < X.life
  good : ∀ᵐ s : ℝ, s ∈ Ioo (s₀ - ε) (s₀ + ε) → Rst X (later X v s.toNNReal) s.toNNReal ∧
    (X.reword v s.toNNReal, (X.liftedFuture s.toNNReal, X.active k h s.toNNReal)) ∈ C
  up : ball (X.η s₀.toNNReal) ρ ⊆ H
  diff : DifferentiableOn ℂ φ (ball (X.η s₀.toNNReal) ρ)
  inj : InjOn φ (ball (X.η s₀.toNNReal) ρ)
  maps : MapsTo φ (ball (X.η s₀.toNNReal) ρ) (points W)
  lift : Lift (ball (X.η s₀.toNNReal) ρ) φ a
  fld : restrictField (win (ball (X.η s₀.toNNReal) ρ)) h = shift (coordField (win (ball (X.η s₀.toNNReal) ρ)) φ a (chi k) g) (θ * chi k)
  cont : ContinuousOn κ (Icc (s₀ - ε) (s₀ + ε))
  mono : StrictMonoOn κ (Icc (s₀ - ε) (s₀ + ε))
  mem : MapsTo κ (Icc (s₀ - ε) (s₀ + ε)) (Ioo 0 1)
  at_ : κ s₀ = t
  run : ∀ s ∈ Icc (s₀ - ε) (s₀ + ε), X.η s.toNNReal ∈ ball (X.η s₀.toNNReal) ρ ∧ A.run (κ s) = pt (φ (X.η s.toNNReal))

/-- There is a ride at the time `t`. -/
def Rides (C : Set Sample) (k θ : ℝ) {W : Window} (g : Fld W) (A : Curve) (t : ℝ) : Prop :=
  ∃ v X h φ a s₀ ρ ε κ, Ride C k θ g A t v X h φ a s₀ ρ ε κ

/-- **The test.** Let the walk be simple and let its last turns, after the first `n`, have the angle `θ`. The first `n` turns end at the time `c`. Then the walk rides on one strand
near each later time at which it is over the open half-plane. There is no exceptional time. -/
def rideWalk (C : Set Sample) (k : ℝ) : WalkTests := fun b u => {G |
  let R := (Outward.result k b u G).state.past
  R.Simple → ∀ n < u.length, ∀ θ : ℝ, (∀ i ∈ u.drop n, i.θ = θ) → ∀ c ∈ unitInterval, R.part 0 c = (Outward.result k b (u.take n) G).state.past →
    ∀ v ∈ Ioo c 1, R.run v ∈ half → Rides C k θ G R v}

/-- **Piece 1 (random, one single walk).** -/
def RideStep : Prop := ∀ K : ℝ, 4 < K → ∀ C : Set Sample, Carrier (dual K) C → Rigid (dual K) C → (∀ p ∈ C, Reads (dual K) p.1 p.2.2) →
  Full (dual K) (rideWalk C (dual K))

/-- **Piece 2 (not random).** Two simple curves with a common past, which ride at its end on two strands of one field and one angle, go on together. -/
def TwinStep : Prop := ∀ k : ℝ, flowing k → ∀ C : Set Sample, Carrier k C → Rigid k C → (∀ p ∈ C, Reads k p.1 p.2.2) →
  ∀ (θ : ℝ) (W : Window) (g : Fld W) (A B : Curve), A.Simple → B.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.part 0 t = B.part 0 v →
    Rides C k θ g A t → Rides C k θ g B v → Ahead A B t v

/-- The function which is added to the field of the disc to have the field of the banks, in the plane of the banks. -/
def corr (p : ConeProfile) (z : ℂ) : ℝ :=
  period (dual p.K) / 2 - chi (dual p.K) * (π / 2 - 2 * z.arg + (coverTurn z).im) - p.circular.strength p.K * (coverTurn z).im + p.b * (coverTurn z).re

/-- The passage field of 72.5 in the plane of the banks, on a window over which the projection is injective. -/
def plane (p : ConeProfile) (x : DiskPair) (W : Window) : Fld W := pullAdd W (localCoord coneProjection) (corr p) (-x.2)

end IGBlueprint.Lib.N72_8Fin.Goi
