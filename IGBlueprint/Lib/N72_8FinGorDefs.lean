import IGBlueprint.Lib.N72_8FinGo
import IGBlueprint.Lib.N59_1FinFlw
import IGBlueprint.Lib.N59_1FinTrkCln
import IGBlueprint.Lib.N61_3FinLoc

/-!
# Node 72.8, `GoReal`: the pieces

`Hit`: what is used about one walk `A` at a real point `y ≠ 0`, in its own plane. `HitStep`: almost surely a walk with an arbitrary plan has this at all its real points after
the first turns, when it is continued to `∞`. `Look`: the walk `A` seen in the plane of the curve `X`, by a map `φ` which is conformal near `y`, real on the line, and has no
turn there. `LookStep` (not random): a curve which follows clear walks has this at each real point `z ≠ 0`. `TwinStep` (not random): two curves with a common start and with
restarts of walks go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead Tip seen LandsAt LineAt AccAt Near Loaded clean)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

/-- The point `0`, as the stem of a walk from `0`. -/
abbrev stem0 : Curve := Curve.const (pt 0)

/-- `N59_1Fin.Restart` for a walk from `0` which may leave the path of the sample later: from the time `u` to the time `q` the walk is the piece `[0, s₁]` of this path. -/
def Rst (C : Set Sample) (k : ℝ) (b : Steps) (g : HField) (A : Curve) (σ : Side) (u x q : ℝ) : Prop :=
  ∃ (f : ℂ → ℂ) (θ : ℂ → ℝ) (w : Word) (c : Curve) (h : HField) (F : SphereMap) (s₁ : ℝ),
    Tip 0 σ (seen stem0 A u) x f θ ∧ (w, (c, h)) ∈ C ∧ h = coordField hWin f θ (chi k) g ∧ c.start = pt 0 ∧
    c.trace ⊆ closure half ∧ (∀ z ∈ Hbar, F (pt z) = pt (f z)) ∧ ContinuousOn F (closure half) ∧ InjOn F c.trace ∧ s₁ ∈ Ioc (0 : ℝ) 1 ∧
    (c.part 0 s₁).map F = A.part u q ∧ ∀ m ∈ w.marks, m ≠ 0 → f m ∉ seen stem0 A u → (f m).re ∈ b.changes

/-- **What is used about one walk `A` from `0` at the time `o`, at which it is the real point `y`** on the side `σ`: how it arrives and how it goes on. -/
structure Hit (C : Set Sample) (k θ : ℝ) (b : Steps) (g : HField) (A : Curve) (σ : Side) (o y : ℝ) : Prop where
  arr : LandsAt A o ∨ LineAt A 0 o y ∨ AccAt A o
  go : (Near b k θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc o 1, A.part o q = linePiece y x) ∨
    (Near b k θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc o 1,
      (LandsAt A o ∨ LineAt A 0 o y → Rst C k b g A σ o y q) ∧
      (AccAt A o → y ∉ b.changes ∧ ∃ a < o, ∀ u ∈ Ioo a o, LandsAt A u → ∀ x : ℝ, A.run u = realPt x → Rst C k b g A σ u x q))

/-- **The test.** Let the last turns of the plan, after the first `n`, have the angle `θ`. The walk is a piece of a simple walk `A` from `0` to `∞`, the first `n` turns end at
the time `c`, and `A` has the description `Hit` at all real points after this time. -/
def hitWalk (C : Set Sample) (k : ℝ) : WalkTests := fun b u => {G | ∀ n < u.length, ∀ θ : ℝ, (∀ i ∈ u.drop n, i.θ = θ) →
  ∃ (A : Curve) (T c : ℝ), T ∈ Icc (0 : ℝ) 1 ∧ c ∈ Icc 0 T ∧ (Outward.result k b u G).state.past = A.part 0 T ∧
    (Outward.result k b (u.take n) G).state.past = A.part 0 c ∧ A.Simple ∧ A.start = pt 0 ∧ A.finish = pole ∧ A.trace ⊆ closure half ∧
    ∀ o ∈ Ioo c 1, ∀ (σ : Side) (y : ℝ), A.run o = realPt y → 0 < σ.sign * y → Hit C k θ (clean b) (shift G (θ * chi k)) A σ o y}

/-- **Piece 1 (random, one single walk).** -/
def HitStep : Prop := ∀ K : ℝ, 4 < K → ∀ C : Set Sample, Carrier (dual K) C → Full (dual K) (hitWalk C (dual K))

/-- The passage field of 72.5 in the plane of the banks, on a window `W` over which the projection is injective. -/
def base (p : ConeProfile) (x : DiskPair) (W : Window) : Fld W :=
  pullAdd W (localCoord coneProjection) (fun z =>
    period (dual p.K) / 2 - chi (dual p.K) * (π / 2 - 2 * z.arg + (coverTurn z).im) - p.circular.strength p.K * (coverTurn z).im + p.b * (coverTurn z).re) (-x.2)

/-- **The walk `A` in the plane of the curve `X`.** At the time `o` the walk is the real point `y`, at the time `t = κ o` the curve is the real point `z`. The map `φ` is conformal near
`y`, real and increasing on the line, with `φ y = z`; its turn `a` is `0` at `y`. The field `G` of the walk is the field `g` in this map, and the heights of the data `b` are the
heights `ht`. The radius `ρ` is in the plane, the radius `ε` in time. -/
structure Look (C : Set Sample) (k θ : ℝ) (ht : ℝ → ℝ) {W : Window} (g : Fld W) (X : Curve) (σ : Side) (t z : ℝ)
    (A : Curve) (b : Steps) (G : HField) (φ : ℂ → ℂ) (a : ℂ → ℝ) (o y ρ ε : ℝ) (κ : ℝ → ℝ) : Prop where
  simple : A.Simple
  start : A.start = pt 0
  sub : A.trace ⊆ closure half
  side : 0 < σ.sign * y
  hit : Hit C k θ b (shift G (θ * chi k)) A σ o y
  pos : 0 < ρ
  real : A.run o = realPt y
  diff : DifferentiableOn ℂ φ (ball (y : ℂ) ρ)
  inj : InjOn φ (ball (y : ℂ) ρ)
  cj : ∀ w ∈ ball (y : ℂ) ρ, φ (conj w) = conj (φ w)
  up : ∀ w ∈ ball (y : ℂ) ρ, w ∈ H → φ w ∈ H ∧ φ w ∈ points W
  mono : StrictMonoOn (fun w : ℝ => (φ w).re) (Ioo (y - ρ) (y + ρ))
  at_ : φ y = z
  lift : Lift (ball (y : ℂ) ρ ∩ H) φ a
  flat : Tendsto a (𝓝[H] (y : ℂ)) (𝓝 0)
  fld : restrictField (win (H ∩ ball (y : ℂ) ρ)) G = coordField (win (H ∩ ball (y : ℂ) ρ)) φ a (chi k) g
  val : ∀ᶠ w : ℝ in 𝓝[≠] y, b.value w = ht (φ w).re
  tpos : 0 < ε
  time : Icc (o - ε) (o + ε) ⊆ Ioo 0 1
  clk : ContinuousOn κ (Icc (o - ε) (o + ε))
  incr : StrictMonoOn κ (Icc (o - ε) (o + ε))
  maps : MapsTo κ (Icc (o - ε) (o + ε)) (Ioo 0 1)
  mid : κ o = t
  run : ∀ s ∈ Icc (o - ε) (o + ε), ∃ w ∈ ball (y : ℂ) ρ, A.run s = pt w ∧ X.run (κ s) = pt (φ w)

/-- **Piece 2 (not random): from the walk to the plane of the curve.** At a real point the chart has no turn, and the walk and the curve are on the same side of `0`. -/
def LookStep : Prop := ∀ p : ConeProfile, p.good → ∀ (C : Set Sample) (x : DiskPair) (s : Side) (X : Curve), Held p (hitWalk C (dual p.K)) x s X →
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z : ℝ, X.run t = realPt z → ∀ σ : Side, 0 < σ.sign * z → ∀ δ > 0, InjOn (localCoord coneProjection) (H ∩ ball (z : ℂ) δ) →
    ∃ A b G φ a o y ρ ε κ, Look C (dual p.K) s.θ p.coverHeight (base p x (win (H ∩ ball (z : ℂ) δ))) X σ t z A b G φ a o y ρ ε κ

/-- **Piece 3 (not random): two restarts.** Two curves with a common start until the real point `z`, which follow there walks with restarts at `z` or at common landings
close to `z`, go on together. -/
def TwinStep : Prop := ∀ k : ℝ, flowing k → ∀ (C : Set Sample) (GG : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve)
    (Q : ∀ i : DiskRadii, (ℕ → ℝ) × Curve → Curve) (E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside), Loaded k C GG Q E →
  ∀ (θ : ℝ) (ht : ℝ → ℝ) (W : Window) (g : Fld W) (X Y : Curve), X.Simple → Y.Simple → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, X.part 0 t = Y.part 0 v →
  ∀ (σ : Side) (z : ℝ) (A : Curve) (b : Steps) (G : HField) (φ : ℂ → ℂ) (a : ℂ → ℝ) (o y ρ ε : ℝ) (κ : ℝ → ℝ), Look C k θ ht g X σ t z A b G φ a o y ρ ε κ →
  ∀ (A' : Curve) (b' : Steps) (G' : HField) (φ' : ℂ → ℂ) (a' : ℂ → ℝ) (o' y' ρ' ε' : ℝ) (κ' : ℝ → ℝ), Look C k θ ht g Y σ v z A' b' G' φ' a' o' y' ρ' ε' κ' →
  ∀ q ∈ Ioc o 1, ∀ q' ∈ Ioc o' 1,
    (∀ m < o, ∀ m' < o', ∃ u ∈ Ioc m o, ∃ e ∈ Ioc m' o', ∃ w w' : ℝ, X.part (κ u) t = Y.part (κ' e) v ∧ (u = o ∧ e = o' ∨ y ∉ b.changes ∧ y' ∉ b'.changes) ∧
      Rst C k b (shift G (θ * chi k)) A σ u w q ∧ Rst C k b' (shift G' (θ * chi k)) A' σ e w' q') → Ahead X Y t v

end IGBlueprint.Lib.N72_8Fin
