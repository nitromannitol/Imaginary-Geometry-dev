import IGBlueprint.Lib.N62_4StoppedExtension
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N27_4FinPlate
import IGBlueprint.S59SideData

/-!
# Node 59.1: the steps of the proof

All curves are in the common outward half-plane. `A` is the front of a candidate, `S` its stem, `r` its root, `g` the field in
outward coordinates, `b` its boundary data and `θ` the angle of the walk.

`Slit`: the chart of a domain which remains after a closed set `T`, with a tip in `T`. `Tip`: the tip is a real point and the
real points on the side `σ` of the tip are free. `Restart`: after the time `t` the walk is, in the chart of the remaining
domain, the path of a sample of a fixed carrier. `Track`: what is used about one walk. It is an almost sure property of one
candidate (`TrackStep`).

The other steps: `InnerStep` (two walks which arrive together at an interior point go on together), `TurnStep` (two walks which
arrive together at a real point see it on the same side of their roots) and `FlowStep` (two flow lines which arrive together at
a real point go on together). `TurnStep` and `FlowStep` are not random.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate)
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Reads)

/-- `f` is a chart of a domain that remains after the closed set `T`, with the tip `a = f 0 ∈ T` and the lift `θ` of the argument of
`f'`. A real point of the chart is a point of `T` or a free real point on the same side of the root `r`. At free points `θ` is zero. -/
structure Slit (r : ℝ) (T : Set ℂ) (a : ℂ) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  plate : Plate f θ
  closed : IsClosed T
  disj : ∀ z ∈ H, f z ∉ T
  tip : f 0 = a
  mem : a ∈ T
  bd : ∀ s : Side, ∀ x ∈ s.ray, f x ∈ T ∨ ((f x).im = 0 ∧ 0 < s.sign * ((f x).re - r))
  flat : ∀ x : ℝ, x ≠ 0 → f x ∉ T → Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 0)

/-- The tip is the real point `y` on the side `σ` of the root, and all real points on this side of the tip are free. -/
structure Tip (r : ℝ) (σ : Side) (T : Set ℂ) (y : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop extends Slit r T y f θ where
  side : 0 < σ.sign * (y - r)
  free : ∀ x ∈ σ.ray, f x ∉ T

/-- The points of the stem `S` and of the walk `A` until the time `t`. -/
def seen (S A : Curve) (t : ℝ) : Set ℂ := {z | pt z ∈ S.trace ∪ (A.part 0 t).trace}

/-- The field `g` has the height `v` near the real point `x` of the chart `f`. -/
def ReadAt (k : ℝ) (g : HField) (f : ℂ → ℂ) (θ : ℂ → ℝ) (x v : ℝ) : Prop :=
  ∃ J : Set ℝ, IsOpen J ∧ x ∈ J ∧ boundaryValue (coordField hWin f θ (chi k) g) J v

/-- The walk arrives at the time `t` through the open half-plane. -/
def LandsAt (A : Curve) (t : ℝ) : Prop := ∃ a ∈ Ico (0 : ℝ) t, (A.part a t).openTrace ⊆ half

/-- The walk arrives at the real point `y` along the real line and moves away from `r`. -/
def LineAt (A : Curve) (r t y : ℝ) : Prop :=
  ∃ a ∈ Ico (0 : ℝ) t, ∀ u ∈ Ioo a t, ∃ x : ℝ, A.run u = realPt x ∧ ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - x)

/-- The real points of the walk accumulate at the time `t`. -/
def AccAt (A : Curve) (t : ℝ) : Prop := ∀ a < t, ∃ u ∈ Ioo a t, LandsAt A u ∧ ∃ x : ℝ, A.run u = realPt x

/-- From the time `t` to the time `q` the walk is the path of a sample in `C`, in the chart of the remaining domain at `t`. The
field of the sample is the field `g` in this chart, and its marks at free points are marks of `b`. -/
def Restart (C : Set Sample) (k : ℝ) (b : Steps) (g : HField) (r : ℝ) (S A : Curve) (σ : Side) (t y q : ℝ) : Prop :=
  ∃ (f : ℂ → ℂ) (θ : ℂ → ℝ) (w : Word) (c : Curve) (h : HField) (F : SphereMap),
    Tip r σ (seen S A t) y f θ ∧ (w, (c, h)) ∈ C ∧ h = coordField hWin f θ (chi k) g ∧ c.start = pt 0 ∧
    c.trace ⊆ closure half ∧ (∀ z ∈ Hbar, F (pt z) = pt (f z)) ∧ ContinuousOn F (closure half) ∧ InjOn F c.trace ∧
    c.map F = A.part t q ∧ ∀ x ∈ w.marks, x ≠ 0 → f x ∉ seen S A t → (f x).re ∈ b.changes

/-- The reading of `b` just after `y` on the side `σ`. -/
def Near (b : Steps) (k θ : ℝ) (σ : Side) (y : ℝ) (P : ℝ → Prop) : Prop :=
  ∀ᶠ x in 𝓝[{x | 0 < σ.sign * (x - y)}] y, P (b.reading k θ σ x)

/-- An excursion which starts at the time `a` and lands at the time `t` in the chart `f`, seen at the time `u` in the chart `h`. The
rest `Z` of the excursion is a cut in this chart from `0` to `Y`, and `Φ` is the chart of what remains. On the right bank of the
excursion the field has the height `λ`. -/
structure Cut (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (a t u : ℝ) (f : ℂ → ℂ) (θ : ℂ → ℝ) (h : ℂ → ℂ) (η : ℂ → ℝ)
    (Φ : ℂ → ℂ) (ϕ : ℂ → ℝ) (Z : Set ℂ) (Y : ℝ) : Prop where
  slit : Slit r (seen S A u) (value (A.run u)) h η
  bank : ∀ s ∈ Ioo a u, ∀ x : ℝ, 0 < x → h x = value (A.run s) → ReadAt k g h η x (lam k)
  tip : Tip 0 σ Z Y Φ ϕ
  cpt : IsCompact Z
  real : ∀ x : ℝ, (x : ℂ) ∈ Z → x = 0 ∨ x = Y
  image : ∀ z ∈ Z, ∃ s ∈ Icc u t, h z = value (A.run s)
  comp : ∀ z ∈ Hbar, f z = h (Φ z)
  arg : ∀ z ∈ H, θ z = η (Φ z) + ϕ z

/-- **What is used about one walk.** -/
structure Track (C : Set Sample) (k θ : ℝ) (b : Steps) (g : HField) (r : ℝ) (S A : Curve) : Prop where
  simple : A.Simple
  finish : A.finish = pole
  sub : A.trace ⊆ closure half
  off : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace
  root : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ realPt r
  /-- The chart at a landing which ends an excursion, and the charts at times inside this excursion. -/
  land : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → ∀ a ∈ Ico (0 : ℝ) t,
    (A.part a t).openTrace ⊆ half → ∃ f θ', Tip r σ (seen S A t) y f θ' ∧ ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧
      ∃ h η Φ ϕ Z Y, Cut k g r σ S A a t u f θ' h η Φ ϕ Z Y
  arr : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, A.run t = realPt y → LandsAt A t ∨ LineAt A r t y ∨ AccAt A t
  /-- At a real point the walk goes on along the line, when the reading of the data is at most `-2`, or as a flow line. -/
  go : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) →
    (Near b k θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc t 1, A.part t q = linePiece y x) ∨
    (Near b k θ σ y (fun v => -2 < v) ∧ ∃ q ∈ Ioc t 1,
      (LandsAt A t ∨ LineAt A r t y → Restart C k b g r S A σ t y q) ∧
      (AccAt A t → y ∉ b.changes ∧ ∃ a < t, ∀ u ∈ Ioo a t, LandsAt A u → ∀ x : ℝ, A.run u = realPt x →
        Restart C k b g r S A σ u x q))

/-- The pieces of the two curves which end at the times `t` and `v` are the same. -/
def Meet (A B : Curve) (t v : ℝ) : Prop := ∃ a ∈ Ico (0 : ℝ) t, ∃ b ∈ Ico (0 : ℝ) v, A.part a t = B.part b v

/-- The two curves are the same for some time after `t` and `v`. -/
def Ahead (A B : Curve) (t v : ℝ) : Prop := ∃ p ∈ Ioc t 1, ∃ q ∈ Ioc v 1, A.part t p = B.part v q

/-- **Step 1.** For every carrier, almost surely the walk of a candidate is a track. The data `b` do not depend on the candidate: they
are the outward data of the word without the changes of weight zero. -/
def TrackStep (K : ℝ) : Prop :=
  ∀ C : Set Sample, Carrier (dual K) C → ∀ w : Word, w.branching K → ∃ b : Steps, ∀ d : Candidate, d.valid K w → ∀ s : Side,
    ∀ᵐ g ∂w.field K, d.available K w g →
      Track C (dual K) s.θ b (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) d.root (d.stem K w g) (d.front K w g s)

/-- **Step 2.** Almost surely two walks which arrive together at an interior point go on together. -/
def InnerStep (K : ℝ) : Prop :=
  ∀ w : Word, w.branching K → ∀ d e : Candidate, d.valid K w → e.valid K w → ∀ s : Side,
    ∀ᵐ g ∂w.field K, d.available K w g → e.available K w g → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      Meet (d.front K w g s) (e.front K w g s) t v → (d.front K w g s).run t ∈ half →
        Ahead (d.front K w g s) (e.front K w g s) t v

/-- **Step 3.** Two walks which land together are on the same side of their roots. -/
def TurnStep (k : ℝ) : Prop :=
  ∀ (C : Set Sample) (θ : ℝ) (b : Steps) (g : HField) (r r' : ℝ) (S S' A B : Curve), Track C k θ b g r S A →
    Track C k θ b g r' S' B → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ico (0 : ℝ) t, ∀ b ∈ Ico (0 : ℝ) v,
      A.part a t = B.part b v → (A.part a t).openTrace ⊆ half → ∀ y : ℝ, A.run t = realPt y → ¬ (r < y ∧ y < r')

/-- **Step 4.** There is a carrier for which two flow lines which arrive together at a real point, on the same side of their
roots, go on together. They restart at this point or at common landings close to it. -/
def FlowStep (k : ℝ) : Prop :=
  ∃ C : Set Sample, Carrier k C ∧ ∀ (b : Steps) (g : HField) (r r' : ℝ) (S S' A B : Curve), A.Simple → B.Simple →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ b.changes) ∧
          Restart C k b g r S A σ u x q ∧ Restart C k b g r' S' B σ e x p) → Ahead A B t v

end IGBlueprint.Lib.N59_1Fin
