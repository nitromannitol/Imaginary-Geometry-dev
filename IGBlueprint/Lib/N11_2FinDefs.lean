import IGBlueprint.Tubes
import IGBlueprint.Lib.N13_1FinSlit

/-!
# Node 11.2: the steps of the proof

Everything is read in the half-plane chart at the scale `b = 1` of `Tube.room`. The word is then in the class `Cls`:
no force up to the distance `δ`, constant readings beyond `1 / δ`, at most `N` marks and bounded cumulatives. Each of
the following statements stands alone.

* `Scale`: the completion probability is at least the probability that the chord of a word of `Cls` ends at the pole
  and follows a tube inside the buffers of an interior trail.
* `Box`: a change of the marks inside one small half-disk around a real point costs a factor `M` on all events of curves that
  miss a larger half-disk; `M` depends only on `k`, `B`, `N` and the relative size of the disk (from 11.1).
* `Sweep`: all marks of a word of `Cls` are pushed to one far point `t` on each side, by boundedly many boxes.
* `Off`: the chord of the two far marks does not touch the real line between them.
* `Start`: the chord of the two far marks follows a tube up to a large circle, with positive probability.
* `Geo`: the hyperbolic geodesic from the tip of a curve that has just reached the circle of radius `L` stays outside
  the disk of radius `L / 4`.
* `Up`: a chord with one mark on each side avoids a compact set which does not meet the imaginary axis, with positive
  probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_2FinDefs

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Stub Slit)

/-- The real point at distance `x` on the side `s`. -/
def ctr (s : Side) (x : ℝ) : ℂ := ((s.sign * x : ℝ) : ℂ)

/-- The closed disk of radius `ρ` around a real point. -/
def cap (s : Side) (x ρ : ℝ) : Region := pt '' Metric.closedBall (ctr s x) ρ

def circ (L : ℝ) : Region := pt '' Metric.sphere (0 : ℂ) L
def dsk (L : ℝ) : Region := pt '' Metric.closedBall (0 : ℂ) L

/-- One mark at distance `t` on each side, with weights `r`. -/
def two (r : Side → ℝ) (t : ℝ) : Word := Word.two (r .left) (r .right) t t

/-- The words of 11.2 at scale one. -/
structure Cls (r : Side → ℝ) (δ B : ℝ) (N : ℕ) (w : Word) : Prop where
  ord : w.ordered
  len : ∀ s, (w.atSide s).length ≤ N
  bd : ∀ s x, 0 ≤ x → |w.cum s x| ≤ B
  near : ∀ s x, 0 ≤ x → x < δ → w.cum s x = 0
  far : ∀ s x, 0 ≤ x → 1 < δ * x → w.cum s x = r s

/-- Words with at most `N` marks on each side, bounded cumulatives and no force at the start. -/
structure Fit (N : ℕ) (B : ℝ) (w : Word) : Prop where
  ord : w.ordered
  len : ∀ s, (w.atSide s).length ≤ N
  bd : ∀ s x, 0 ≤ x → |w.cum s x| ≤ B
  zero : ∀ s, w.cum s 0 = 0

/-- No mark of `w` on the side `s` in the open annulus of radii `a < b` around the distance `t`. -/
def Free (w : Word) (s : Side) (t a b : ℝ) : Prop :=
  ∀ p ∈ w.atSide s, ¬ (a < |(|p.1| - t)| ∧ |(|p.1| - t)| < b)

/-- The curves that complete through the tube. -/
def done (T : Tube) : Set Curve := {X | X.finish = pole ∧ T.follows X}

def Scale : Prop := ∀ (k δ B : ℝ) (N : ℕ) (r : Side → ℝ) (d : ChordData) (T : Tube), 0 < k → 0 < δ →
  d.good → d.bounded N B → T.valid → T.room d r δ →
    ∃ (w : Word) (c : Curve) (a : ℕ → ℝ), Cls r δ B N w ∧ Middle c ∧ T.division a ∧
      ∀ U : ℕ → Region,
        (∀ i < T.n, ∀ q ∈ U i ∩ closure half, ∃ z ∈ (c.part (a i) (a (i+1))).trace, sdist z q < δ) →
          chordal k w (done ⟨T.n, U⟩) ≤ T.complete d k univ

def Box : Prop := ∀ (k B σ : ℝ) (N : ℕ), ordinary k → 0 < B → 0 < σ → ∃ M : ℝ, 0 < M ∧
  ∀ (w w' : Word) (s : Side) (t ρ : ℝ), 0 < ρ → σ * t ≤ ρ → ρ * Real.exp (4 * π) < t →
    Fit N B w → Fit N B w' →
    (∀ s₁ x, 0 ≤ x → (s₁ = s → ρ * Real.exp (-(4 * π)) < |x - t|) → w.cum s₁ x = w'.cum s₁ x) →
    Free w s t (ρ * Real.exp (-(4 * π))) (ρ * Real.exp (4 * π)) →
    Free w' s t (ρ * Real.exp (-(4 * π))) (ρ * Real.exp (4 * π)) →
    ∀ A : Set Curve, (∀ c ∈ A, Disjoint c.trace (cap s t (ρ * Real.exp (4 * π)))) →
      chordal k w' A ≤ ENNReal.ofReal M * chordal k w A

def Sweep : Prop := ∀ (k B δ t η : ℝ) (N : ℕ) (r : Side → ℝ), ordinary k → 0 < B → 0 < δ → 1 < δ * t →
  0 < η → ∃ M : ℝ, 0 < M ∧ ∀ w : Word, Cls r δ B N w →
    ∀ A : Set Curve, (∀ c ∈ A, ∀ s x, δ ≤ x → x ≤ t → Disjoint c.trace (cap s x η)) →
      chordal k (two r t) A ≤ ENNReal.ofReal M * chordal k w A

def Off : Prop := ∀ (k t : ℝ) (r : Side → ℝ), ordinary k → (∀ s, -2 < r s) → 0 < t →
  ∀ᵐ X ∂chordal k (two r t), ∀ s x, 0 < x → x ≤ t → pt (ctr s x) ∉ X.trace

def Start : Prop := ∀ (k L t : ℝ) (r : Side → ℝ) (T : Tube) (a : Curve), ordinary k → (∀ s, -2 < r s) →
  0 < L → 5 * L + 1 ≤ t → T.valid → (∀ i, i + 1 < T.n → T.patch i ⊆ pt '' Metric.ball (0 : ℂ) L) →
  Stub a → T.follows a → L < ‖value a.finish‖ →
    0 < chordal k (two r t) {X | T.follows (X.through (circ L))}

def Geo : Prop := ∀ (b : Curve) (h : SphereMap) (r : Side → ℝ → ℝ) (L : ℝ), 0 < L → Stub b →
  ‖value b.finish‖ = L → (∀ u ∈ Ico (0 : ℝ) 1, ‖value (b.run u)‖ < L) → Slit b h r →
    ∀ y : ℝ, 0 < y → h (north y) ∉ dsk (L / 4)

def Up : Prop := ∀ (k l r p q : ℝ), ordinary k → -2 < l → -2 < r → 0 < p → 0 < q →
  ∀ Q : Set ℂ, IsCompact Q → (∀ z ∈ Q, 0 ≤ z.im) → (∀ z ∈ Q, z.re ≠ 0) →
    0 < chordal k (Word.two l r p q) {X | X.finish = pole ∧ Disjoint X.trace (pt '' Q)}

/-- The last piece of the path stays outside a disk (from `Geo` and `Up`, by the restart at the circle). -/
def Rest : Prop := ∀ (k L t : ℝ) (r : Side → ℝ), ordinary k → (∀ s, -2 < r s) → 0 < L → L < t →
  ∀ G : Set Curve, 0 < chordal k (two r t) {X | X.through (circ L) ∈ G} →
    0 < chordal k (two r t) {X | X.finish = pole ∧ X.through (circ L) ∈ G ∧
      ∀ v ∈ Icc (X.firstTime (circ L)) 1, X.run v ∉ dsk (L / 4)}

/-- The chord of two far marks completes through a tube with an interior trail. -/
def Pos : Prop := ∀ (k : ℝ) (r : Side → ℝ) (T : Tube) (c : Curve), ordinary k → (∀ s, -2 < r s) →
  T.valid → Middle c → T.follows c → ∃ t₀ : ℝ, ∀ t, t₀ ≤ t → 0 < chordal k (two r t) (done T)

/-- The type of the frozen statement. -/
def Goal : Prop := ∀ (k δ B : ℝ), ordinary k → 0 < δ → 0 < B → ∀ (N : ℕ) (r : Side → ℝ), (∀ s, -2 < r s) →
  ∃ p : ℝ, 0 < p ∧ ∀ (d : ChordData) (T : Tube),
    d.good → d.bounded N B → T.valid → T.n ≤ N → T.room d r δ → p ≤ (T.complete d k).real univ

end IGBlueprint.Lib.N11_2FinDefs
