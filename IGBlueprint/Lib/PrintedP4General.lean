import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.Laws

/-!
# Flow lines from the boundary for data that are piecewise constant only near the start

IG I (arXiv 1201.1496), l.1248-1252; used for IG IV Theorems 1.7 and 1.8 in the half-plane.  Definitions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.General

/-- The data `g` (mean `u`) equal the piecewise constant data `b` on the real points near the closure of the
bounded open set `V`. -/
structure NearData (g : ℝ → ℝ) (S : Set ℝ) (u : ℂ → ℝ) (b : Steps) (V : Set ℂ) : Prop where
  valid : b.valid
  countable : S.Countable
  closed : IsClosed S
  bounded : ∃ C, ∀ y, |g y| ≤ C
  cont : ∀ y ∉ S, ContinuousAt g y
  mean : InteractingSLE.IsBoundedHarmonicExtension g S u
  open_ : IsOpen V
  isBounded : Bornology.IsBounded V
  near : ∃ N : Set ℝ, IsOpen N ∧ (∀ y : ℝ, (y : ℂ) ∈ closure V → y ∈ N) ∧ ∀ y ∈ N, g y = b.value y

def win (V : Set ℂ) (hV : IsOpen V) : Window := ⟨V, hV⟩ ⊓ hWin

/-- The first time the path is outside `V`, or its lifetime. -/
def exitTime (V : Set ℂ) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  min ζ (⨅ (t : ℝ≥0) (_ : η t ∉ V), (t : ℝ≥0∞))

def upTo (V : Set ℂ) (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Curve := completedTrace η (exitTime V η ζ)

/-- `X` is the line from `x` of the field `h`, seen up to its exit from `V`: it is the same function of the
field in `V` as the flow line for the piecewise constant data `b`. -/
def LineUpTo (k : ℝ) (b : Steps) (x θ : ℝ) (V : Set ℂ) (hV : IsOpen V) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HField) (X : Ω → Curve) : Prop :=
  AEMeasurable X P ∧
  ∃ (F : Fld (win V hV) → Curve) (η : HField → ℝ≥0 → ℂ) (ζ : HField → ℝ≥0∞), Measurable F ∧
    InteractingSLE.IsFlowLine k b.value b.changes x θ b.law id η ζ ∧
    (∀ᵐ y ∂b.law, upTo V (η y) (ζ y) = F (restrictField (win V hV) y)) ∧
    ∀ᵐ ω ∂P, X ω = F (restrictField (win V hV) (h ω))

/-- At the times `s` of `a` and `t` of `c`: if `c` has come along `a`, the two arrive and leave together;
if not, the rule of Theorem 1.7 holds (range of the height difference, and crossing, merging or bouncing
according to its sign). -/
def Meets (k : ℝ) (a c : Passage) (s t : ℝ) : Prop :=
  (a.sameIn c s t → a.matchedIn c k s t ∧ a.matchedOut c k s t) ∧
  (¬ a.sameIn c s t → a.rule c k s t)

/-- Harmonic off `K`, equal to `g - b` on the real line and to `0` on `K`. -/
def IsCorrection (g : ℝ → ℝ) (S : Set ℝ) (b : Steps) (K : Set ℂ) (w : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd w (H \ K) ∧ (∃ C : ℝ, ∀ z ∈ H \ K, |w z| ≤ C) ∧
  (∀ y : ℝ, y ∉ S → y ∉ b.changes → (y : ℂ) ∉ K →
    Tendsto w (𝓝[H \ K] (y : ℂ)) (𝓝 (g y - b.value y))) ∧
  (∀ z ∈ frontier K ∩ H, Tendsto w (𝓝[H \ K] z) (𝓝 0))

end IGBlueprint.PrintedIV.General
