import IGBlueprint.Lib.N19_1RepMain
import IGBlueprint.Lib.N17_3FinCouple

/-!
# Node 19.3: the steps

`Mate K w v`: the cumulative of `v` at distance `r` is `crit K` minus the cumulative of `w` at distance `1/r`.
`Close K ε m`: the reversed and reflected chord of `w` and the chord of `v` are coupled at level `m`, in all charts.
`ArcStep`, `LawStep`, `KidStep`, `CutStep`, `MoveStep`, `CompStep`: the steps of the proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N19_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N3_2 (starPath)
open IGBlueprint.Lib.N17_1Fin (parts)
open IGBlueprint.Lib.N19_1Cor (arcW)
open IGBlueprint.Lib.N19_1Rep (arm Good3 PastLaw FutLaw Fit)
open IGBlueprint.Lib.CoupledOn (CoupledOn)

attribute [-instance] curveTopology

/-- The word `v` has the complementary cumulatives of the word `w` at the reciprocal distances. -/
structure Mate (K : ℝ) (w v : Word) : Prop where
  fillL : w.filling K
  posL : w.nonneg
  fillR : v.filling K
  posR : v.nonneg
  read : ∃ J : Set ℝ, J.Finite ∧ ∀ s : Side, ∀ r > 0, r ∉ J → v.cum s r = crit K - w.cum s r⁻¹

/-- The chart of the reflected chamber for the reversed path. -/
def refl (h : SphereMap) : SphereMap := stripMirror ∘ h ∘ antiExchange

/-- The charts of the chambers in the half-plane, up to the mirror. -/
def Nice (g : SphereMap) : Prop :=
  ∃ (U : Region) (x y : Sph), U ⊆ half ∧ (StripChart g U x y ∨ StripChart (g ∘ mirror) U x y)

/-- The law of the arc at the cut point `-1`, in the coordinate in which it starts at `0`. -/
def arcLaw (K : ℝ) (w : Word) : Measure Curve := (chordal (dual K) (arcW K w 1)).map arm

/-- The chords are coupled at level `m`. -/
def Close (K ε : ℝ) (m : ℕ) : Prop :=
  ∀ w v, Mate K w v → ∀ g, Nice g →
    CoupledOn (N17_2Raw.E32 ε m) (inChart g ((chordal K w).map starPath)) (inChart g (chordal K v))

/-- **The arc of `w` has the law of the reflected arc of `v`.** -/
def ArcStep : Prop :=
  ∀ K, 8 ≤ K → ∀ w v, Mate K w v → arcLaw K w = (arcLaw K v).map fun c => c.map stripMirror

/-- **The joint law of the arc, the past and the future, with the law of the arc.** -/
def LawStep : Prop :=
  ∀ K, 8 ≤ K → ∀ w, w.filling K → ∃ κ : Kernel Curve (Curve × Curve), IsMarkovKernel κ ∧
    IsProbabilityMeasure (arcLaw K w) ∧
    (arcLaw K w ⊗ₘ κ).map Prod.snd = (chordal K w).map parts ∧
    (∀ᵐ a ∂arcLaw K w, ∃ μ ν : Measure Curve, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ κ a = μ.prod ν ∧
      PastLaw K w a μ ∧ FutLaw K w a ν) ∧
    ∀ᵐ z ∂arcLaw K w ⊗ₘ κ, Good3 w z.1 z.2.1 ∧ Fit z.1 z.2.1 z.2.2

/-- The arc `a` occurs with a past and a future. -/
def Occurs (w : Word) (a : Curve) : Prop := ∃ p q, Good3 w a p ∧ Fit a p q

/-- **The past of `w` and the future of `v` have words which are mates, in reflected charts.** -/
def KidStep : Prop :=
  ∀ K, 8 ≤ K → ∀ w v, Mate K w v → ∀ a, Occurs w a → Occurs v (a.map stripMirror) →
    ∀ μ ν : Measure Curve, IsProbabilityMeasure μ → (∀ᵐ p ∂μ, Good3 w a p) → PastLaw K w a μ →
      FutLaw K v (a.map stripMirror) ν →
      ∃ (h : SphereMap) (U : Region) (u u' : Word), U ⊆ half ∧ StripChart h U pole (pt 0) ∧ Mate K u u' ∧
        μ = chordIn h K u ∧ ν = chordIn (refl h) K u'

/-- **The cut at `-1`.** -/
def CutStep : Prop :=
  ∀ K, 8 ≤ K → ∀ ε > 0, ∀ m, Close K ε m → ∀ w v, Mate K w v → ∀ g, Nice g →
    ε / 32 ≤ sdist (g (realPt (-1))) (g (pt 0)) → ε / 32 ≤ sdist (g (realPt (-1))) (g pole) →
    CoupledOn (N17_2Raw.E32 ε (m + 1)) (inChart g ((chordal K w).map starPath)) (inChart g (chordal K v))

/-- **One more level.** -/
def MoveStep : Prop := ∀ K, 8 ≤ K → ∀ ε > 0, ∀ m, Close K ε m → Close K ε (m + 1)

/-- **The complement is the mate, up to the exchange of the sides.** -/
def CompStep : Prop := ∀ K, 8 ≤ K → ∀ w : Word, w.filling K → w.nonneg → Mate K w (w.complement K).swap

end IGBlueprint.Lib.N19_3Fin
