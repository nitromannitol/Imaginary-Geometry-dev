import IGBlueprint.Lib.N56_9FinDefs
import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N65_1FinDefs
import IGBlueprint.Lib.N59_1FinTrkCln
import IGBlueprint.Lib.N67_1FinGo
import IGBlueprint.Lib.N67_1FinBnk

/-!
# Node 67.1: the statement and the inputs

`Statement` is the statement (`N56_9Fin.Open67_1`).

Inputs. `N56_9Fin.Used66_3` and `BankMatch` are the two parts of 66.3 which do not depend on 67.1. `LapRule` is the local description of the banks
from the proof of 65.4 (`N65_4Fin.RealStep`) with four additions: the data are those of the outward word, the number of turns is read off the lap,
the banks miss the opening and the closing, and at a landing the heights on both banks are known (`LandBoth`; `N59_1Fin.Flow.land_both` in
`N67_1FinBnk` gives them wherever `N59_1Fin.Flow.land` was used). `N65_4Fin.RideStep` and `N65_4Fin.RayStep` are used as they are.

The first deterministic step is `TurnStep`: at a common landing the difference of the two angles is determined by the two sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Tip CutBoth seen LandsAt LineAt AccAt Meet Ahead clean)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Fusion (parentArm joined)
open IGBlueprint.Lib.N65_4Fin (Spot Landed turnAngle)

/-- **67.1**. -/
def Statement : Prop := N56_9Fin.Open67_1

/-! ### Inputs -/

/-- **Part of 66.3.** The geometric banks have the images `profileBanks` (in the shared main `profileBanks K w u g = (fusedAt K w g u).parentArm`). -/
def BankMatch : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, ∀ s : Side,
  (N56_9Fin.geometricBanks K w u g s).map (coverOut u) = parentArm (fusedAt K w g u) s

/-- `N65_4Fin.Landed` with the heights on both banks. -/
def LandBoth (k : ℝ) (g : HField) (r : ℝ) (σ : Side) (S A : Curve) (t y : ℝ) : Prop :=
  ∀ a ∈ Ico (0 : ℝ) t, (A.part a t).openTrace ⊆ half → ∃ f θ', Tip r σ (seen S A t) y f θ' ∧
    ∀ t₀ < t, ∃ u ∈ Ioo a t, t₀ < u ∧ ∃ h η Φ ϕ Z Y, CutBoth k g r σ S A a t u f θ' h η Φ ϕ Z Y

/-- `N65_4Fin.RealAt` with the number `m` of turns and the side `σ`. -/
def RealTurn (C : Set Sample) (K : ℝ) (b : Steps) (s : Side) (g : HField) (X : Curve) (t y : ℝ) (m : ℕ) (σ : Side) : Prop :=
  ∃ (r : ℝ) (S A : Curve) (t' : ℝ), Meet X A t t' ∧ Ahead X A t t' ∧
    Spot C (dual K) (turnAngle s σ m) b (shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))) r S A σ t' y ∧
    (m ≠ 0 → ¬ LineAt A r t' y) ∧
    (LandsAt A t' → LandBoth (dual K) (shift (centeredOut (dual K) g) (turnAngle s σ m * chi (dual K))) r σ S A t' y)

/-- **The local description of the banks at real points, with the lap.** `t` is a time of the lift `joined d s`, `t'` the time of its image. -/
def LapRule : Prop := ∀ K : ℝ, narrow K → ∀ C : Set Sample, Carrier (dual K) C → ∀ w : Word, w.branching K → ∀ u ∈ H,
  ∀ᵐ g ∂w.field K, ∀ s : Side, ∀ t ∈ Ioo (0 : ℝ) 1,
    let J := joined (fusedAt K w g u) s
    coverOut u (J.run t) ≠ pole ∧ coverOut u (J.run t) ≠ pt 0 ∧
    ∀ t' ∈ Ioo (0 : ℝ) 1, (parentArm (fusedAt K w g u) s).part 0 t' = (J.part 0 t).map (coverOut u) →
      ∀ y : ℝ, coverOut u (J.run t) = realPt y → ∃ (m : ℕ) (σ : Side),
        RealTurn C K (clean (w.outerSteps K)) s g (parentArm (fusedAt K w g u) s) t' y m σ ∧
        σ.sign * lapOf (J.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m)

/-! ### The turns at a common landing -/

/-- **Turn step** (deterministic). Two walks which land together up to the exchange, on the side `σ` of the root in the first plane and on the side
`τ` in the second plane. The difference of their angles is `sgn y * π + 2πn` with `2n = τ - σ`. -/
def TurnStep : Prop := ∀ (k : ℝ) (gA gB : HField) (n : ℤ) (r r' : ℝ) (S S' A B : Curve) (σ τ : Side) (t v y : ℝ), k ∈ Ioo (0 : ℝ) 4 →
  A.Simple → A.trace ⊆ closure half → B.Simple → B.trace ⊆ closure half → t ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 → A.run t = realPt y → y ≠ 0 →
  realPt y ∉ S.trace → realPt (-y⁻¹) ∉ S'.trace → 0 < σ.sign * (y - r) → 0 < τ.sign * (-y⁻¹ - r') → MeetX A B t v → LandsAt A t →
  LandBoth k gA r σ S A t y → LandBoth k gB r' τ S' B v (-y⁻¹) →
  gA = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) (2 * π * n * chi k) →
  (2 * n : ℝ) = τ.sign - σ.sign

end IGBlueprint.Lib.N67_1Fin
