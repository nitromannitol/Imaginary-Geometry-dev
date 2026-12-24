import IGBlueprint.S77OrderedData

/-!
# Node 76.6: the inputs as propositions, and the steps

* `Exchange`: node 74.0. `Counter`: node 74.3. Both in the words of the shared main (the frozen words are the same).
* `LowStep`: the reversal for `0 < q < 4` and all `ρ > -2`. `HighStep`: the reversal for `4 < q ≤ 8`.
* `Goal`: node 76.6.

Node 74.2 is not needed: 74.0 with the wall in the middle of the sector covers every `ρ > -2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_6Fin
open IGBlueprint

/-- The words of node 74.0. -/
def Exchange : Prop :=
  ∀ (p : PairParameters), p.good → ∀ β : ℝ,
    let M := canonicalPair p β
    let P := wpTrace p.q p.ρ (-β/Real.sqrt p.q)
    Coupling M P P ∧ M.map swapReversed = M ∧
      P.map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q)

/-- The words of node 74.3. -/
def Counter : Prop :=
  ∀ K ρ μ : ℝ, 4 < K ∧ K ≤ 8 →
    (0 ≤ ρ → ordinaryReverse K ρ μ) ∧
    (K < 8 → K/2-4 ≤ ρ → ρ < 0 →
      let r := (ρ+2)*lam K
      ordinaryReverse (dual K) (r/lam (dual K)-2)
        (Real.sqrt K * μ / Real.sqrt (dual K)) → ordinaryReverse K ρ μ)

/-- The words of node 76.6. -/
def Goal : Prop :=
  ∀ q ρ μ : ℝ, (0 < q ∧ q < 4 ∧ -2 < ρ) ∨ (4 < q ∧ q ≤ 8 ∧ q/2-4 ≤ ρ) → ordinaryReverse q ρ μ

def LowStep : Prop := ∀ q ρ μ : ℝ, 0 < q → q < 4 → -2 < ρ → ordinaryReverse q ρ μ

def HighStep : Prop := ∀ q ρ μ : ℝ, 4 < q → q ≤ 8 → q/2-4 ≤ ρ → ordinaryReverse q ρ μ


theorem assembly (h1 : LowStep) (h2 : HighStep) : Goal := by
  rintro q ρ μ (⟨a, b, c⟩ | ⟨a, b, c⟩)
  · exact h1 q ρ μ a b c
  · exact h2 q ρ μ a b c

end IGBlueprint.Lib.N76_6Fin
