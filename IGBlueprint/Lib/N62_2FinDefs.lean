import IGBlueprint.S62JumpsData
import IGBlueprint.Lib.N43_2FinTop

/-!
# Node 62.2: the steps

The ray from `z` lands at the real point `x`, and its passage has the terminal index `n` there (`Passage.terminalIndex`).

* `LandStep`: over an interval of constant height each integer of the window is a terminal index with positive probability.
* `EndStep`: a ray with a real limit has landed in the sense of `Arrival.landed`.
* `IndexStep`: if a mark exists, it is the terminal index.

The existence of a mark is node 62.1. The first clause of the node is the last clause of 43.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The passage of the ray of an arrival. -/
def pas (a : Arrival) : Passage := Passage.ray hWin a.z a.ray a.k a.θ

/-- **Each integer of the window is a terminal index with positive probability.** -/
def LandStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (l r c : ℝ) (n : ℤ), flowing k → b.valid → z ∈ H → l < r →
    Disjoint (Ioo l r) (b.changes : Set ℝ) → (∀ x ∈ Ioo l r, b.value x + θ * chi k = c) → jumpWindow k c n →
    b.law {h | ∃ x ∈ Ioo l r, (pas ⟨k, θ, b, z, h⟩).terminalIndex x n} ≠ 0

/-- **A ray with a real limit has landed.** -/
def EndStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H → ∀ᵐ h ∂b.law, ∀ x : ℝ,
    let a : Arrival := ⟨k, θ, b, z, h⟩
    Tendsto (pas a).pos (late (pas a).I) (𝓝 (x : ℂ)) → a.landed ∧ a.x = x

/-- **A mark is the terminal index.** -/
def IndexStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ), flowing k → b.valid → z ∈ H → ∀ᵐ h ∂b.law, ∀ m j : ℤ,
    let a : Arrival := ⟨k, θ, b, z, h⟩
    a.marked m → (pas a).terminalIndex a.x j → m = j

end IGBlueprint.Lib.N62_2Fin
