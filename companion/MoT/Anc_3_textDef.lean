import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-! # Definitions and lemmas for `Anc_3_text` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

variable {γ : ℝ}

/-- `μ` and `ν` have the same null sets. -/
def EquivLaw {X : Type} [MeasurableSpace X] (μ ν : Measure X) : Prop := μ ≪ ν ∧ ν ≪ μ

/-- Smooth on `A` (up to the points of the boundary which belong to `A`). -/
def SmoothOn (f : ℂ → ℝ) (A : Set ℂ) : Prop := ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f A

end MoT.Anc
