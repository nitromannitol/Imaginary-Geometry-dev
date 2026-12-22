import IGBlueprint.S31NetsData
import IGBlueprint.S30Observation

/-! The statement of node 31.1 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 31.1. -/
abbrev n31_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hs : SameField b k P z (fun _ => θ) h γ) (hz : range z = dyadicSeeds b.U),
    (b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)) ∧
    ∀ o s, 0 < s → insideCompactly (ballWin o (6*s)) b.U →
      ∀ᵐ x ∂P, finiteExits b.U z (γ x) o s

end IGBlueprint.Lib.Stm
