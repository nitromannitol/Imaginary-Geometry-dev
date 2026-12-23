import IGBlueprint.S31NetsData
import IGBlueprint.S30Observation
import IGBlueprint.Lib.N31_1Fin
import IGBlueprint.Lib.N31_2FinG

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 31.1. The net concerns Euclidean joining diameter. The finite
first-exit conclusion concerns the exit points, including in a
proper domain with any prescribed harmonic mean. -/
theorem n31_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (k θ : ℝ) (z : ℕ → ℂ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hs : SameField b k P z (fun _ => θ) h γ) (hz : range z = dyadicSeeds b.U) :
    (b.U = ⊤ → ∀ᵐ x ∂P, joiningNets z (γ x)) ∧
    ∀ o s, 0 < s → insideCompactly (ballWin o (6*s)) b.U →
      ∀ᵐ x ∂P, finiteExits b.U z (γ x) o s := by
  exact Lib.N31_1Fin.n31_1 P b k θ z h γ hs hz

/-- 31.2. Discharges the proper-domain escape hypothesis for
ordinary rays throughout the terminal observation theorem. -/
theorem n31_2 :
    (∀ (U : Window) m k, properMean U m → flowing k →
      ∀ z ∈ points U, ∀ θ : ℝ,
        ∀ᵐ x ∂maximal (.flow k 0 0) (around U z) (fun w => m (w+z) + θ*chi k),
          Ray.escapes U z x.1) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {n l : ℕ} {d : Survey n} (P : Measure Ω)
      (r : SurveyRun d l Ω), d.b.U ≠ ⊤ → d.ordinary → r.legal P → r.terminal P := by
  exact Lib.N31_2Fin.n31_2

end IGBlueprint
