import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far

/-! Node 27.1, card 68: a unit point avoiding two given points. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem FreePole (a b : Sph) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pt c ≠ a ∧ pt c ≠ b := by
  have h1 : pt (1 : ℂ) ≠ pt (-1) := fun h => by
    have h' : (1 : ℂ) = -1 := OnePoint.coe_injective h
    norm_num at h'
  have h2 : pt (1 : ℂ) ≠ pt Complex.I := fun h => by
    have h' : (1 : ℂ) = Complex.I := OnePoint.coe_injective h
    have := congrArg Complex.im h'
    simp at this
  have h3 : pt (-1 : ℂ) ≠ pt Complex.I := fun h => by
    have h' : (-1 : ℂ) = Complex.I := OnePoint.coe_injective h
    have := congrArg Complex.im h'
    simp at this
  by_contra hc
  have key : ∀ c : ℂ, ‖c‖ = 1 → pt c = a ∨ pt c = b := fun c hn => by
    by_contra h
    rw [not_or] at h
    exact hc ⟨c, hn, h.1, h.2⟩
  rcases key 1 (by simp) with x | x <;> rcases key (-1) (by simp) with y | y <;>
    rcases key Complex.I (by simp) with z | z
  all_goals
    first
      | exact h1 (x.trans y.symm)
      | exact h2 (x.trans z.symm)
      | exact h3 (y.trans z.symm)

end IGBlueprint.Lib.N27_1
