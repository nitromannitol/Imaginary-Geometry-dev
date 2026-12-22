import IGBlueprint.S10EndData
import IGBlueprint.Story
import IGBlueprint.Lib.N10_7Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 10.7. Uniformly in the middle and positions with all changes outside
the tested end. At most 2m comparisons, each charged at its full conditional
probability, plus one exponentially small error. -/
theorem n10_7 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid) :
    ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom → v.steps.map Prod.snd = u.steps.map Prod.snd →
      e.markFree v → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d) := by
  exact Lib.N10_7Fin.n10_7 k hk s e u hu

end IGBlueprint
