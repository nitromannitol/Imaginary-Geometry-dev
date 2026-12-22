import IGBlueprint.S10EndData

/-!
# Node 10.9, step S1: the statement

`MarksStatement`: node 10.7 for marks beyond an arbitrary positive position, in the form needed for 10.9.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_9MkFin

open IGBlueprint

/-- Node 10.7 for marks beyond the position `c₀` (bottom end) or below `c₀⁻¹` (top end). -/
def MarksStatement : Prop :=
  ∀ (k : ℝ) (_ : ordinary k) (s : Side) (e : End) (u : Wall) (_ : u.valid)
    (c₀ : ℝ) (_ : 0 < c₀), ∃ (m : ℕ) (C c ε : ℝ), 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ v : Wall, v.valid → v.bottom = u.bottom → v.steps.map Prod.snd = u.steps.map Prod.snd →
      (∀ i, if e = .bottom then c₀ ≤ v.pos i else v.pos i ≤ c₀⁻¹) → ∀ M, Middle M → ∀ d : ℝ, 0 < d →
        let r : SideRun := ⟨k,s,v,M⟩
        ∃ (T : TailPlan) (P : Measure (HField × (Leg → Curve))), T.allowed r ∧ T.samples r e m P ∧
          P.real {p | ¬ T.success r e m d ε p} ≤ C * Real.exp (-c*d)

end IGBlueprint.Lib.N10_9MkFin
