import IGBlueprint.Lib.N11_4TrimChoiceConn
import IGBlueprint.Lib.N11_4GateNear

/-! # Node 11.4: two hypotheses which are fields of the records

`PastHalf` is the field `path_half` of `MidChord.OK`, and `GateNear` is the fields `low` and `early` of `TrimGateAt`. -/

set_option autoImplicit false
set_option linter.style.header false

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib

theorem pastHalf_of_ok (κ : Shape) : Choice.PastHalf κ := by
  intro J₀ J₁ r₀ r₁ ρ N₀ B₀ phys W S x₀ _ _ _ _ x hx
  exact hx.path_half

theorem gateNear_of_gate {J₀ J₁ : Junction} {κ : Shape} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
    {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x : MidChord} (g : TrimGateAt J₀ J₁ κ phys W x) :
    GateNear J₀ J₁ κ phys x :=
  ⟨g.low, g.early⟩

end IGBlueprint.Lib.N11_4
