import IGBlueprint.Lib.N6_3Inv

/-! Evaluation of the inverse chart on the closed upper half-plane. -/
set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N6_3Rest
open IGBlueprint
open QuantumZipper (fwdMapInv Hbar)
local notation "HH" => QuantumZipper.H

variable {W : ℝ → ℝ} {T : ℝ}

/-- The boundary extension of the unzipping map. -/
abbrev ext (W : ℝ → ℝ) (T : ℝ) : ℂ → ℂ := extendFrom HH (fwdMapInv W T)

theorem uz_pt {u : ℂ} (hu : u ∈ Hbar) : N6_3Inv.uzChart W T (pt u) = pt (ext W T u) := by
  have hf : N6_3Inv.foldI u = u := Complex.ext rfl (abs_of_nonneg hu)
  show pt (extendFrom HH (fwdMapInv W T) (N6_3Inv.foldI u)) = _
  rw [hf]

end IGBlueprint.Lib.N6_3Rest
