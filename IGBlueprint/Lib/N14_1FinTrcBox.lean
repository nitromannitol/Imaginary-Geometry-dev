import IGBlueprint.Lib.N14_1FinTrcBoxMod
import IGBlueprint.Lib.N14_1FinTrcDefs

/-!
# Node 11.4 for models without returns, step 2: the boxes

* `fits_of_arm`: every arm has a box near the level 0.
* `fits_of_model`: every `Model` has a box in each window (the conditions on the returns are not needed).
* **`boxEx`**: the step `BoxEx`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrcBox

variable {a θ : ℝ} {Γ γ : Curve}

/-- An arm has a box. -/
theorem fits_of_arm (h : Arm (4 * a) (2 * θ) Γ) (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < Real.pi / 8) : ∃ G, Fits a θ G Γ := by
  have hp := Real.pi_pos
  obtain ⟨G, τ, r, hr, c1, c2, c3, c4, c5⟩ := h.exists_box (φ' := 7 * θ / 4) (b := a / 4) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h4 := c5 (-4) (by norm_num)
  have h5 := c5 5 (by norm_num)
  refine ⟨G, c1, c2, c3, c4, τ + r * (-4), τ + r * 5, h4.1.1.le, by linarith, h5.1.2.le, ?_, ?_, axis_image hr c5⟩
  · rw [← h4.2]; norm_num
  · rw [← h5.2]; norm_num

/-- The picture of a model is an arm. -/
theorem arm_turn (h : Model a θ γ) (e : End) : Arm (4 * a) (2 * θ) (turn e γ) := by
  cases e
  · exact arm_of_model h
  · exact (arm_of_model h).turned

/-- Every model has a box in each window. -/
theorem fits_of_model (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < Real.pi / 8) (h : Model a θ γ) (e : End) :
    ∃ G, Fits a θ G (turn e γ) := fits_of_arm (arm_turn h e) ha hθ hθ'

/-- **Step 2.** Every model has a box in each window. -/
theorem boxEx : BoxEx := fun _ _ ha hθ hθ' _ h e => fits_of_model ha hθ hθ' h.toModel e

end IGBlueprint.Lib.N14_1FinTrc
