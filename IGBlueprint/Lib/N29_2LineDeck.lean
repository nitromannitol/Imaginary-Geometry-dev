import IGBlueprint.Lib.N29_2Drift

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint N29_1

theorem properLine_deck {f : ℝ → ℂ} (hf : ProperLine f) (j : ℤ) : ProperLine (deck j ∘ f) := by
  have hreal : Complex.re ∘ (deck j ∘ f) = Complex.re ∘ f := by
    funext s
    simp [Function.comp_def, deck, Complex.mul_re]
  refine ⟨hf.cont.add continuous_const, fun _ _ h => hf.inj (add_right_cancel h), ?_, ?_⟩
  · rw [hreal]; exact hf.lo
  · rw [hreal]; exact hf.hi


end IGBlueprint.Lib.N29_2
