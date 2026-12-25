import IGBlueprint.Lib.N29_7TerminalSetup

/-! # The seed of Theorem 1.6 and the values on the components cut off by the path -/

set_option autoImplicit false
noncomputable section
open MeasureTheory InteractingSLE
open scoped Real

namespace IGBlueprint.PrintedIV
open IGBlueprint

/-- The seed of Theorem 1.6 is good under its hypotheses `4 < K` and `α < -χ`. -/
theorem counter_good (K α β : ℝ) (hK : 4 < K) (hα : α < chi K) : (Seed.counter K α β).good := by
  have hK0 : (0 : ℝ) < K := by linarith
  refine ⟨hK0, ?_⟩
  have hs : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.2 hK0
  have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
  have hlam : lam K = π / Real.sqrt K := rfl
  have hchi : chi K = 2 / Real.sqrt K - Real.sqrt K / 2 := rfl
  have h1 : fullTurn * α / lam K = 2 * α * Real.sqrt K := by
    rw [hlam, fullTurn]
    field_simp
  have h2 : α * Real.sqrt K < 2 - K / 2 := by
    have h := mul_lt_mul_of_pos_right hα hs
    have h' : chi K * Real.sqrt K = 2 - K / 2 := by
      rw [hchi, sub_mul, div_mul_cancel₀ _ hs.ne']
      nlinarith
    rwa [h'] at h
  show -2 < 2 - K - fullTurn * α / lam K
  rw [h1]
  linarith

/-- Theorem 1.6, the harmonic mean on the components cut off by the path: a.s., at all times,
the mean is harmonic off the path and is the left limit at the time of loss. -/
theorem counter_hasBanks (K α β : ℝ) (hK : 4 < K) (hα : α < chi K) :
    ∀ᵐ e ∂(Seed.counter K α β).rayLaw, ∀ t : ℝ, e.hasBanks (Seed.counter K α β) t :=
  IGBlueprint.Lib.N29_7.Setup.ae_hasBanks _ (counter_good K α β hK hα)

end IGBlueprint.PrintedIV
