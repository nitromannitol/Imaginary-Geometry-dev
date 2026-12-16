import IGBlueprint.Lib.MathlibAll

/-!
# Node 1.1, steps 4-5: the two clocks

"Until zero, in the clock `ds = dt/X²`, `Yₛ = log(Xₜ/x)`" (IG.tex 304-306), and "Itô and the
inverse clock" (IG.tex 315-316). Pathwise: if `X̃ₛ = g s` is a nonvanishing continuous path in the
`s`-clock, the physical time is `T s = ∫₀ˢ g²` and `τ` inverts `T`. Then
`∫₀^a h = ∫₀^{T a} h(τ v) / g(τ v)² dv` (`integral_clock_change`). With `h = b g` this turns the
drift `∫ b X̃ ds` into `∫ b / X dt`, where `X = X̃ ∘ τ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N1_1

/-- The physical time of an `s`-clock path. -/
def physT (g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, g r ^ 2

theorem hasDerivAt_physT {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ) :
    HasDerivAt (physT g) (g u ^ 2) u :=
  ((hg.pow 2).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem physT_zero (g : ℝ → ℝ) : physT g 0 = 0 := by simp [physT]

/-- **Change of clock.** -/
theorem integral_clock_change {g h τ : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u, g u ≠ 0)
    (hh : Continuous h) (hτ : Continuous τ) (hτT : ∀ u, τ (physT g u) = u) (a : ℝ) :
    ∫ u in (0 : ℝ)..a, h u = ∫ v in (0 : ℝ)..physT g a, h (τ v) / g (τ v) ^ 2 := by
  have hG : Continuous fun v => h (τ v) / g (τ v) ^ 2 :=
    (hh.comp hτ).div ((hg.comp hτ).pow 2) fun v => pow_ne_zero 2 (hg0 _)
  have key := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := a) (f := physT g)
    (f' := fun u => g u ^ 2) (fun u _ => hasDerivAt_physT hg u) (hg.pow 2).continuousOn hG
  rw [physT_zero] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Function.comp, hτT]
  field_simp [pow_ne_zero 2 (hg0 u)]
  rw [mul_div_assoc, div_self (hg0 u), mul_one]

end IGBlueprint.Lib.N1_1
