import IGBlueprint.Lib.N4_1ClockAE

/-! Integrating the Loewner comparison on a fixed reflected circle
identifies the speed without differentiating at a moving pole. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set
open scoped Real
namespace IGBlueprint.Lib.N4_1

theorem clock_from_flow {O : Set ℂ} {a b r : ℝ} {c : ℂ}
    (ho : IsOpen O) (hsub : closedBall c r ⊆ O) (hab : a ≤ b)
    (w : ℝ → ℂ) (f : ℝ → ℂ → ℂ) (s t : ℝ → ℂ)
    (hw : ∀ u ∈ Icc a b, w u ∈ ball c r)
    (hf : ∀ u ∈ Icc a b, DifferentiableOn ℂ (f u) O)
    (hi : ∀ u ∈ Ioo a b, InjOn (f u) O)
    (ha : ∀ u ∈ Ioo a b, deriv (f u) (w u) ≠ 0) :
    let V := fun u z => 2*s u/(f u z - f u (w u)) - 2*t u*deriv (f u) z/(z-w u)
    IntegrableOn (fun p : ℝ × ℝ => deriv (circleMap c r) p.2 * V p.1 (circleMap c r p.2))
      (uIoc a b ×ˢ uIoc 0 (2*π)) →
    (∀ x ∈ Ioo a b, ∀ᵐ θ : ℝ, θ ∈ uIoc 0 (2*π) →
      (∫ u in a..x, V u (circleMap c r θ)) =
        f x (circleMap c r θ) - f a (circleMap c r θ)) →
    ∀ᵐ u : ℝ, u ∈ Ioo a b → s u = deriv (f u) (w u) ^ 2 * t u := by
  intro V hI he
  have h₀ := left_mem_Icc.mpr hab
  have hr := dist_nonneg.trans_lt (mem_ball.mp (hw a h₀))
  refine clock_ae ho hsub hab w f s t (fun u h => hw u (Ioo_subset_Icc_self h))
    (fun u h => hf u (Ioo_subset_Icc_self h)) hi ha ?_ ?_
  · rw [intervalIntegrable_iff]
    simp only [circleIntegral,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [uIoc_of_le Real.two_pi_pos.le, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hI
    exact hI.integral_prod_left
  · intro x hx
    refine integrated_velocity_zero hr.le ((hf a h₀).mono hsub)
      ((hf x (Ioo_subset_Icc_self hx)).mono hsub) V (hI.mono_set ?_) (he x hx)
    rw [uIoc_of_le hab,uIoc_of_le hx.1.le]
    exact fun _ h => ⟨⟨h.1.1,h.1.2.trans hx.2.le⟩,h.2⟩

end IGBlueprint.Lib.N4_1
