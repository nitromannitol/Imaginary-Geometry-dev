import IGBlueprint.Lib.N26_3_Types

/-! 26.3: a single phase separates nearby reals, and all phases separate reals almost surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem phase_inj {r x y : ℝ} (hr : 0 < r) (h : |x - y| < r)
    (he : cis (2 * Real.pi / r * x) = cis (2 * Real.pi / r * y)) : x = y := by
  obtain ⟨m, hm⟩ := (N21_1.cis_eq_one_iff _).1 ((N21_1.cis_sub_eq_one_iff _ _).2 he)
  have hxy : x - y = (m : ℝ) * r := by
    have h2 : 2 * Real.pi / r * (x - y) = 2 * Real.pi / r * ((m : ℝ) * r) := by
      rw [mul_sub, hm]
      field_simp
    exact mul_left_cancel₀ (div_ne_zero Real.two_pi_pos.ne' hr.ne') h2
  have hm1 : |(m : ℝ)| < 1 := by
    rw [hxy, abs_mul, abs_of_pos hr] at h
    exact (mul_lt_iff_lt_one_left hr).1 h
  have h0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
  rw [h0, Int.cast_zero, zero_mul, sub_eq_zero] at hxy
  exact hxy

theorem ae_real_of_cis {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {x y : Ω → ℝ}
    (h : ∀ c : ℝ, ∀ᵐ ω ∂P, cis (c * x ω) = cis (c * y ω)) : x =ᵐ[P] y := by
  have hn : ∀ᵐ ω ∂P, ∀ n : ℕ, cis (2 * Real.pi / ((n : ℝ) + 1) * x ω) =
      cis (2 * Real.pi / ((n : ℝ) + 1) * y ω) := ae_all_iff.2 fun n => h _
  filter_upwards [hn] with ω hω
  obtain ⟨n, hlt⟩ := exists_nat_gt |x ω - y ω|
  exact phase_inj (r := (n : ℝ) + 1) (by positivity) (by linarith) (hω n)

end IGBlueprint.Lib.N26_3
