import IGBlueprint.Lib.N1_1Flat

/-! Uniform pathwise bounds and continuity for the stopped smooth tests. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω : Type*} {X : Ω → ℝ → ℝ}

theorem continuous_tests (b σ : ℝ) (n k : ℕ) (ω : Ω) (hc : Continuous (X ω)) :
    Continuous (fun t => correctedTest b σ n (X ω) (cap X k t ω)) ∧
    Continuous (fun t => testClock σ n (X ω) (cap X k t ω)) := by
  have hcap : Continuous (fun t => cap X k t ω) := NNReal.continuous_coe.min continuous_const
  exact ⟨(((smooth_test n).continuous.comp (hc.comp hcap)).sub continuous_const).sub
    ((continuous_primitive0 ((continuous_generator n b σ).comp hc)).comp hcap),
    (continuous_primitive0 ((continuous_coefficients b σ).2.comp
      ((continuous_const (y := (n + 1 : ℝ))).mul hc))).comp hcap⟩

theorem test_bounds (b σ x : ℝ) (k : ℕ)
    (hc : ∀ ω, Continuous (control X · ω)) :
    ∃ C Q : ℝ, ∀ ω, (∀ s, 0 ≤ X ω s) → X ω 0 = x →
      (∀ t : ℝ≥0, IntervalIntegrable (fun s => (X ω s)⁻¹) volume 0 t) →
      ∀ n t, ‖correctedTest b σ n (X ω) (cap X k t ω)‖ ≤ C ∧
        ‖correctedTest b σ n (X ω) (cap X k t ω)^2 - testClock σ n (X ω) (cap X k t ω)‖ ≤ Q := by
  obtain ⟨D,Q,hD,hQ,hb⟩ := compensator_bounds b σ
  let C := (k : ℝ) + x + x + D * k
  refine ⟨C,C^2 + Q * k,fun ω hn hx hi n t => ?_⟩
  let u := min t (exitT (control X) k ω)
  have hu : (u : ℝ) ≤ k := by
    exact_mod_cast (show u ≤ (k : ℝ≥0) from (min_le_right _ _).trans (exitT_le _ _ _))
  have h0 : |control X 0 ω| ≤ ((k : ℝ≥0) : ℝ) := by simp [control]
  have hle := (le_abs_self _).trans (abs_le_of_le_exitT hc h0
    (show u ≤ exitT (control X) k ω from min_le_right _ _))
  simp only [control,NNReal.coe_natCast] at hle
  have h1 := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hle)
  have h2 := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hle)
  obtain ⟨hF,hG⟩ := hb (X ω) u hn u.2 (hi u) n
  have ht (s : ℝ) : ‖test n (X ω s)‖ ≤ X ω s :=
    (Real.norm_eq_abs _).trans_le ((test_bound _ _).trans_eq (abs_of_nonneg (hn s)))
  have hM : ‖correctedTest b σ n (X ω) u‖ ≤ C :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((ht u).trans (by linarith)) ((ht 0).trans_eq hx)))
      (hF.trans (mul_le_mul_of_nonneg_left h2 hD)))
  rw [show cap X k t ω = (u : ℝ) from (NNReal.coe_min _ _).symm]
  refine ⟨hM,(norm_sub_le _ _).trans (add_le_add ?_
    (hG.trans (mul_le_mul_of_nonneg_left hu hQ)))⟩
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hM _

end IGBlueprint.Lib.N1_1.GapCutoff
