import IGBlueprint.Lib.N1_1ContactTime

/-! Shifted physical integrals up to a finite logarithmic time. In the
reciprocal case the integrand only has to be continuous along the image of
the time change. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {g X : ℝ → ℝ} {u : ℝ}

theorem tail_change (hg : Continuous g)
    (hx : ∀ r : ℝ, 0 ≤ r → X (u + physT g r) = g r)
    (s : ℝ≥0) {f : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 ≤ r → ContinuousAt (fun t => f (X t)) (u + physT g r))
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun r => f (X r)) volume 0 (u + t)) :
    (∫ t in (0 : ℝ)..u + physT g s, f (X t)) =
      (∫ t in (0 : ℝ)..u, f (X t)) + ∫ t in (0 : ℝ)..s, f (g t) * g t ^ 2 := by
  have hi₀ := hi 0 le_rfl
  rw [add_zero] at hi₀
  have hi₁ := hi (physT g s) (physT_nonneg _ s.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ (hi₀.symm.trans hi₁)]
  congr 1
  have hh := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := s)
    (g := fun t => f (X t)) (f := fun t => u + physT g t) (f' := fun t => g t ^ 2)
    (fun t _ => (hasDerivAt_physT hg t).const_add u) (hg.pow 2).continuousOn
    (by
      rintro _ ⟨r,hr,rfl⟩
      rw [uIcc_of_le s.coe_nonneg] at hr
      exact (hf r hr.1).continuousWithinAt)
  rw [physT_zero,add_zero] at hh
  rw [← hh]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le s.coe_nonneg] at ht
  simp only [Function.comp_apply,hx t ht.1]

theorem tail_reciprocal (hg : Continuous g) (hp : ∀ r, 0 < g r) (hc : Continuous X)
    (hx : ∀ r : ℝ, 0 ≤ r → X (u + physT g r) = g r)
    (s : ℝ≥0) (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun r => (X r)⁻¹) volume 0 (u + t)) :
    (∫ t in (0 : ℝ)..u + physT g s, (X t)⁻¹) =
      (∫ t in (0 : ℝ)..u, (X t)⁻¹) + ∫ t in (0 : ℝ)..s, g t := by
  have hh := tail_change hg hx s (f := fun z => z⁻¹)
    (fun r hr => hc.continuousAt.inv₀ (by rw [hx r hr]; exact (hp r).ne')) hi
  refine hh.trans (congrArg (fun a => (∫ t in (0 : ℝ)..u, (X t)⁻¹) + a) ?_)
  refine intervalIntegral.integral_congr fun t _ => ?_
  field_simp [(hp t).ne']

variable {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} {ω : Ω} {y : ℝ}

theorem tail_logs (hc : Continuous X) (hy : 0 < y) (hY : ∀ a, Continuous (Y · a))
    (h0 : Y 0 ω = 0) (hx : ∀ r : ℝ, 0 ≤ r →
      X (u + physT (sGap Y y ω) r) = sGap Y y ω r)
    (n : ℕ) (m σ : ℝ) (s : ℝ≥0) :
    let b := m + σ^2/2
    let t := u + physT (sGap Y y ω) s
    correctedTest b σ n X t = correctedTest b σ n X u + logM Y n y m σ s ω ∧
    testClock σ n X t = testClock σ n X u + logA Y n y σ s ω := by
  intro b t
  let g := sGap Y y ω
  have hg : Continuous g := continuous_sGap hY y ω
  have ht (f : ℝ → ℝ) (hf : Continuous f) :=
    tail_change hg hx s (f := f) (fun _ _ => (hf.comp hc).continuousAt)
      (fun _ _ => (hf.comp hc).intervalIntegrable _ _)
  have h₀ : X u = y := by
    simpa only [physT_zero,add_zero,sGap,Real.toNNReal_zero,h0,Real.exp_zero,mul_one]
      using hx 0 le_rfl
  have he : X t = y * Real.exp (Y s ω) := by
    simpa only [sGap,Real.toNNReal_coe] using hx s s.2
  constructor
  · have h := ht _ (continuous_generator n b σ)
    have hmul (r : ℝ) :
        drift b σ ((n + 1 : ℝ) * g r) / g r * g r^2 =
          drift b σ ((n + 1 : ℝ) * g r) * g r := by
      have hn : g r ≠ 0 := (sGap_pos hy ω r).ne'
      field_simp
    simp only [hmul] at h
    unfold correctedTest logM
    rw [he,h₀,h]
    dsimp only [b,g]
    ring
  · exact ht (fun z => bracket σ ((n + 1 : ℝ) * z))
      ((continuous_coefficients b σ).2.comp (continuous_const.mul continuous_id'))

end IGBlueprint.Lib.N1_1.GapCutoff
