import IGBlueprint.Lib.N75_0Fin

/-! # Node 75.0, first clause in the direct form

`first_direct`: the noise read from the reciprocal center is a Brownian motion under the law of the ray itself, so no auxiliary space is needed.
`first_of_direct` derives the clause of `Corrected` with an auxiliary space from the direct form, for each choice of the parameters. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint

/-- The noise from time `s`, read from the reciprocal center. -/
def centerNoise (q ρ μ s : ℝ) (t : ℝ≥0) (x : PlaneRay) : ℝ :=
  -((ρ+2)*(x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)/2+q*μ*t)/Real.sqrt q

/-- **Node 75.0, first clause, direct form.** -/
theorem first_direct (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ s : ℝ, IsBrownianReal (fun (t : ℝ≥0) (x : PlaneRay) =>
      -((ρ+2)*(x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)/2+q*μ*t)/Real.sqrt q) (wpLaw q ρ μ) := by
  intro s
  obtain ⟨B, -, hB, he⟩ := driftStep q ρ μ hq hρ s
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  have h : (fun (t : ℝ≥0) (x : PlaneRay) =>
      -((ρ+2)*(x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)/2+q*μ*t)/Real.sqrt q) = B := by
    funext t x
    rw [he x t]
    field_simp
    ring
  rw [h]
  exact hB

theorem measurable_centerNoise {q ρ μ : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) (t : ℝ≥0) : Measurable (centerNoise q ρ μ s t) := by
  obtain ⟨B, hBm, -, he⟩ := driftStep q ρ μ hq hρ s
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  have h : centerNoise q ρ μ s t = B t := by
    funext x
    unfold centerNoise
    rw [he x t]
    field_simp
    ring
  rw [h]
  exact hBm t

/-- The first clause of `Corrected` follows from the direct form. -/
theorem first_of_direct (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ)
    (h : ∀ s : ℝ, IsBrownianReal (fun (t : ℝ≥0) (x : PlaneRay) =>
      -((ρ+2)*(x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)/2+q*μ*t)/Real.sqrt q) (wpLaw q ρ μ)) :
    ∀ s : ℝ, ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
      IsBrownianReal B N.law ∧
      HasLawOn N.law (fun ω t => -2*(Real.sqrt q*B t ω+q*μ*t)/(ρ+2))
        ((wpLaw q ρ μ).map (fun x t => x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s)) := by
  intro s
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  refine ⟨⟨PlaneRay, inferInstance, wpLaw q ρ μ⟩, centerNoise q ρ μ s, h s, ?_, ?_⟩
  · exact (Measurable.of_eval fun t =>
      ((((measurable_centerNoise hq hρ s t).const_mul _).add_const _).const_mul _).div_const _).aemeasurable
  · refine congrArg (fun F => (wpLaw q ρ μ).map F) (funext fun e => funext fun t => ?_)
    show -2*(Real.sqrt q*centerNoise q ρ μ s t e+q*μ*t)/(ρ+2) = _
    unfold centerNoise
    field_simp
    ring

end IGBlueprint.Lib.N75_0Fin
