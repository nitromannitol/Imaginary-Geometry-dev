import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! At a spatial point the actual corrected restart mean difference
has the protected-stop limit, while its integrated innovation has
the terminal stochastic limit. The two limits agree also on the lost
set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- The pointwise bounded corrected stochastic integral and finite
variation correction identify the terminal mean difference. The
surviving points carry the harmonic profile and the lost points carry
zero by the collar estimate. -/
theorem ambient_point_difference_limit {g : ℕ → Ω → ℝ} {D : Ω → ℝ}
    (hgm : ∀ n, AEStronglyMeasurable (g n) P)
    (hlim : TendstoInMeasure P g atTop D)
    {A : Set Ω} {d : Ω → ℝ}
    (hactive : ∀ᵐ ω ∂P, ω ∈ A → Tendsto (fun n => g n ω) atTop (𝓝 (d ω)))
    (hlost : ∀ᵐ ω ∂P, ω ∉ A → Tendsto (fun n => g n ω) atTop (𝓝 0)) :
    D =ᵐ[P] A.indicator d := by
  have h : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (A.indicator d ω)) := by
    filter_upwards [hactive,hlost] with ω ha hl
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      exact ha hw
    · rw [indicator_of_notMem hw]
      exact hl hw
  exact tendstoInMeasure_ae_unique hlim (tendstoInMeasure_of_tendsto_ae hgm h)

/-- A corrected restart mean bounded by a fixed multiple of the
vanishing centered imaginary part tends to zero at a lost point. -/
theorem ambient_lost_difference_tendsto {g z : ℕ → Ω → ℝ} {A : Set Ω} {K : ℝ}
    (hgeom : ∀ᵐ ω ∂P, ω ∉ A →
      Tendsto (fun n => z n ω) atTop (𝓝 0) ∧ (∀ᶠ n in atTop, |g n ω| ≤ K*z n ω)) :
    ∀ᵐ ω ∂P, ω ∉ A → Tendsto (fun n => g n ω) atTop (𝓝 0) := by
  filter_upwards [hgeom] with ω hω h
  obtain ⟨hl,hbound⟩ := hω h
  refine squeeze_zero_norm' (hbound.mono fun n hn => by simpa only [Real.norm_eq_abs] using hn) ?_
  simpa only [mul_zero] using hl.const_mul K

end IGBlueprint.Lib.N4_1
