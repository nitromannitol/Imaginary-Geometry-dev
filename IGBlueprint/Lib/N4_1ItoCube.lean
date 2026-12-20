import IGBlueprint.Lib.SemimartItoC

/-! Integrated cubic error in the scalar stopped Itô expansion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Topology Filter
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {s t : ℝ≥0}

theorem scalar_cube {M : ℝ≥0 → Ω → ℝ} {α : ℝ → Ω → ℝ} {K : ℝ}
    (hM : Martingale M 𝓕 P) (hb : ∀ t ω, |M t ω| ≤ K)
    (hc : ∀ ω, Continuous (M · ω))
    (hQ : Martingale (fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω) 𝓕 P)
    (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω)) (hst : s ≤ t) (C : ℝ) :
    (∀ n, Integrable (fun ω => C * cubeSum (fun _ : Unit => M) s t () n ω) P) ∧
    Tendsto (fun n => ∫ ω, C * cubeSum (fun _ : Unit => M) s t () n ω ∂P) atTop (𝓝 0) := by
  have hm (r) : Measurable (M r) :=
    ((hM.stronglyAdapted r).mono (𝓕.le r)).measurable
  have hi (n i) : Integrable
      (fun ω => |M (grid s t n (i+1)) ω - M (grid s t n i) ω| ^ 3) P := by
    refine integrable_of_abs_le (((hm _).sub (hm _)).abs.pow_const 3) (B := (K+K)^3) fun ω => ?_
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))) 3
  constructor
  · exact fun n => (integrable_finsetSum _ fun i _ => hi n i).const_mul _
  · have h := tendsto_sum_integral_abs_cube_density hM hb hc hQ hα0 hαK hαm hst
    have h' := h.const_mul C
    rw [mul_zero] at h'
    refine h'.congr fun n => ?_
    rw [integral_const_mul]
    exact congrArg (C * ·) (integral_finsetSum _ fun i _ => hi n i).symm

end IGBlueprint.Lib.N4_1
