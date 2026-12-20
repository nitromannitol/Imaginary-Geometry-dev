import IGBlueprint.Lib.N4_1SlabDrift

/-! Each shared force remains on its original side of the driving
function. Even without separation its total variation is bounded by
the width of the interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

def sided (i : ι) : Prop :=
  (∀ u ∈ Icc 0 (T : ℝ), p.w u ≤ p.v u i) ∨ (∀ u ∈ Icc 0 (T : ℝ), p.v u i ≤ p.w u)

theorem force_size (i : ι) (h : p.sided i) :
    (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) ≤ p.right - p.left := by
  have h0 := p.forces i (left_mem_Icc.mpr T.coe_nonneg)
  have h1 := p.forces i (right_mem_Icc.mpr T.coe_nonneg)
  have he := (integrate_real_velocity T.coe_nonneg (p.ac i)
    (g := fun u => 2 / (p.v u i - p.w u)) ((p.ode i).mono fun _ hu h => (hu h).2)).2
    _ (right_mem_Icc.mpr T.coe_nonneg)
  rcases h with h|h
  · have e : (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) =
        ∫ u in (0 : ℝ)..T, 2 / (p.v u i - p.w u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      exact abs_of_nonneg (div_nonneg zero_le_two (sub_nonneg.mpr (h u hu)))
    rw [e]
    linarith [h0.1,h1.2]
  · have e : (∫ u in (0 : ℝ)..T, |2 / (p.v u i - p.w u)|) =
        ∫ u in (0 : ℝ)..T, -(2 / (p.v u i - p.w u)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le T.coe_nonneg] at hu
      exact abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_two
        (sub_nonpos.mpr (h u hu)))
    rw [e,intervalIntegral.integral_neg]
    linarith [h0.2,h1.1]

theorem weighted_size [Fintype ι] (b : ι → ℝ) (h : ∀ i, p.sided i) :
    (∫ u in (0 : ℝ)..T, |∑ i, b i / (p.w u - p.v u i)|) ≤
      ∑ i, |-b i / 2| * (p.right - p.left) := by
  have hi (i : ι) : IntervalIntegrable (fun u => 2 / (p.v u i - p.w u)) volume 0 T :=
    (integrate_real_velocity T.coe_nonneg (p.ac i)
      ((p.ode i).mono fun _ hu h => (hu h).2)).1
  have he : (fun u => ∑ i, b i / (p.w u - p.v u i)) =
      fun u => ∑ i, (-b i / 2) * (2 / (p.v u i - p.w u)) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (p.w u) (p.v u i),div_neg]
    ring
  have hi₁ := IntervalIntegrable.sum Finset.univ (fun i _ => (hi i).const_mul (-b i / 2))
  have hi₂ := IntervalIntegrable.sum Finset.univ (fun i _ => (hi i).abs.const_mul |-b i / 2|)
  rw [Finset.sum_fn] at hi₁ hi₂
  simp only [congrFun he]
  refine (intervalIntegral.integral_mono_on T.coe_nonneg hi₁.abs hi₂ ?_).trans ?_
  · intro u _
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun i => (-b i / 2) * (2 / (p.v u i - p.w u))) Finset.univ
  rw [intervalIntegral.integral_finsetSum fun i _ => (hi i).abs.const_mul |-b i / 2|]
  simp only [intervalIntegral.integral_const_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p.force_size i (h i)) (abs_nonneg _)

end IGBlueprint.Lib.N4_1.SharedSlab
