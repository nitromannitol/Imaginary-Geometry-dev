import IGBlueprint.Lib.N4_1SlabClock

/-! Read the transported driving noise from the current driver and
force locations. This does not require measuring the singular drift
as an integral over a random interval. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem compensator_read (q : ℝ) (b : ι → ℝ) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ)) :
    p.compensator q b t =
      (∑ i, (-b i / 2) * (p.V (p.s t) i - p.V 0 i)) / Real.sqrt q := by
  have hs := p.clock_mem ht
  have hsub : uIcc 0 (p.s t) ⊆ uIcc 0 (p.s T) := by
    rw [uIcc_of_le hs.1,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  have he : (fun u => ∑ i, b i / (p.W u - p.V u i)) =
      fun u => ∑ i, (-b i / 2) * (2 / (p.V u i - p.W u)) := by
    funext u
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (p.W u) (p.V u i),div_neg]
    ring
  rw [compensator,intervalIntegral.integral_div,he,
    intervalIntegral.integral_finsetSum fun i _ =>
      (((p.image_force i).1.mono_set hsub).const_mul (-b i / 2))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul,(p.image_force i).2.1 _ hs,add_sub_cancel_left]

theorem innovation_read (q : ℝ) (b : ι → ℝ) (t : ℝ≥0) :
    p.innovation q b t = (p.W (p.s (cut T t)) - p.W 0 -
      ∑ i, (-b i / 2) * (p.V (p.s (cut T t)) i - p.V 0 i)) / Real.sqrt q := by
  rw [innovation,p.compensator_read q b (cut_mem T t),← sub_div]

theorem innovation_size (q : ℝ) (b : ι → ℝ) {A : ℝ} {D : ι → ℝ} (t : ℝ≥0)
    (hw : |p.W (p.s (cut T t)) - p.W 0| ≤ A)
    (hv : ∀ i, |p.V (p.s (cut T t)) i - p.V 0 i| ≤ D i) :
    |p.innovation q b t| ≤ (A + ∑ i, |-b i / 2| * D i) / Real.sqrt q := by
  rw [p.innovation_read,abs_div,abs_of_nonneg (Real.sqrt_nonneg q)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (abs_sub _ _).trans (add_le_add hw ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

end IGBlueprint.Lib.N4_1.SharedSlab
