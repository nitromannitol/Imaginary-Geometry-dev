import IGBlueprint.Lib.N4_1SlabLive

/-! The image capacity clock reads the squared derivative. Its range
contains every intermediate capacity and the transformed drift has a
continuous primitive there, even when the pointwise drift is singular. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab
variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem monotone_clock : MonotoneOn p.s (Icc 0 (T : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.clock
  · rw [interior_Icc]
    exact fun t ht => (p.speed t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(p.speed t ht).deriv]
    exact sq_nonneg _

theorem clock_mem {u : ℝ} (hu : u ∈ Icc 0 (T : ℝ)) : p.s u ∈ Icc 0 (p.s T) := by
  refine ⟨?_,p.monotone_clock hu (right_mem_Icc.mpr T.coe_nonneg) hu.2⟩
  have h := p.monotone_clock (left_mem_Icc.mpr T.coe_nonneg) hu hu.1
  rwa [p.start] at h

theorem read_clock {u : ℝ} (hu : u ∈ Icc 0 (p.s T)) :
    ∃ t : ℝ≥0, t ≤ T ∧ p.s t = u := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.coe_nonneg p.clock
    (show u ∈ Icc (p.s 0) (p.s T) by rwa [p.start])
  exact ⟨⟨t,ht.1⟩,ht.2,he⟩

theorem clock_integral {t : ℝ≥0} (ht : t ≤ T) :
    p.s (cut T t) = ∫ u in (0 : ℝ)..t, p.a (cut T u.toNNReal)^2 := by
  have ha : Continuous (fun u : ℝ => p.a (cut T u.toNNReal)^2) :=
    (p.cont_slope.comp continuous_real_toNNReal).pow 2
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hd (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) t) : HasDerivAt p.s (p.a (cut T u.toNNReal)^2) u := by
    rw [cut_real ht (Ioo_subset_Icc_self hu)]
    exact p.speed u ⟨hu.1,hu.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩
  rw [cut_eq ht,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (p.clock.mono hsub) hd (ha.intervalIntegrable _ _),p.start,sub_zero]

variable [Fintype ι]

theorem image_integrable (b : ι → ℝ) :
    IntervalIntegrable (fun u => ∑ i, b i / (p.W u - p.V u i)) volume 0 (p.s T) := by
  have hi (i : ι) : IntervalIntegrable (fun u => b i / (p.W u - p.V u i)) volume 0 (p.s T) := by
    have he : (fun u => b i / (p.W u - p.V u i)) =
        fun u => (-b i / 2) * (2 / (p.V u i - p.W u)) := by
      funext u
      rw [← neg_sub (p.W u) (p.V u i),div_neg]
      ring
    rw [he]
    exact (p.image_force i).1.const_mul _
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset ι) (fun i _ => hi i)

theorem cont_innovation (q : ℝ) (b : ι → ℝ) (hW : ContinuousOn p.W (Icc 0 (p.s T))) :
    Continuous (p.innovation q b) := by
  have hs := p.clock.comp_continuous (cut_cont T) (cut_mem T)
  have hu (t : ℝ≥0) := p.clock_mem (cut_mem T t)
  have hp := intervalIntegral.continuousOn_primitive_interval'
    ((p.image_integrable b).div_const (Real.sqrt q)) left_mem_uIcc
  rw [uIcc_of_le (p.clock_mem (right_mem_Icc.mpr T.coe_nonneg)).1] at hp
  exact (((hW.comp_continuous hs hu).sub continuous_const).div_const _).sub
    (hp.comp_continuous hs hu)

end IGBlueprint.Lib.N4_1.SharedSlab
