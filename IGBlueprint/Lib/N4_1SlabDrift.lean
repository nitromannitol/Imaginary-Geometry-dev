import IGBlueprint.Lib.N4_1SlabStop

/-! When the underlying Brownian motion is tilted, the remaining
driver term still has integrable variation, by the force equations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

variable {ι : Type} [Fintype ι] {T : ℝ≥0} (p : SharedSlab ι T)

theorem original_integrable (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : IntervalIntegrable R volume 0 T) :
    IntervalIntegrable (fun u => (∑ i, b i / (p.w u - p.v u i)) + R u) volume 0 T := by
  have hi (i : ι) : IntervalIntegrable (fun u => b i / (p.w u - p.v u i)) volume 0 T := by
    have h := (integrate_real_velocity T.coe_nonneg (p.ac i)
      (g := fun u => 2 / (p.v u i - p.w u)) ((p.ode i).mono fun _ hu h => (hu h).2)).1
    have he : (fun u => b i / (p.w u - p.v u i)) =
        fun u => (-b i / 2) * (2 / (p.v u i - p.w u)) := by
      funext u
      rw [← neg_sub (p.w u) (p.v u i),div_neg]
      ring
    rw [he]
    exact h.const_mul _
  have hsum : IntervalIntegrable (fun u => ∑ i, b i / (p.w u - p.v u i)) volume 0 T := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ : Finset ι)
      (fun i _ => hi i)
  exact hsum.add hR

theorem tilted_driver {q : ℝ} (hq : 0 < q) (b : ι → ℝ) {R : ℝ → ℝ}
    (hR : IntervalIntegrable R volume 0 T) (he : ContinuousOn (p.correction q b R) (Icc 0 (T : ℝ)))
    {β M : ℝ≥0 → ℝ}
    (hw : ∀ t ≤ T, p.w t = Real.sqrt q * β t +
       ∫ u in (0 : ℝ)..t, (∑ i, b i / (p.w u - p.v u i)) + R u)
    (hm : ∀ t ≤ T, M t = β t + ∫ u in (0 : ℝ)..t, p.correction q b R u) :
    IntervalIntegrable (p.drift q b R) volume 0 T ∧
      ∀ t ≤ T, p.w t / Real.sqrt q = M t + ∫ u in (0 : ℝ)..t, p.drift q b R u := by
  have hi := p.original_integrable b hR
  have hj := he.intervalIntegrable_of_Icc (μ := volume) T.coe_nonneg
  refine ⟨(hi.div_const _).sub hj,fun t ht => ?_⟩
  have hs : uIcc (0 : ℝ) t ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.coe_nonneg,uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  simp only [hw t ht,hm t ht,drift]
  rw [intervalIntegral.integral_sub ((hi.div_const (Real.sqrt q)).mono_set hs) (hj.mono_set hs),
    intervalIntegral.integral_div,add_div,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hq).ne']
  ring

theorem drift_bound {b : ℝ → ℝ} {K : ℝ} (hi : IntervalIntegrable b volume 0 T)
    (hL : (∫ u in (0 : ℝ)..T, 2 + |b u|) ≤ K) (t : ℝ≥0) :
    |∫ u in (0 : ℝ)..cut T t, b u| ≤ K := by
  have ht := cut_mem T t
  have hs : uIcc 0 (cut T t) ⊆ uIcc 0 (T : ℝ) := by
    rw [uIcc_of_le ht.1,uIcc_of_le T.coe_nonneg]
    exact Icc_subset_Icc_right ht.2
  have hh : IntervalIntegrable (fun u => 2 + |b u|) volume 0 T :=
    intervalIntegrable_const.add hi.abs
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  refine (intervalIntegral.integral_mono_on ht.1 (hi.abs.mono_set hs) (hh.mono_set hs)
    (fun _ _ => le_add_of_nonneg_left (by norm_num))).trans ?_
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun u => add_nonneg (by norm_num) (abs_nonneg (b u))) hh).trans hL

end IGBlueprint.Lib.N4_1.SharedSlab
