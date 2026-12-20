import IGBlueprint.Lib.N4_1SlabChange

/-! Continuous evaluation of the stopped transition derivatives in
old time, including the two-time evaluation of the velocity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1.SharedSlab

def cut (T t : ℝ≥0) : ℝ := ↑(min t T)

theorem cut_mem (T t : ℝ≥0) : cut T t ∈ Icc 0 (T : ℝ) :=
  ⟨NNReal.coe_nonneg _,NNReal.coe_le_coe.mpr (min_le_right _ _)⟩

theorem cut_cut (T t : ℝ≥0) : cut T (min t T) = cut T t := by simp [cut]
theorem cut_eq {t T : ℝ≥0} (ht : t ≤ T) : cut T t = t := by rw [cut,min_eq_left ht]

theorem cut_real {u : ℝ} {t T : ℝ≥0} (ht : t ≤ T) (hu : u ∈ Icc 0 (t : ℝ)) :
    cut T u.toNNReal = u := by
  have h := Real.toNNReal_le_toNNReal hu.2
  rw [Real.toNNReal_coe] at h
  rw [cut_eq (h.trans ht),Real.coe_toNNReal _ hu.1]

theorem cut_int {t T : ℝ≥0} (ht : t ≤ T) (g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..t, g (cut T u.toNNReal)) = ∫ u in (0 : ℝ)..t, g u := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le t.coe_nonneg] at hu
  dsimp only
  rw [cut_real ht hu]

theorem cut_cont (T : ℝ≥0) : Continuous (cut T) :=
  NNReal.continuous_coe.comp (continuous_id.min continuous_const)

variable {ι : Type} {T : ℝ≥0} (p : SharedSlab ι T)

theorem cont_driver : Continuous (fun t => p.w (cut T t)) :=
  p.cont.comp_continuous (cut_cont T) (cut_mem T)

theorem cont_cut_deriv {g : ℝ → ℂ → ℂ}
    (hg : ContinuousOn (fun u : ℝ × ℂ => g u.1 u.2) (Icc 0 (T : ℝ) ×ˢ p.O)) :
    Continuous (fun t => (g (cut T t) (p.w (cut T t))).re) := by
  have h := (cut_cont T).prodMk (Complex.continuous_ofReal.comp p.cont_driver)
  exact Complex.continuous_re.comp (hg.comp_continuous h
    (fun t => ⟨cut_mem T t,p.driver_mem _ (cut_mem T t)⟩))

theorem cont_slope : Continuous (fun t => p.a (cut T t)) := by
  refine (p.cont_cut_deriv (g := fun u => deriv (p.f u)) p.first).congr ?_
  intro t
  rw [p.slope _ (cut_mem T t),Complex.ofReal_re]

theorem cont_curvature (q : ℝ) : Continuous (fun t => p.curvature q (cut T t)) :=
  (continuous_const.mul
    (p.cont_cut_deriv (g := fun u => deriv (deriv (p.f u))) p.second)).div_const _

theorem cont_slice (q : ℝ) :
    Continuous (fun u : ℝ≥0 × ℝ≥0 => p.sliceSpeed q (cut T u.1) (cut T u.2)) := by
  have h := ((cut_cont T).comp (continuous_fst (Y := ℝ≥0))).prodMk
    (Complex.continuous_ofReal.comp (p.cont_driver.comp continuous_snd))
  exact (Complex.continuous_re.comp (p.velocity.comp_continuous h
    (fun u => ⟨cut_mem T u.1,p.driver_mem _ (cut_mem T u.2)⟩))).div_const _

end IGBlueprint.Lib.N4_1.SharedSlab
