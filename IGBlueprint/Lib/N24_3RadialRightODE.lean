import IGBlueprint.Lib.N24_3RadialAssembly
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- The radial vector field is continuous along a continuous
trajectory living strictly inside the disk. -/
theorem radial_field_continuousOn {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    {y : ℝ→ℂ} (hy : ContinuousOn y (Icc 0 (T:ℝ)))
    (hyD : MapsTo y (Icc 0 (T:ℝ)) D) :
    ContinuousOn (fun t=>radField W t (y t)) (Icc 0 (T:ℝ)) := by
  have hw : Continuous (fun t : ℝ=>cis (-W t.toNNReal)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
      ((hW.comp continuous_real_toNNReal).neg) |>.mul continuous_const)
  have hp : ContinuousOn (fun t=>y t*cis (-W t.toNNReal)) (Icc 0 (T:ℝ)) :=
    hy.mul hw.continuousOn
  have hn (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : 1-y t*cis (-W t.toNNReal)≠0 := by
    intro he
    have h : ‖y t*cis (-W t.toNNReal)‖=1 := by
      rw [←sub_eq_zero.1 he,norm_one]
    rw [norm_mul,norm_cis,mul_one] at h
    exact (mem_ball_zero_iff.1 (hyD ht)).ne h
  unfold radField radQ
  exact hy.mul ((continuousOn_const.add hp).div (continuousOn_const.sub hp) hn)

/-- Right derivatives of the radial Loewner trajectories suffice
for the actual frozen two-sided-within-interval ODE. This integral
form passes from shrinking hull asymptotics to DiskSol, including
both finite endpoints. -/
theorem diskSol_of_right_radial_derivative {W : Angle} (hW : Continuous W)
    {T : ℝ≥0} {z : ℂ} {y : ℝ→ℂ}
    (h0 : y 0=z) (hy : ContinuousOn y (Icc 0 (T:ℝ)))
    (hyD : MapsTo y (Icc 0 (T:ℝ)) D)
    (hright : ∀ t∈Ioo (0:ℝ) T,HasDerivWithinAt y (radField W t (y t)) (Ioi t) t) :
    DiskSol W T z y := by
  let F := fun t=>radField W t (y t)
  have hFc : ContinuousOn F (Icc 0 (T:ℝ)) := radial_field_continuousOn hW hy hyD
  have hI (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : IntervalIntegrable F volume 0 t :=
    (hFc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have he (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : y t=z+∫ s in (0:ℝ)..t,F s := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hy.mono (Icc_subset_Icc_right ht.2))
      (fun r hr=>hright r ⟨hr.1,hr.2.trans_le ht.2⟩) (hI t ht)
    rw [h0] at h
    rw [h]
    abel
  refine ⟨h0,hyD,fun t ht=>?_⟩
  letI : Fact (t∈Icc 0 (T:ℝ)) := ⟨ht⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right
    (s:=Icc 0 (T:ℝ)) (t:=Icc 0 (T:ℝ)) (hI t ht)
    (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hFc t ht)
  exact (h.const_add z).congr (fun u hu=>he u hu) (he t ht)

end IGBlueprint.Lib.N24_3
