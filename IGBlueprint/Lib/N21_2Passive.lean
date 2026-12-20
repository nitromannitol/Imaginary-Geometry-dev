import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.N20_1V
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N21_2
open IGBlueprint

/-- The corrected separator, in the absolute angular coordinate, has
exactly the same cotangent drift as the intact old point. -/
theorem passive_cut_integral {e : PlaneRay} {s : ℝ}
    (h : IGBlueprint.Lib.N21_3.PassiveFrom e.U e.X s) (t : ℝ≥0) :
    e.cut (s+t)-e.U (s+t)=e.cut s-e.U s+∫ u in (0:ℝ)..t,Real.cot (e.cut (s+u.toNNReal)/2) := by
  have he := (h.2.2 t).2.2
  unfold cotInt at he
  simp only [NNReal.coe_zero,add_zero,Real.sqrt_one,one_mul,mul_zero,zero_mul,sub_zero,zero_add] at he
  have hi : (∫ u in (0:ℝ)..t,Real.cot (e.cut (s+u.toNNReal)/2))= -(∫ u in (0:ℝ)..t,Real.cot (e.X (s+u.toNNReal)/2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    exact IGBlueprint.Lib.N21_3.cot_two_pi_sub _
  rw [hi]
  unfold PlaneRay.cut fullTurn
  norm_num only [show (2:ℝ)/2=1 by norm_num,one_mul] at he
  rw [he]
  ring

/-- Every intact old point integrates the continuous drift on its compact
surviving interval, with the original absolute angle. -/
theorem oldPoint_corrected_integral {e : PlaneRay} {s t : ℝ} (hst : s≤t) (hU : Continuous e.U)
    {g : ℝ→ℝ} (hg : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn ∧
      HasDerivWithinAt g (Real.cot ((g u+e.U u)/2)) (Icc s t) u)
    (v : ℝ≥0) (hv : s+v≤t) :
    g (s+v)=g s+∫ u in (0:ℝ)..v,Real.cot ((g (s+u.toNNReal)+e.U (s+u.toNNReal))/2) := by
  let f (u : ℝ) := g (s+u)
  let d (u : ℝ) := Real.cot ((g (s+u)+e.U (s+u))/2)
  have hmaps : MapsTo (fun u : ℝ => s+u) (Icc 0 (v:ℝ)) (Icc s t) := fun u hu => ⟨by linarith [hu.1],by linarith [hu.2,hv]⟩
  have hgc : ContinuousOn g (Icc s t) := fun u hu => (hg u hu).2.continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 (v:ℝ)) := hgc.comp (continuous_const.add continuous_id).continuousOn hmaps
  have hdc : ContinuousOn d (Icc 0 (v:ℝ)) := by
    have hc : ContinuousOn (fun u : ℝ => (g (s+u)+e.U (s+u))/2) (Icc 0 (v:ℝ)) :=
      (hfc.add ((hU.comp (continuous_const.add continuous_id)).continuousOn)).div_const 2
    have he : d=fun u => Real.cos ((g (s+u)+e.U (s+u))/2)/Real.sin ((g (s+u)+e.U (s+u))/2) := funext fun _ => Real.cot_eq_cos_div_sin _
    rw [he]
    exact (Real.continuous_cos.comp_continuousOn hc).div (Real.continuous_sin.comp_continuousOn hc) (fun u hu => by
      have h := (hg (s+u) (hmaps hu)).1
      unfold fullTurn at h
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne')
  have hder (u : ℝ) (hu : u∈Ioo 0 (v:ℝ)) : HasDerivWithinAt f (d u) (Ioi u) u := by
    have h := ((hg (s+u) (hmaps (Ioo_subset_Icc_self hu))).2.comp u ((hasDerivAt_id u).const_add s).hasDerivWithinAt hmaps)
    have hd : HasDerivWithinAt f (d u) (Icc 0 (v:ℝ)) u := by simpa only [f,d,Function.comp_def,mul_one] using h
    exact (hd.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le v.2 hfc hder (hdc.intervalIntegrable_of_Icc v.2)
  have he : (∫ u in (0:ℝ)..v,d u)=∫ u in (0:ℝ)..v,Real.cot ((g (s+u.toNNReal)+e.U (s+u.toNNReal))/2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc (0:ℝ) (v:ℝ) := (uIcc_of_le (show (0:ℝ)≤(v:ℝ) from v.2)) ▸ hu
    simp only [d,Real.coe_toNNReal _ hu'.1]
  have hh := he.symm.trans hFTC
  simp only [f,add_zero] at hh
  rw [hh,add_comm (g s),sub_add_cancel]
  rfl

end IGBlueprint.Lib.N21_2
