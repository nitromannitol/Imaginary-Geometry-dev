import IGBlueprint.Lib.N4_1TubeCurveAC
import IGBlueprint.Lib.N4_1TubeMarkDeriv
import IGBlueprint.Lib.N4_1TransportClock
import IGBlueprint.Lib.N4_1TransportNull
import IGBlueprint.Lib.N4_1TransportSlope

/-! The actual image-force primitive follows from the protected
space-time region of that force, including the original
closed-horizon collision times. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 400000 in
theorem transport_force_region {T : ℝ≥0} {s a w v W V : ℝ → ℝ} {f : ℝ → ℂ → ℂ}
    (hs : ContinuousOn s (Icc 0 (T:ℝ))) (hz : s 0=0)
    (hd : ∀ t∈Ioo 0 (T:ℝ), HasDerivAt s (a t^2) t)
    (ha : ∀ t∈Icc 0 (T:ℝ), deriv (f t) (w t)=a t)
    (hW : ∀ t∈Icc 0 (T:ℝ), f t (w t)=W (s t))
    (hV : ∀ t∈Icc 0 (T:ℝ), f t (v t)=V (s t))
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (he : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) → w t≠v t ∧ HasDerivAt v (2/(v t-w t)) t)
    (hne : ∀ t∈Icc 0 (T:ℝ), w t≠v t → f t (w t)≠f t (v t))
    {O : Set (ℝ≥0 × ℝ)}
    (hO : RealChartRegion T
      (fun t x => (f (min t T:ℝ≥0) (x:ℂ)).re)
      (fun t x => (deriv (f (min t T:ℝ≥0)) (x:ℂ)).re)
      (fun t x => (deriv (deriv (f (min t T:ℝ≥0))) (x:ℂ)).re/2)
      (fun t x => (deriv (deriv (deriv (f (min t T:ℝ≥0)))) (x:ℂ)).re/2)
      (fun p => (chartVelocity (f (min p.1 T:ℝ≥0)) (w (min p.1 T:ℝ≥0)) (p.2:ℂ)).re) O)
    (hgraph : ∀ t∈Icc 0 T, (t,v t)∈O) :
    IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 (s T) ∧
      (∀ r∈Icc 0 (s T), V r=V 0+∫ u in (0:ℝ)..r,2/(V u-W u)) ∧
      ∀ᵐ r : ℝ, r∈Icc 0 (s T) → W r≠V r := by
  have hT := T.coe_nonneg
  have hτ (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : ((min t.toNNReal T:ℝ≥0):ℝ)=t := by
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2),Real.coe_toNNReal _ ht.1]
  have hA := chart_curve_ac hv hO hgraph
  have hA' : AbsolutelyContinuousOnInterval (fun t => (f t (v t)).re) 0 T := by
    refine hA.congr ?_
    intro t ht
    rw [uIcc_of_le hT] at ht
    simp only [hτ t ht]
  have ha' : ∀ᵐ t : ℝ, t∈Ioo 0 (T:ℝ) →
      HasDerivAt (fun u => (f u (v u)).re) (a t^2*(2/(V (s t)-W (s t)))) t := by
    filter_upwards [he] with t ht ht'
    obtain ⟨hn,hd'⟩ := ht ht'
    have hi := Ioo_subset_Icc_self ht'
    have htv := hgraph t.toNNReal ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht'.2.le⟩
    rw [Real.coe_toNNReal _ ht'.1.le] at htv
    have h := chart_region_mark_deriv hO ht' hd' htv
    simp only [hτ t hi] at h
    have h' : HasDerivAt (fun u => (f u (v u)).re)
        ((chartVelocity (f t) (w t) (v t)).re+(deriv (f t) (v t)).re*(2/(v t-w t))) t := by
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      simp only [hτ u (Ioo_subset_Icc_self hu)]
    exact h'.congr_deriv (force_speed_real hn (hW t hi) (hV t hi) (hne t hi hn) (ha t hi))
  obtain ⟨hI,hEq⟩ := transfer_velocity (g := fun u => 2/(V u-W u)) hT hs hz hd hA' ha'
  refine ⟨hI,?_,?_⟩
  · intro r hr
    have hr' : r∈Icc (s 0) (s T) := by rwa [hz]
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hT hs hr'
    simpa only [hV t ht,hV 0 (left_mem_Icc.mpr hT),hz,Complex.ofReal_re] using hEq t ht
  · apply clock_ae_transfer hT hs hz (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    filter_upwards [he] with t ht hu
    have h := Ioo_subset_Icc_self hu
    intro e
    exact hne t h (ht hu).1 (by rw [hW t h,hV t h,e])

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.transport_force_region
