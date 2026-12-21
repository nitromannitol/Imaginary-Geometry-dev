import IGBlueprint.Lib.N4_1LocalMarkDeriv
import IGBlueprint.Lib.N4_1TransportClock
import IGBlueprint.Lib.N4_1TransportNull

/-! Transform a closed marked force along locally reflected charts.
The signed force primitive and the image clock handle a terminal
collision just as in the single-rectangle transport theorem. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem transport_force_local {T : ℝ} {s a w v W V : ℝ → ℝ} {f : ℝ → ℂ → ℂ}
    (hT : 0≤T) (hs : ContinuousOn s (Icc 0 T)) (hz : s 0=0)
    (hd : ∀ t∈Ioo 0 T, HasDerivAt s (a t^2) t)
    (ha : ∀ t∈Icc 0 T, deriv (f t) (w t)=a t)
    (hW : ∀ t∈Icc 0 T, f t (w t)=W (s t))
    (hV : ∀ t∈Icc 0 T, f t (v t)=V (s t))
    (hv : ContinuousOn v (Icc 0 T))
    (he : ∀ᵐ t : ℝ, t∈Ioo 0 T → w t≠v t ∧ HasDerivAt v (2/(v t-w t)) t)
    (hne : ∀ t∈Icc 0 T, w t≠v t → f t (w t)≠f t (v t))
    (hlocal : ∀ t∈Ioo 0 T, ∃ J O, IsOpen J ∧ t∈J ∧ J⊆Ioo 0 T ∧
      IsOpen O ∧ Convex ℝ O ∧
      (∀ u∈J, (v u:ℂ)∈O) ∧ (∀ u∈J, DifferentiableOn ℂ (f u) O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    (hF : ∀ t∈Ioo 0 T, HasDerivAt (fun u => (f u (v t)).re) (chartVelocity (f t) (w t) (v t)).re t)
    (hA : AbsolutelyContinuousOnInterval (fun u => (f u (v u)).re) 0 T) :
    IntervalIntegrable (fun u => 2/(V u-W u)) volume 0 (s T) ∧
      (∀ r∈Icc 0 (s T), V r=V 0+∫ u in (0:ℝ)..r,2/(V u-W u)) ∧
      ∀ᵐ r : ℝ, r∈Icc 0 (s T) → W r≠V r := by
  have ha' : ∀ᵐ t : ℝ, t∈Ioo 0 T →
      HasDerivAt (fun u => (f u (v u)).re) (a t^2*(2/(V (s t)-W (s t)))) t := by
    filter_upwards [he] with t ht ht'
    obtain ⟨hn,hd'⟩ := ht ht'
    have h := Ioo_subset_Icc_self ht'
    obtain ⟨J,O,hJ,htJ,hJT,hO,hconv,hvO,hf,h₁⟩ := hlocal t ht'
    exact (local_real_mark_deriv hJ hO hconv htJ hf h₁ (hv.mono (hJT.trans Ioo_subset_Icc_self))
      hvO hd' (hF t ht')).congr_deriv (force_speed_real hn (hW t h) (hV t h) (hne t h hn) (ha t h))
  obtain ⟨hI,hEq⟩ := transfer_velocity (g := fun u => 2/(V u-W u)) hT hs hz hd hA ha'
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

#print axioms IGBlueprint.Lib.N4_1.transport_force_local
