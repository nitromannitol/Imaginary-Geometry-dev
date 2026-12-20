import IGBlueprint.Lib.N4_1TransportClock
import IGBlueprint.Lib.N4_1TransportNull
import IGBlueprint.Lib.N4_1TransportSlope

/-! On a chart interval, the transformed force satisfies the integral
equation in image capacity and spends zero time at the transformed
driver. The two mark coordinates are prescribed on the clock image. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem transport_force {T : ℝ} {s a w v W V : ℝ → ℝ} {f : ℝ → ℂ → ℂ} {O : Set ℂ}
    (hT : 0 ≤ T) (ho : IsOpen O) (hc : Convex ℝ O)
    (hs : ContinuousOn s (Icc 0 T)) (hz : s 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt s (a t ^ 2) t)
    (hO : ∀ t ∈ Icc 0 T, (w t : ℂ) ∈ O ∧ (v t : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc 0 T, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc 0 T, InjOn (f t) O)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (ha : ∀ t ∈ Icc 0 T, deriv (f t) (w t) = a t)
    (hW : ∀ t ∈ Icc 0 T, f t (w t) = W (s t))
    (hV : ∀ t ∈ Icc 0 T, f t (v t) = V (s t))
    (hv : ContinuousOn v (Icc 0 T))
    (he : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → w t ≠ v t ∧ HasDerivAt v (2/(v t-w t)) t)
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => (f u (v t)).re)
      (chartVelocity (f t) (w t) (v t)).re t)
    (hA : AbsolutelyContinuousOnInterval (fun u => (f u (v u)).re) 0 T) :
    IntervalIntegrable (fun u => 2/(V u - W u)) volume 0 (s T) ∧
      (∀ r ∈ Icc 0 (s T), V r = V 0 + ∫ u in (0 : ℝ)..r, 2/(V u - W u)) ∧
      ∀ᵐ r : ℝ, r ∈ Icc 0 (s T) → W r ≠ V r := by
  have hne (t : ℝ) (ht : t ∈ Icc 0 T) (hn : w t ≠ v t) : f t (w t) ≠ f t (v t) :=
    fun e => hn (Complex.ofReal_injective (hi t ht (hO t ht).1 (hO t ht).2 e))
  have ha' : ∀ᵐ t : ℝ, t ∈ Ioo 0 T →
      HasDerivAt (fun u => (f u (v u)).re) (a t ^ 2 * (2/(V (s t) - W (s t)))) t := by
    filter_upwards [he] with t ht ht'
    obtain ⟨hn,hd'⟩ := ht ht'
    have h := Ioo_subset_Icc_self ht'
    exact (real_mark_deriv ho hc ht' hf h₁ hv (fun u hu => (hO u hu).2) hd' (hF t ht')).congr_deriv
      (force_speed_real hn (hW t h) (hV t h) (hne t h hn) (ha t h))
  obtain ⟨hI,hEq⟩ := transfer_velocity (g := fun u => 2/(V u - W u)) hT hs hz hd hA ha'
  refine ⟨hI,?_,?_⟩
  · intro r hr
    have hr' : r ∈ Icc (s 0) (s T) := by rwa [hz]
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hT hs hr'
    simpa only [hV t ht,hV 0 (left_mem_Icc.mpr hT),hz,Complex.ofReal_re] using hEq t ht
  · apply clock_ae_transfer hT hs hz (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    filter_upwards [he] with t ht hu
    have h := Ioo_subset_Icc_self hu
    intro e
    exact hne t h (ht hu).1 (by rw [hW t h,hV t h,e])

end IGBlueprint.Lib.N4_1
