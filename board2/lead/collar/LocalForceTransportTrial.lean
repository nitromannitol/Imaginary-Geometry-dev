import IGBlueprint.Lib.N4_1TransportClock
import IGBlueprint.Lib.N4_1TransportNull
import IGBlueprint.Lib.N4_1TransportSlope

/-! The derivative of a real mark only uses its local reflected
chart at the current time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem local_real_mark_deriv {J : Set ℝ} (hJ : IsOpen J) {t d b : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {v : ℝ → ℝ}
    (ho : IsOpen O) (hc : Convex ℝ O) (ht : t ∈ J)
    (hf : ∀ u ∈ J, DifferentiableOn ℂ (f u) O)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    (hv : ContinuousOn v (J)) (hvO : ∀ u ∈ J, (v u : ℂ) ∈ O)
    (hd : HasDerivAt v d t) (hb : HasDerivAt (fun u => (f u (v t)).re) b t) :
    HasDerivAt (fun u => (f u (v u)).re) (b + (deriv (f t) (v t)).re * d) t := by
  let A := fun u => dslope (f u) (v t) (v u)
  have hA : ContinuousOn A (J) := by
    apply continuousOn_iff_continuous_domRestrict.2
    refine continuous_dslope_family (X := J) (f := fun u : J => f u)
      (w := fun _ => (v t : ℂ)) (v := fun u : J => (v u : ℂ))
      ho hc continuous_const ?_ (fun _ => hvO t ht)
      (fun u => hvO u u.property) (fun u => hf u u.property) ?_
    · exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.1 hv)
    · exact continuousOn_chart_restrict (g := fun u => deriv (f u)) h₁ subset_rfl
  have ha : ContinuousAt A t :=
    hA.continuousAt (hJ.mem_nhds ht)
  refine moving_real_deriv (f := fun u x => (f u x).re) hb hd
    (fun u => (A u).re) ?_ ?_
  · have he : A t = deriv (f t) (v t) := dslope_same _ _
    rw [← he]
    exact (Complex.continuous_re.continuousAt.comp ha).tendsto
  · intro u
    have h := congrArg Complex.re (sub_smul_dslope (f u) (v t : ℂ) (v u : ℂ))
    simpa only [smul_eq_mul,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero,zero_mul,A] using h.symm

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.local_real_mark_deriv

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
