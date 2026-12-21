import IGBlueprint.Lib.N4_1SegmentFamily
import Mathlib.Analysis.Calculus.Deriv.Slope
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Foundations.Loewner.ConformalImage


/-! Recover the time derivative of a moving holomorphic chart at a
fixed coordinate from the time derivative along a Loewner trajectory.
Continuity of the first spatial derivative suffices, including at a
trajectory that stays fixed for part of the time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N4_1

theorem hasDerivAt_fixed_of_moving {J : Set ℝ} {O : Set ℂ} (hJ : IsOpen J)
    (hO : IsOpen O) (hconv : Convex ℝ O) {f : ℝ → ℂ → ℂ} {p G : ℝ → ℂ}
    (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun q : ℝ × ℂ => deriv (f q.1) q.2) (J ×ˢ O))
    (hp : ContinuousOn p J) (hpO : MapsTo p J O) {t : ℝ} (ht : t ∈ J)
    {v u : ℂ} (hv : HasDerivAt p v t) (hu : HasDerivAt G u t)
    (heq : EqOn G (fun s => f s (p s)) J) :
    HasDerivAt (fun s => f s (p t)) (u - deriv (f t) (p t) * v) t := by
  let D := fun s => dslope (f s) (p t) (p s)
  have hD : ContinuousOn D J := by
    apply continuousOn_iff_continuous_domRestrict.2
    let g : J → ℂ → ℂ := fun s => f s.1
    have h₁ : ContinuousOn (fun q : J × ℂ => deriv (g q.1) q.2) (univ ×ˢ O) :=
      hdf.comp (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        (fun q hq => ⟨q.1.2,hq.2⟩)
    exact continuous_dslope_family hO hconv continuous_const
      (continuousOn_iff_continuous_domRestrict.1 hp) (fun _ => hpO ht) (fun s => hpO s.2)
      (fun s => hf s.1 s.2) h₁
  have hlimD : Tendsto D (𝓝[≠] t) (𝓝 (deriv (f t) (p t))) := by
    have hc : Tendsto D (𝓝[≠] t) (𝓝 (D t)) := (hD.continuousAt (hJ.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto D (𝓝[≠] t) (𝓝 (dslope (f t) (p t) (p t))) at hc
    rwa [dslope_same] at hc
  have hlim := hu.tendsto_slope.sub (hlimD.mul hv.tendsto_slope)
  apply hasDerivAt_iff_tendsto_slope.2
  refine hlim.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hJ.mem_nhds ht)] with s hs
  have h := eq_add_mul_dslope (f s) (p t) (p s)
  change slope G t s - D s * slope p t s = slope (fun r => f r (p t)) t s
  rw [slope_def_module,slope_def_module,slope_def_module,heq hs,heq ht]
  simp only [D,Complex.real_smul]
  rw [h]
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.hasDerivAt_fixed_of_moving


/-! The moving-chart differential identity follows directly from the
original and image Loewner equations and the exact chart conjugation.
It applies to the whole passive-target composite as well. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem actual_chart_pde {W V : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V)
    {J : Set ℝ} (hJ : IsOpen J) {O : Set ℂ} (hO : IsOpen O) (hconv : Convex ℝ O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t ∈ J, DifferentiableOn ℂ (f t) O)
    (hdf : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O))
    {T S : ℝ} {w v : ℂ} (hw : w ∈ H \ fwdHull W T) (hv : v ∈ H \ fwdHull V S)
    (hJT : J ⊆ Ioo 0 T) {s : ℝ → ℝ} (hs : MapsTo s J (Ioo 0 S))
    (hp : MapsTo (fun t => gmap W t w) J O)
    (heq : ∀ t ∈ J, gmap V (s t) v = f t (gmap W t w))
    {t : ℝ} (ht : t ∈ J) (hdriver : f t (W t : ℂ) = (V (s t) : ℂ))
    (hclock : HasDerivAt s ((deriv (f t) (W t)).re ^ 2) t)
    (hreal : (deriv (f t) (W t)).im = 0) :
    let z := gmap W t w
    HasDerivAt (fun r => f r z)
      (2 * deriv (f t) (W t) ^ 2 / (f t z - f t (W t)) - 2 * deriv (f t) z / (z-W t)) t := by
  intro z
  have hT : 0 ≤ T := (hJT ht).1.le.trans (hJT ht).2.le
  have hS : 0 ≤ S := (hs ht).1.le.trans (hs ht).2.le
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self (hJT ht)
  have hst : s t ∈ Icc 0 S := Ioo_subset_Icc_self (hs ht)
  have hpc : ContinuousOn (fun r => gmap W r w) J :=
    ((Ito.continuousOn_fwdMap_time' hW hT hw).add (continuous_ofReal.comp hW).continuousOn).mono
      (hJT.trans Ioo_subset_Icc_self)
  have hpd : HasDerivAt (fun r => gmap W r w) (2/fwdMap W t w) t :=
    (Ito.hasDerivWithinAt_fwdMap_add hW hT hw ht').hasDerivAt
      (mem_of_superset (Ioo_mem_nhds (hJT ht).1 (hJT ht).2) Ioo_subset_Icc_self)
  have hGd : HasDerivAt (fun r => gmap V (s r) v)
      (((deriv (f t) (W t)).re ^ 2 : ℝ) • (2/fwdMap V (s t) v)) t :=
    ((Ito.hasDerivWithinAt_fwdMap_add hV hS hv hst).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds (hs ht).1 (hs ht).2) Ioo_subset_Icc_self)).scomp t hclock
  have h := hasDerivAt_fixed_of_moving hJ hO hconv hf hdf hpc hp ht hpd hGd heq
  refine h.congr_deriv ?_
  have hden : z - (W t : ℂ) = fwdMap W t w := by simp [z,gmap]
  have hden' : f t z - f t (W t) = fwdMap V (s t) v := by
    rw [show f t z = gmap V (s t) v from (heq t ht).symm,hdriver,gmap,add_sub_cancel_right]
  have hd : (deriv (f t) (W t)) = ((deriv (f t) (W t)).re : ℂ) := Complex.ext (by simp) (by simpa using hreal)
  rw [hden,hden',hd,Complex.real_smul,ofReal_pow]
  simp only [ofReal_re]
  dsimp [z]
  ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_chart_pde
