import IGBlueprint.Lib.N4_1MovingEvaluation
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Foundations.Loewner.ConformalImage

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
