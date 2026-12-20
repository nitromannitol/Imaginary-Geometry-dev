import IGBlueprint.Lib.N4_1TransportAC
import IGBlueprint.Lib.N4_1MovingChart
import IGBlueprint.Lib.N4_1ChartVelocity
import Mathlib.Analysis.Complex.RealDeriv

/-! The derivative of a real mark in a time-dependent reflected
holomorphic coordinate. The divided difference includes the diagonal. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem real_mark_deriv {T t d b : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {v : ℝ → ℝ}
    (ho : IsOpen O) (hc : Convex ℝ O) (ht : t ∈ Ioo 0 T)
    (hf : ∀ u ∈ Icc 0 T, DifferentiableOn ℂ (f u) O)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc 0 T ×ˢ O))
    (hv : ContinuousOn v (Icc 0 T)) (hvO : ∀ u ∈ Icc 0 T, (v u : ℂ) ∈ O)
    (hd : HasDerivAt v d t) (hb : HasDerivAt (fun u => (f u (v t)).re) b t) :
    HasDerivAt (fun u => (f u (v u)).re) (b + (deriv (f t) (v t)).re * d) t := by
  let A := fun u => dslope (f u) (v t) (v u)
  have hA : ContinuousOn A (Icc 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.2
    refine continuous_dslope_family (X := Icc 0 T) (f := fun u : Icc 0 T => f u)
      (w := fun _ => (v t : ℂ)) (v := fun u : Icc 0 T => (v u : ℂ))
      ho hc continuous_const ?_ (fun _ => hvO t (Ioo_subset_Icc_self ht))
      (fun u => hvO u u.property) (fun u => hf u u.property) ?_
    · exact Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.1 hv)
    · exact continuousOn_chart_restrict (g := fun u => deriv (f u)) h₁ subset_rfl
  have ha : ContinuousAt A t :=
    hA.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
  refine moving_real_deriv (f := fun u x => (f u x).re) hb hd
    (fun u => (A u).re) ?_ ?_
  · have he : A t = deriv (f t) (v t) := dslope_same _ _
    rw [← he]
    exact (Complex.continuous_re.continuousAt.comp ha).tendsto
  · intro u
    have h := congrArg Complex.re (sub_smul_dslope (f u) (v t : ℂ) (v u : ℂ))
    simpa only [smul_eq_mul,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero,zero_mul,A] using h.symm

theorem force_speed_real {w z a x y : ℝ} {f : ℂ → ℂ}
    (hne : w ≠ z) (hx : f w = x) (hy : f z = y) (hi : f w ≠ f z)
    (ha : deriv f w = a) :
    (chartVelocity f w z).re + (deriv f z).re * (2/(z-w)) = a^2 * (2/(y-x)) := by
  have h := chartVelocity_force (f := f) (Complex.ofReal_injective.ne hne) hi
  rw [hx,hy,ha,← Complex.ofReal_sub,← Complex.ofReal_sub,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_div,
    ← Complex.ofReal_pow,← Complex.ofReal_mul] at h
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using congrArg Complex.re h

end IGBlueprint.Lib.N4_1
