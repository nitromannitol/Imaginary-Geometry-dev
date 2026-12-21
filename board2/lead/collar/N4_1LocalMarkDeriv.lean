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
