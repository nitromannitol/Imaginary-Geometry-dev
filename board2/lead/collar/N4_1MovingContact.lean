import IGBlueprint.Lib.N4_1MovingChart

/-! At a moving force contact the regularized correction is
continuous in any protected local reflected rectangle. The
rectangles may vary with the time and with the force. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem correction_cont_of_local_rectangles {I : Set ℝ} {f : ℝ → ℂ → ℂ} {w v : ℝ → ℝ}
    (hw : ContinuousOn w I) (hv : ContinuousOn v I)
    (hlocal : ∀ t∈I, ∃ J O, J⊆I ∧ J∈𝓝[I] t ∧ IsOpen O ∧ Convex ℝ O ∧
      (∀ u∈J, (w u:ℂ)∈O ∧ (v u:ℂ)∈O) ∧
      (∀ u∈J, DifferentiableOn ℂ (f u) O ∧ InjOn (f u) O ∧ deriv (f u) (w u)≠0) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (J ×ˢ O)) :
    ContinuousOn (fun t => driverCorrection (f t) (w t) (v t)) I := by
  intro t ht
  obtain ⟨J,O,hJI,hJ,hO,hconv,hmem,hhol,h₁,h₂⟩ := hlocal t ht
  have hc : ContinuousOn (fun u => driverCorrection (f u) (w u) (v u)) J := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_correction (X := J) (f := fun u => f u)
      (w := fun u => (w u:ℂ)) (v := fun u => (v u:ℂ)) hO hconv
      (Complex.continuous_ofReal.comp (hw.mono hJI).domRestrict)
      (Complex.continuous_ofReal.comp (hv.mono hJI).domRestrict)
      (fun u => (hmem u u.2).1) (fun u => (hmem u u.2).2)
      (fun u => (hhol u u.2).1) (fun u => (hhol u u.2).2.1)
      (fun u => (hhol u u.2).2.2)
      (continuousOn_chart_restrict (g := fun t => deriv (f t)) h₁ subset_rfl)
      (continuousOn_chart_restrict (g := fun t => deriv (deriv (f t))) h₂ subset_rfl)
  exact (hc t (mem_of_mem_nhdsWithin ht hJ)).mono_of_mem_nhdsWithin hJ

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.correction_cont_of_local_rectangles
