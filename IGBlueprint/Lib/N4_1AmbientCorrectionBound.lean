import IGBlueprint.Lib.N4_1AmbientPoisson

/-! Only a neighborhood of the moving driver needs a divided-difference
estimate. Outside that neighborhood, separation in both charts bounds
the actual difference of the Poisson factors. -/
set_option autoImplicit false
noncomputable section
open Set Complex Metric
namespace IGBlueprint.Lib.N4_1

theorem ambient_correction_bound {f : ℂ → ℂ} {w z : ℂ} {a ε δ K A : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hw : w ≠ z) (hf : f w ≠ f z) (hd : deriv f w = (a:ℂ)) (ha : |a| ≤ A)
    (hsmall : ‖z-w‖ < ε → ‖driverCorrection f w z‖ ≤ K)
    (hfar : ε ≤ ‖z-w‖ → δ ≤ ‖f z-f w‖) :
    ‖driverCorrection f w z‖ ≤ K+(A/δ+1/ε) := by
  by_cases hz : ‖z-w‖ < ε
  · exact (hsmall hz).trans (le_add_of_nonneg_right (add_nonneg (div_nonneg hA hδ.le) (one_div_nonneg.2 hε.le)))
  · have hf' := hfar (le_of_not_gt hz)
    rw [correction_off hw hf,hd]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_div,Complex.norm_real, norm_one,norm_sub_rev (f w) (f z),norm_sub_rev w z]
    have h1 : |a|/‖f z-f w‖ ≤ A/δ :=
      (div_le_div_of_nonneg_right ha (hδ.le.trans hf')).trans (div_le_div_of_nonneg_left hA hδ hf')
    have h2 : 1/‖z-w‖ ≤ 1/ε := one_div_le_one_div_of_le hε (le_of_not_gt hz)
    exact (add_le_add h1 h2).trans (le_add_of_nonneg_left hK)

/-- An inverse neighborhood in the image ensures separation of every
other active point, by actual injectivity of the chart on its domain. -/
theorem ambient_inverse_neighborhood_separation {f : ℂ → ℂ} {D : Set ℂ} {w z : ℂ} {ε δ : ℝ}
    (hf : InjOn f D) (hz : z ∈ D) (hy : f z ∈ H)
    (hcover : ball (f w) δ ∩ H ⊆ f '' (ball w ε ∩ D))
    (hfar : ε ≤ ‖z-w‖) : δ ≤ ‖f z-f w‖ := by
  by_contra! h
  obtain ⟨v,hv,he⟩ := hcover ⟨by rwa [mem_ball,dist_eq_norm],hy⟩
  have hvz := hf hv.2 hz he
  have hvball := hv.1
  rw [hvz,mem_ball,dist_eq_norm] at hvball
  exact (not_lt_of_ge hfar) hvball

end IGBlueprint.Lib.N4_1
