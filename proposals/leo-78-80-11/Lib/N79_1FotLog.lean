import IGBlueprint.Lib.N79_1FotLoc

/-!
# Node 79.1, second line: the logarithm of a disc chart near a point of the circle

`log_chart`: a chart `g` of a domain, near a point of the circle with a finite value other than 0, is `exp ∘ φ` in the variable `w`, `u = cis θ₀ exp (-w)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib

theorem log_chart {g : SphereMap} {U : Region} (hX : Extended g disc U) {θ₀ : ℝ} {z₀ : ℂ} (hz0 : z₀ ≠ 0) (hz₀ : pt z₀ = g (cpt θ₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ φ : ℂ → ℂ, ContinuousOn φ (cbox δ δ) ∧ DifferentiableOn ℂ φ (box δ δ) ∧ InjOn φ (box δ δ) ∧
      (∀ w ∈ cbox δ δ, g (pt (cis θ₀ * Complex.exp (-w))) = pt (Complex.exp (φ w)) ∧ Complex.exp (φ w) ∈ ball z₀ ε) ∧
      ∀ w ∈ box δ δ, pt (Complex.exp (φ w)) ∈ U := by
  -- the chart in the variable `w`
  set m : ℂ → ℂ := fun w => cis θ₀ * Complex.exp (-w) with hm
  have hmc : Continuous m := by fun_prop
  have hmn : ∀ w, ‖m w‖ = Real.exp (-w.re) := fun w => by
    rw [hm]; simp only [norm_mul]; rw [cis, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.neg_re]
  have hmD : ∀ w : ℂ, 0 < w.re → m w ∈ D := fun w hw => mem_ball_zero_iff.2 (by rw [hmn, Real.exp_lt_one_iff]; linarith)
  have hmD' : ∀ w : ℂ, 0 ≤ w.re → pt (m w) ∈ closure disc := fun w hw => by
    have : m w ∈ closure D := by
      rw [show closure D = closedBall 0 1 from closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hmn, Real.exp_le_one_iff]; linarith
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, this, rfl⟩
  have hR : ContinuousOn (fun w => g (pt (m w))) {w | 0 ≤ w.re} := hX.2.comp (OnePoint.continuous_coe.comp hmc).continuousOn hmD'
  have hg0 : g (pt (m 0)) = pt z₀ := by rw [hz₀]; show g (pt (cis θ₀ * Complex.exp (-0))) = g (pt (cis θ₀)); simp
  have hO : IsOpen (pt '' (ball z₀ (min ε (‖z₀‖ / 2)))) := OnePoint.isOpenMap_coe _ isOpen_ball
  have hmin : 0 < min ε (‖z₀‖ / 2) := lt_min hε (half_pos (norm_pos_iff.2 hz0))
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.mem_nhdsWithin_iff.1 ((hR 0 (by simp)) (hO.mem_nhds (by
    show g (pt (m 0)) ∈ _; rw [hg0]; exact mem_image_of_mem pt (mem_ball_self hmin))))
  set δ := min (δ₀ / 3) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  set ψ : ℂ → ℂ := fun w => value (g (pt (m w))) with hψ
  have hin : ∀ w ∈ cbox δ δ, g (pt (m w)) = pt (ψ w) ∧ ψ w ∈ ball z₀ (min ε (‖z₀‖ / 2)) := fun w hw => by
    have h3 : w ∈ ball (0 : ℂ) δ₀ := by
      rw [mem_ball_zero_iff]
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg hw.1.1] at this
      have h4 : δ ≤ δ₀ / 3 := min_le_left _ _
      linarith [hw.1.2, hw.2]
    obtain ⟨y, hy, he⟩ := hnear ⟨h3, hw.1.1⟩
    have he' : pt y = g (pt (m w)) := he
    have h5 : ψ w = y := by show value (g (pt (m w))) = y; rw [← he']; rfl
    rw [h5]; exact ⟨he'.symm, hy⟩
  have hψc : ContinuousOn ψ (cbox δ δ) := fun w hw =>
    (N4_5.continuousAt_value (by show g (pt (m w)) ≠ pole; rw [(hin w hw).1]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt
      ((hR w hw.1.1).mono fun w hw => hw.1.1)
  have hψd : DifferentiableOn ℂ ψ (box δ δ) := fun w hw => by
    have h3 := hX.1.2.2.2.2 (m w) (mem_image_of_mem pt (hmD w hw.1.1)) (by rw [(hin w (box_sub hw)).1]; exact OnePoint.coe_ne_infty _)
    exact (DifferentiableAt.comp (g := localCoord g) w h3 (by fun_prop)).differentiableWithinAt
  have hψi : InjOn ψ (box δ δ) := fun w hw w' hw' he => by
    have h3 : g (pt (m w)) = g (pt (m w')) := by rw [(hin w (box_sub hw)).1, (hin w' (box_sub hw')).1, he]
    have h4 := OnePoint.coe_injective (hX.1.2.2.1.injOn (mem_image_of_mem pt (hmD w hw.1.1)) (mem_image_of_mem pt (hmD w' hw'.1.1)) h3)
    have h5 : Complex.exp (-w) = Complex.exp (-w') := mul_left_cancel₀ (by unfold cis; exact Complex.exp_ne_zero _) h4
    have h6 : δ ≤ 1 := min_le_right _ _
    have a1 := abs_lt.1 hw.2
    have a2 := abs_lt.1 hw'.2
    have := Real.pi_gt_three
    exact neg_injective (Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith)
      (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; linarith) h5)
  -- the logarithm
  have hsl : ∀ w ∈ cbox δ δ, ψ w / z₀ ∈ Complex.slitPlane := fun w hw => by
    refine Complex.mem_slitPlane_of_norm_lt_one (z := ψ w / z₀ - 1) ?_ |> fun h => by simpa using h
    have h3 := (mem_ball_iff_norm.1 (hin w hw).2).trans_le (min_le_right _ _)
    rw [show ψ w / z₀ - 1 = (ψ w - z₀) / z₀ by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hz0)]
    linarith [norm_pos_iff.2 hz0]
  set φ : ℂ → ℂ := fun w => Complex.log (ψ w / z₀) + Complex.log z₀ with hφ
  have hφe : ∀ w ∈ cbox δ δ, Complex.exp (φ w) = ψ w := fun w hw => by
    rw [hφ]; simp only
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hsl w hw)), Complex.exp_log hz0]; field_simp
  have hφc : ContinuousOn φ (cbox δ δ) := ((hψc.div_const z₀).clog hsl).add continuousOn_const
  have hφd : DifferentiableOn ℂ φ (box δ δ) := ((hψd.div_const z₀).clog fun w hw => hsl w (box_sub hw)).add_const _
  have hφi : InjOn φ (box δ δ) := fun w hw w' hw' he => hψi hw hw' (by rw [← hφe w (box_sub hw), ← hφe w' (box_sub hw'), he])
  refine ⟨δ, hδ0, φ, hφc, hφd, hφi, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hφe w hw]; exact ⟨(hin w hw).1, ball_subset_ball (min_le_left _ _) (hin w hw).2⟩
  · rw [hφe w (box_sub hw), ← (hin w (box_sub hw)).1]; exact hX.1.2.2.1.mapsTo (mem_image_of_mem pt (hmD w hw.1.1))

end IGBlueprint.Lib.N79_1Fot
