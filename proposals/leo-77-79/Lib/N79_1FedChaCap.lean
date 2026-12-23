import IGBlueprint.Lib.N79_1FedCap

/-!
# `ChartStep`: the logarithmic coordinate of a cap

`capT o` is holomorphic on the disc of radius `3 R`, real and increasing on the real line, and takes the upper half to the upper half, injectively.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed.Cha

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1

variable {o : Opening}

theorem cap_im (z : ℂ) : (capT o z).im = -(o.lift z).re := by unfold capT; simp
theorem cap_re (z : ℂ) : (capT o z).re = (o.lift z).im := by unfold capT; simp

theorem cap_diff (hv : o.valid) : DifferentiableOn ℂ (capT o) (ball 0 (3 * o.R)) :=
  (opening_log_specs o hv.2.1 hv.2.2.1).1.1.const_mul _

theorem cap_exp (hv : o.valid) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 * o.R)) : Complex.exp (Complex.I * capT o z) = o.f z := by
  rw [← (opening_log_specs o hv.2.1 hv.2.2.1).1.2.2 z hz]
  unfold capT
  congr 1
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem im_pos (hv : o.valid) : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]

theorem f_disc (hv : o.valid) {z : ℂ} (h : 0 < z.im) : o.f z ∈ D := by
  have h1 := (opening_full_disk o (im_pos hv)).2.mapsTo (show z ∈ points hWin from h)
  exact interior_subset h1

theorem cap_up (hv : o.valid) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 * o.R)) (h : 0 < z.im) : 0 < (capT o z).im := by
  have h1 := mem_ball_zero_iff.1 (f_disc hv h)
  rw [← cap_exp hv hz, Complex.norm_exp, Real.exp_lt_one_iff] at h1
  simpa using h1

theorem real_in {x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) (3 * o.R) ↔ x ∈ Ioo (-(3 * o.R)) (3 * o.R) := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; rfl

theorem cap_real (hv : o.valid) {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) (3 * o.R)) : (capT o x).im = 0 := by
  rw [cap_im, (opening_real_arguments o hv.2.1 hv.2.2.1 x (real_in.1 hx)).1, neg_zero]

theorem cap_im_nonneg (hv : o.valid) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (3 * o.R)) (h : 0 ≤ z.im) : 0 ≤ (capT o z).im := by
  rcases h.lt_or_eq with h1 | h1
  · exact (cap_up hv hz h1).le
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    rw [e] at hz ⊢
    exact (cap_real hv hz).ge

theorem cap_inj (hv : o.valid) : InjOn (capT o) (H ∩ ball (0 : ℂ) (3 * o.R)) := fun a ha b hb e =>
  (opening_full_disk o (im_pos hv)).2.injOn ha.1 hb.1 (by rw [← cap_exp hv ha.2, ← cap_exp hv hb.2, e])

/-- A property which holds at the real points near `x₁` holds, in the coordinate `capT`, at the real points near its image. -/
theorem cap_near_real (hv : o.valid) {x₁ : ℝ} (hx : (x₁ : ℂ) ∈ ball (0 : ℂ) (3 * o.R)) {P : ℂ → Prop} (h : ∀ᶠ x : ℝ in 𝓝 x₁, P (capT o x)) :
    ∀ᶠ t : ℝ in 𝓝 (capT o x₁).re, P t := by
  have hop : IsOpen (Ioo (-(3 * o.R)) (3 * o.R)) := isOpen_Ioo
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hop.mem_nhds (real_in.1 hx)))
  have hmem : ∀ x ∈ Icc (x₁ - η / 2) (x₁ + η / 2), x ∈ ball x₁ η := fun x hx' => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx'.1, hx'.2]
  have hmono := (opening_real_gap o hv.2.1 hv.2.2.1).1
  have hlt : ∀ x y : ℝ, x ∈ Ioo (-(3 * o.R)) (3 * o.R) → y ∈ Ioo (-(3 * o.R)) (3 * o.R) → x < y → (capT o x).re < (capT o y).re := fun x y h1 h2 h3 => by
    have := hmono h1 h2 h3
    simp only at this
    rw [cap_re, cap_re]; linarith
  have m1 : x₁ - η / 2 ∈ Icc (x₁ - η / 2) (x₁ + η / 2) := ⟨le_rfl, by linarith⟩
  have m2 : x₁ + η / 2 ∈ Icc (x₁ - η / 2) (x₁ + η / 2) := ⟨by linarith, le_rfl⟩
  have l1 := hlt _ _ (hb _ (hmem _ m1)).2 (real_in.1 hx) (by linarith)
  have l2 := hlt _ _ (real_in.1 hx) (hb _ (hmem _ m2)).2 (by linarith)
  have hc : ContinuousOn (fun x : ℝ => (capT o x).re) (Icc (x₁ - η / 2) (x₁ + η / 2)) :=
    Complex.continuous_re.comp_continuousOn ((cap_diff hv).continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx' =>
      real_in.2 (hb _ (hmem x hx')).2)
  filter_upwards [Icc_mem_nhds l1 l2] with t ht
  obtain ⟨x, hx', e⟩ := intermediate_value_Icc (by linarith) hc ht
  have h1 := hb x (hmem x hx')
  have e2 : capT o x = t := Complex.ext (by simpa using e) (by simpa using cap_real hv (real_in.2 h1.2))
  rw [← e2]; exact h1.1

end IGBlueprint.Lib.N79_1Fed.Cha
