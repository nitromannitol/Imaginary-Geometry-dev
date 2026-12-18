import IGBlueprint.Lib.N24_4CharProduct

/-! Take the late-cut limit before sending the separation to infinity.
The covariance itself needs no measurable choice of limiting vector. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4

theorem exp_product_limit {a : ℕ → ℂ} {b c : ℕ → ℕ → ℂ} {v : ℕ → ℕ → ℝ}
    {A : ℂ} {B C : ℕ → ℂ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : ∀ n, Tendsto (b n) atTop (𝓝 (B n)))
    (hc : ∀ n, Tendsto (c n) atTop (𝓝 (C n)))
    (hu : ∀ᶠ m in atTop, ‖a m‖ ≤ 1) (hw : ∀ n, ∀ᶠ m in atTop, ‖b n m‖ ≤ 1)
    (he : ∀ n, ∀ᶠ m in atTop, c n m = a m * b n m * Complex.exp (-(v n m : ℂ)))
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ m in atTop, |v n m| < ε) :
    Tendsto (fun n => C n - A * B n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ => Complex.exp (-(t : ℂ))) 0 := by fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hcont (ε/2) (by positivity)
  filter_upwards [hv δ hδ] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt (b := ε/2) (le_of_tendsto ((hc n).sub (ha.mul (hb n))).norm ?_) (by linarith)
  filter_upwards [hn,he n,hu,hw n] with m hm he' hu' hw'
  have H := h (show dist (v n m) 0 < δ by simpa [Real.dist_eq] using hm)
  simp only [Complex.ofReal_zero,neg_zero,Complex.exp_zero,dist_eq_norm] at H
  change ‖c n m - a m * b n m‖ ≤ ε/2
  rw [he',← mul_sub_one,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hu' (norm_nonneg _) hw')).trans H.le

end IGBlueprint.Lib.N24_4
