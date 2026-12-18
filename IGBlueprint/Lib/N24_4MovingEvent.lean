import IGBlueprint.Lib.N24_4JointIntegral

/-! Conditional decorrelation controls moving ray events uniformly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
namespace IGBlueprint.Lib.N24_4
open N24_5

theorem moving_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : ℕ → Ω → ℂ} (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfb : ∀ n, ∀ᵐ x ∂P, ‖f n x‖ ≤ 1) (hgb : ∀ n, ∀ᵐ x ∂P, ‖g n x‖ ≤ 1)
    (he : ∀ᵐ x ∂P, Tendsto (fun n => f n x - g n x) atTop (𝓝 0))
    {C : ℕ → Set Ω} (hC : ∀ n, MeasurableSet (C n)) :
    Tendsto (fun n => (∫ x in C n, f n x ∂P) - ∫ x in C n, g n x ∂P) atTop (𝓝 0) := by
  let h : ℕ → Ω → ℂ := fun n => (C n).indicator (fun x => f n x - g n x)
  have hs (n x) : ‖h n x‖ ≤ ‖f n x - g n x‖ := norm_indicator_le_norm_self _ _
  have hh : ∀ᵐ x ∂P, Tendsto (fun n => h n x) atTop (𝓝 0) := by
    filter_upwards [he] with x hx
    exact squeeze_zero_norm (fun n => hs n x) (tendsto_zero_iff_norm_tendsto_zero.1 hx)
  have hb (n) : ∀ᵐ x ∂P, ‖h n x‖ ≤ 2 := by
    filter_upwards [hfb n,hgb n] with x hx hy
    exact (hs n x).trans ((norm_sub_le _ _).trans (by linarith))
  have hl := tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
    (fun n => (((hf n).sub (hg n)).indicator (hC n)).aestronglyMeasurable)
    (integrable_const _) hb hh
  rw [integral_zero] at hl
  refine hl.congr fun n => ?_
  rw [integral_indicator (hC n)]
  simp only [Pi.sub_apply]
  rw [integral_sub]
  · exact ((integrable_const (1 : ℝ)).mono' (hf n).aestronglyMeasurable (hfb n)).integrableOn
  · exact ((integrable_const (1 : ℝ)).mono' (hg n).aestronglyMeasurable (hgb n)).integrableOn

end IGBlueprint.Lib.N24_4
