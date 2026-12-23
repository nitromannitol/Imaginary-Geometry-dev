import IGBlueprint.Lib.N11_4RgaKoe
import IGBlueprint.Lib.N11_4RgaZp
import IGBlueprint.Lib.N11_4RomFar
import IGBlueprint.Lib.N25_1ZeroOnly

/-!
# Node 11.4, the arrival gates: a chart is not thin beside a mark, the tools

`log_fn`: a test function which is `1` near a point and `0` a little farther off, with small energy.
`small_image`: if the derivative at one point of the scale `1` is small, the picture of all of them lies in a small disc.
`arc_conn`: the half circles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open QuantumZipper QuantumZipper.K3
open Lib.N11_4Rga (chain mem_cl im_cl)

theorem log_fn {η e : ℝ} (hη : 0 < η) (he : 0 < e) : ∃ v, 0 < v ∧ v < η ∧ ∀ q : ℂ, ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ E ≤ e ∧
    (∀ z, ‖z - q‖ ≤ v → u z = 1) ∧ ∀ z, η ≤ ‖z - q‖ → u z = 0 := by
  set C : ℝ := 2 * π * logCutoffConst ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set v := η * Real.exp (-(C / e + 1)) with hv
  have hv0 : 0 < v := mul_pos hη (Real.exp_pos _)
  have h3 : 0 ≤ C / e := div_nonneg hC0 he.le
  have hvη : v < η := mul_lt_of_lt_one_right hη ((Real.exp_lt_exp.2 (show -(C / e + 1) < 0 by linarith)).trans_eq Real.exp_zero)
  refine ⟨v, hv0, hvη, fun q => ?_⟩
  have h1 : 0 < v / 2 := by linarith
  have h2 : 2 * (v / 2) < η := by linarith
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff q (v / 2) η) := by
    unfold logCutoff
    exact (bubbleCutoff_contDiff_logCutoffRadial h1 h2).comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hout : ∀ z, η ≤ ‖z - q‖ → 1 - logCutoff q (v / 2) η z = 0 := fun z hz => by
    rw [bubbleCutoff_logCutoff_eq_one q h1 h2 hz, sub_self]
  refine ⟨fun z => 1 - logCutoff q (v / 2) η z, C / Real.log (η / (2 * (v / 2))), ⟨contDiff_const.sub hsm, ?_, ?_⟩, ?_, fun z hz => ?_, hout⟩
  · refine HasCompactSupport.intro (isCompact_closedBall q η) fun z hz => hout z ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    exact hz.le
  · have hfd : ∀ y, ‖fderiv ℝ (fun z => 1 - logCutoff q (v / 2) η z) y‖ ^ 2 = ‖fderiv ℝ (logCutoff q (v / 2) η) y‖ ^ 2 := fun y => by
      rw [fderiv_const_sub (1 : ℝ), norm_neg]
    simp_rw [hfd]
    exact N25_1.integral_norm_fderiv_logCutoff_sq_le q h1 h2
  · have e1 : Real.log (η / (2 * (v / 2))) = C / e + 1 := by
      rw [mul_div_cancel₀ _ two_ne_zero, hv, div_mul_cancel_left₀ hη.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [e1, div_le_iff₀ (by linarith), mul_add, mul_div_cancel₀ _ he.ne']
    linarith
  · show 1 - logCutoff q (v / 2) η z = 1
    rw [bubbleCutoff_logCutoff_eq_zero q h1 h2 (by linarith), sub_zero]

/-- The picture of the points at the scale `1` lies in a small disc when the derivative at one of them is small. -/
theorem small_image {τ R c : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hc : 0 < c) : ∃ ε > (0 : ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z : ℂ | 0 < z.im} →
    InjOn f {z : ℂ | 0 < z.im} → (∀ z : ℂ, 0 < z.im → f z ≠ 0) → ∀ q : ℂ, τ ≤ q.im → ‖q‖ ≤ R → ‖deriv f q‖ < ε →
      ∀ v : ℂ, τ ≤ v.im → ‖v‖ ≤ R → ‖f v - f q‖ ≤ c := by
  obtain ⟨K, hK1, hK⟩ := chain hτ hR
  have hK0 : 0 < K := by linarith
  refine ⟨c / (K * (2 * R)), by positivity, fun f hd hi h0 q hq hqR hs v hv hvR => ?_⟩
  have hconv : Convex ℝ ({z : ℂ | τ ≤ z.im} ∩ closedBall 0 R) := (convex_halfSpace_im_ge τ).inter (convex_closedBall 0 R)
  have h1 : ‖f v - f q‖ ≤ K * ‖deriv f q‖ * ‖v - q‖ := by
    refine hconv.norm_image_sub_le_of_norm_deriv_le (fun z hz => ?_) (fun z hz => ?_)
      ⟨hq, mem_closedBall_zero_iff.2 hqR⟩ ⟨hv, mem_closedBall_zero_iff.2 hvR⟩
    · exact hd.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds (hτ.trans_le hz.1))
    · exact (hK f hd hi h0 z q hz.1 hq (mem_closedBall_zero_iff.1 hz.2) hqR).2
  have h2 : ‖v - q‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  calc ‖f v - f q‖ ≤ K * ‖deriv f q‖ * ‖v - q‖ := h1
    _ ≤ K * (c / (K * (2 * R))) * (2 * R) := by gcongr
    _ = c := by field_simp

/-- The half circle about a point of the line. -/
theorem arc_conn (c r : ℝ) (hr : 0 ≤ r) : ∃ D : Set Sph, IsPreconnected D ∧ D ⊆ closure half ∧
    (∀ w : ℂ, 0 ≤ w.im → ‖w - c‖ = r → pt w ∈ D) ∧ ∀ p ∈ D, ∃ w : ℂ, p = pt w ∧ 0 ≤ w.im ∧ ‖w - c‖ = r := by
  set g : ℝ → Sph := fun t => pt ((c : ℂ) + (r : ℂ) * exp ((t : ℂ) * I)) with hg
  have hgc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have him : ∀ t : ℝ, ((c : ℂ) + (r : ℂ) * exp ((t : ℂ) * I)).im = r * Real.sin t := fun t => by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hin : ∀ t ∈ Icc 0 π, 0 ≤ ((c : ℂ) + (r : ℂ) * exp ((t : ℂ) * I)).im := fun t ht => by
    rw [him]; exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc ht)
  refine ⟨g '' Icc 0 π, isPreconnected_Icc.image _ hgc.continuousOn, ?_, fun w hw hwr => ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_cl (hin t ht)
  · refine ⟨arg (w - c), ⟨arg_nonneg_iff.2 (by simpa using hw), arg_le_pi _⟩, congrArg pt ?_⟩
    rw [← hwr, norm_mul_exp_arg_mul_I, add_sub_cancel]
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨_, rfl, hin t ht, ?_⟩
    rw [add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

end IGBlueprint.Lib.N11_4Awg
