import IGBlueprint.Lib.N11_1FinRail
import IGBlueprint.Lib.N11_1WidRail
import IGBlueprint.Lib.N11_1WidLoc

/-! # Node 11.1 for wider gates: maps of a rectangle with real rails -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

theorem rf_norm {f : ℂ → ℂ} {C : ℝ} (hb : ∀ z ∈ lowBox, ‖f z‖ ≤ C) :
    ∀ z ∈ box J (-Hh) Hh, ‖rf f z‖ ≤ C := fun z hz => by
  rcases le_or_gt 0 z.im with h | h
  · rw [rf_up h]
    exact hb z ⟨hz.1, h, hz.2.2⟩
  · rw [rf_down h, Complex.norm_conj]
    exact hb _ ⟨by rw [Complex.conj_re]; exact hz.1, by
      rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩

theorem rf_im {f : ℂ → ℂ} {ε a : ℝ} (hb : ∀ z ∈ lowBox, |z.re| < a → |(f z).im| ≤ ε) :
    ∀ z ∈ box J (-Hh) Hh, |z.re| < a → |(rf f z).im| ≤ ε := fun z hz ha => by
  rcases le_or_gt 0 z.im with h | h
  · rw [rf_up h]
    exact hb z ⟨hz.1, h, hz.2.2⟩ ha
  · rw [rf_down h, Complex.conj_im, abs_neg]
    refine hb _ ⟨by rw [Complex.conj_re]; exact hz.1, ?_⟩ (by rwa [Complex.conj_re])
    rw [Complex.conj_im]
    exact ⟨by linarith, by linarith [hz.2.1]⟩

/-- Near the rail the imaginary part is small. -/
theorem im_small {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f lowBox)
    (hd : DifferentiableOn ℂ f (box J 0 Hh)) (hr : Real0 f) (hb : ∀ z ∈ lowBox, ‖f z‖ ≤ C) {z : ℂ}
    (hx : |z.re| ≤ 18 / 5) (hy0 : 0 ≤ z.im) (hy : z.im ≤ 1 / 2) : |(f z).im| ≤ C * 3 * z.im := by
  have hH := one_le_Hh
  have hg := rf_diff hc hd hr
  have hgb := rf_norm hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 ⟨mem_J.2 (by simp), by simp⟩)
  rw [abs_le] at hx
  have hder : ∀ w ∈ (segment ℝ (z.re : ℂ) z), ‖deriv (rf f) w‖ ≤ C * 3 := fun w hw => by
    have h1 : w.re = z.re ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2 := by
      obtain ⟨a, b, ha, hb', hab, rfl⟩ := hw
      refine ⟨?_, ?_, ?_⟩
      · simp
        rw [← add_mul, hab, one_mul]
      · simp
        positivity
      · simp
        nlinarith
    have h2 : ball w (2 / 5) ⊆ box J (-Hh) Hh := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      have e1 := (Complex.abs_re_le_norm (v - w)).trans_lt hv
      have e2 := (Complex.abs_im_le_norm (v - w)).trans_lt hv
      rw [Complex.sub_re, abs_lt] at e1
      rw [Complex.sub_im, abs_lt] at e2
      rw [h1.1] at e1
      exact ⟨⟨by linarith [e1.1, hx.1], by linarith [e1.2, hx.2]⟩, by linarith [e2.1, h1.2.1],
        by linarith [e2.2, h1.2.2]⟩
    have h3 : closedBall w (1 / 3) ⊆ box J (-Hh) Hh :=
      (closedBall_subset_ball (by norm_num)).trans h2
    have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := rf f) (c := w)
      (R := 1 / 3) (C := C) (by norm_num) (hg.diffContOnCl_ball h3)
      fun v hv => hgb v (h3 (sphere_subset_closedBall hv))
    calc _ ≤ _ := h4
      _ = C * 3 := by ring
  have hseg : segment ℝ (z.re : ℂ) z ⊆ box J (-Hh) Hh := by
    refine (convex_iff_segment_subset.1 ?_) ?_ ?_
    · exact ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
        ((convex_Ioo _ _).linear_preimage Complex.imLm)
    · exact ⟨by simpa using ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
    · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩
  have h1 := (convex_segment (z.re : ℂ) z).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := rf f)
    (fun w hw => hg.differentiableAt ((isOpen_box isOpen_J _ _).mem_nhds (hseg hw))) hder
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have h2 : ‖z - (z.re : ℂ)‖ = z.im := by
    have : z - (z.re : ℂ) = z.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy0]
  rw [h2, rf_up hy0, rf_up (by simp)] at h1
  have h3 := (Complex.abs_im_le_norm (f z - f z.re)).trans h1
  rwa [Complex.sub_im, hr z.re (by simpa using ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by simp),
    sub_zero] at h3

end IGBlueprint.Lib.Wid.N11_1FinRail
