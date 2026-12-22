import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N4_1Refl

/-! # Node 11.1: maps of a rectangle with real rails -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinRail

def J : Set ℝ := Ioo (-4) 4

theorem mem_J {x : ℝ} : x ∈ J ↔ |x| < 4 := by rw [J, mem_Ioo, abs_lt]

theorem isOpen_J : IsOpen J := isOpen_Ioo

/-- Schwarz reflection in the bottom rail. -/
def rf (f : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else conj (f (conj z))

theorem rf_up {f : ℂ → ℂ} {z : ℂ} (h : 0 ≤ z.im) : rf f z = f z := ite_eq_left h

theorem rf_down {f : ℂ → ℂ} {z : ℂ} (h : z.im < 0) : rf f z = conj (f (conj z)) :=
  ite_eq_right (not_le.2 h)

/-- The rectangle with its bottom rail. -/
def lowBox : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ Ico 0 1}

def Real0 (f : ℂ → ℂ) : Prop := ∀ z : ℂ, z.re ∈ J → z.im = 0 → (f z).im = 0

theorem ball_sub {z : ℂ} (hz : z ∈ box J (-1) 1) : ∃ δ > 0, ball z δ ⊆ box J (-1) 1 :=
  Metric.isOpen_iff.1 (isOpen_box isOpen_J _ _) z hz

theorem rf_diff {f : ℂ → ℂ} (hc : ContinuousOn f lowBox) (hd : DifferentiableOn ℂ f (box J 0 1))
    (hr : Real0 f) : DifferentiableOn ℂ (rf f) (box J (-1) 1) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with h | h | h
  · have h1 : conj z ∈ box J 0 1 := ⟨by rw [Complex.conj_re]; exact hz.1, by
      rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩
    have h2 := (hd.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds h1)).conj_conj
    rw [Complex.conj_conj] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    rw [rf_down hw]
    rfl
  · -- a point of the rail
    obtain ⟨δ, hδ, hB⟩ := ball_sub hz
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)
    rw [hzr] at hB
    obtain ⟨g, hg, h1, h2⟩ := N4_1.reflection_conj f z.re δ hδ
      (hc.mono fun w hw => ⟨(hB hw.1).1, hw.2, (hB hw.1).2.2⟩)
      (hd.mono fun w hw => ⟨(hB hw.1).1, hw.2, (hB hw.1).2.2⟩)
      fun w hw hw0 => hr w (hB hw).1 hw0
    have hzb : z ∈ ball (z.re : ℂ) δ := by
      rw [← hzr]
      exact mem_ball_self hδ
    refine (hg.differentiableAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
    rcases le_or_gt 0 w.im with h0 | h0
    · rw [rf_up h0, h1 w hw h0]
    · rw [rf_down h0, h2 w hw h0]
  · have h1 : z ∈ box J 0 1 := ⟨hz.1, h, hz.2.2⟩
    refine (hd.differentiableAt ((isOpen_box isOpen_J 0 1).mem_nhds h1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact rf_up (le_of_lt hw)

theorem rf_norm {f : ℂ → ℂ} {C : ℝ} (hb : ∀ z ∈ lowBox, ‖f z‖ ≤ C) :
    ∀ z ∈ box J (-1) 1, ‖rf f z‖ ≤ C := fun z hz => by
  rcases le_or_gt 0 z.im with h | h
  · rw [rf_up h]
    exact hb z ⟨hz.1, h, hz.2.2⟩
  · rw [rf_down h, Complex.norm_conj]
    exact hb _ ⟨by rw [Complex.conj_re]; exact hz.1, by
      rw [Complex.conj_im]; exact ⟨by linarith, by linarith [hz.2.1]⟩⟩

theorem rf_im {f : ℂ → ℂ} {ε a : ℝ} (hb : ∀ z ∈ lowBox, |z.re| < a → |(f z).im| ≤ ε) :
    ∀ z ∈ box J (-1) 1, |z.re| < a → |(rf f z).im| ≤ ε := fun z hz ha => by
  rcases le_or_gt 0 z.im with h | h
  · rw [rf_up h]
    exact hb z ⟨hz.1, h, hz.2.2⟩ ha
  · rw [rf_down h, Complex.conj_im, abs_neg]
    refine hb _ ⟨by rw [Complex.conj_re]; exact hz.1, ?_⟩ (by rwa [Complex.conj_re])
    rw [Complex.conj_im]
    exact ⟨by linarith, by linarith [hz.2.1]⟩

/-- Near the rail the imaginary part is small. -/
theorem im_small {f : ℂ → ℂ} {C : ℝ} (hc : ContinuousOn f lowBox)
    (hd : DifferentiableOn ℂ f (box J 0 1)) (hr : Real0 f) (hb : ∀ z ∈ lowBox, ‖f z‖ ≤ C) {z : ℂ}
    (hx : |z.re| ≤ 18 / 5) (hy0 : 0 ≤ z.im) (hy : z.im ≤ 1 / 2) : |(f z).im| ≤ C * 3 * z.im := by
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
    have h2 : ball w (2 / 5) ⊆ box J (-1) 1 := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      have e1 := (Complex.abs_re_le_norm (v - w)).trans_lt hv
      have e2 := (Complex.abs_im_le_norm (v - w)).trans_lt hv
      rw [Complex.sub_re, abs_lt] at e1
      rw [Complex.sub_im, abs_lt] at e2
      rw [h1.1] at e1
      exact ⟨⟨by linarith [e1.1, hx.1], by linarith [e1.2, hx.2]⟩, by linarith [e2.1, h1.2.1],
        by linarith [e2.2, h1.2.2]⟩
    have h3 : closedBall w (1 / 3) ⊆ box J (-1) 1 :=
      (closedBall_subset_ball (by norm_num)).trans h2
    have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := rf f) (c := w)
      (R := 1 / 3) (C := C) (by norm_num) (hg.diffContOnCl_ball h3)
      fun v hv => hgb v (h3 (sphere_subset_closedBall hv))
    calc _ ≤ _ := h4
      _ = C * 3 := by ring
  have hseg : segment ℝ (z.re : ℂ) z ⊆ box J (-1) 1 := by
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

/-- The derivative is controlled by the imaginary part. -/
theorem der_small {f : ℂ → ℂ} {z : ℂ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hd : DifferentiableOn ℂ f (ball z r)) (hb : ∀ w ∈ ball z r, |(f w).im| ≤ ε) :
    ‖deriv f z‖ ≤ 8 * ε / r := by
  set g : ℂ → ℂ := fun w => -Complex.I * (f (z + w) - f z) with hg
  have hmem : ∀ w ∈ ball (0 : ℂ) r, z + w ∈ ball z r := fun w hw => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa using hw
  have hgd : DifferentiableOn ℂ g (ball 0 r) := by
    refine DifferentiableOn.const_mul (DifferentiableOn.sub_const ?_ _) _
    exact hd.comp (by fun_prop) hmem
  have hgm : MapsTo g (ball 0 r) {w | w.re ≤ 2 * ε} := fun w hw => by
    show (g w).re ≤ 2 * ε
    have h1 := abs_le.1 (hb _ (hmem w hw))
    have h2 := abs_le.1 (hb z (mem_ball_self hr))
    have : (g w).re = (f (z + w)).im - (f z).im := by simp [hg]
    rw [this]
    linarith [h1.2, h2.1]
  have hg0 : g 0 = 0 := by simp [hg]
  have hgb : ∀ w ∈ sphere (0 : ℂ) (r / 2), ‖g w‖ ≤ 4 * ε := fun w hw => by
    have hw' : ‖w‖ = r / 2 := by simpa using hw
    have h1 := Complex.borelCaratheodory_zero (by positivity : 0 < 2 * ε) hgd hgm hr
      (z := w) (by rw [mem_ball, dist_zero_right, hw']; linarith) hg0
    rw [hw'] at h1
    refine h1.trans_eq ?_
    field_simp
    ring
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := 0) (R := r / 2)
    (C := 4 * ε) (by linarith)
    (hgd.diffContOnCl_ball (closedBall_subset_ball (by linarith : r / 2 < r))) hgb
  have h2 : deriv g 0 = -Complex.I * deriv f z := by
    have h3 : HasDerivAt f (deriv f z) (z + 0) := by
      rw [add_zero]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h4 : HasDerivAt (fun w : ℂ => f (z + w)) (deriv f z) 0 := h3.comp_const_add z 0
    exact ((h4.sub_const (f z)).const_mul (-Complex.I)).deriv
  rw [h2, norm_mul, norm_neg, Complex.norm_I, one_mul] at h1
  refine h1.trans_eq ?_
  field_simp
  ring

end IGBlueprint.Lib.N11_1FinRail
