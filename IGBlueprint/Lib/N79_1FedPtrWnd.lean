import InteractingSLE.Foundations.OrientationWinding
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Two loops with a common arc, seen by the winding number

`wind_four`: two products of loops whose quotient stays in the right half-plane have the same number of turns. `wind_local`: let the loop `β` run, during a time
interval, along the image of the loop `γ` by a map `μ` which is nearly affine, and let both loops be away from the points `P` and `P'` at the other times. Then
`windNum β (μ z) - windNum γ z` is constant for `z` near `P` off the loop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedPtr

open InteractingSLE.Orientation (windNum windNum_spec exists_lift)

/-- **Products of loops whose quotient has a positive real part.** -/
theorem wind_four {a b c d : ℝ → ℂ} {p q r s : ℂ} (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1))
    (hd : ContinuousOn d (Icc 0 1)) (la : a 0 = a 1) (lb : b 0 = b 1) (lc : c 0 = c 1) (ld : d 0 = d 1) (na : ∀ t ∈ Icc (0:ℝ) 1, a t ≠ p)
    (nb : ∀ t ∈ Icc (0:ℝ) 1, b t ≠ q) (nc : ∀ t ∈ Icc (0:ℝ) 1, c t ≠ r) (nd : ∀ t ∈ Icc (0:ℝ) 1, d t ≠ s)
    (h : ∀ t ∈ Icc (0:ℝ) 1, 0 < ((a t - p) * (b t - q) / ((c t - r) * (d t - s))).re) :
    windNum a p + windNum b q = windNum c r + windNum d s := by
  obtain ⟨A, hA, eA⟩ := exists_lift ha na
  obtain ⟨B, hB, eB⟩ := exists_lift hb nb
  obtain ⟨C, hC, eC⟩ := exists_lift hc nc
  obtain ⟨D, hD, eD⟩ := exists_lift hd nd
  have wA := windNum_spec ha na la hA eA
  have wB := windNum_spec hb nb lb hB eB
  have wC := windNum_spec hc nc lc hC eC
  have wD := windNum_spec hd nd ld hD eD
  set f : ℝ → ℂ := fun t => (a t - p) * (b t - q) / ((c t - r) * (d t - s)) with hf
  have hfc : ContinuousOn f (Icc 0 1) := ((ha.sub continuousOn_const).mul (hb.sub continuousOn_const)).div
    ((hc.sub continuousOn_const).mul (hd.sub continuousOn_const)) fun t ht => mul_ne_zero (sub_ne_zero.2 (nc t ht)) (sub_ne_zero.2 (nd t ht))
  have hl : ContinuousOn (fun t => Complex.log (f t)) (Icc 0 1) := hfc.clog fun t ht => Or.inl (h t ht)
  have key := QuantumZipper.FieldLawler.flts_sub_const isPreconnected_Icc ((hA.add hB).sub (hC.add hD)) hl (fun t ht => by
    have h0 : f t ≠ 0 := fun h1 => by have := h t ht; rw [show (a t - p) * (b t - q) / ((c t - r) * (d t - s)) = f t from rfl, h1] at this; simp at this
    show Complex.exp (A t + B t - (C t + D t)) = Complex.exp (Complex.log (f t))
    rw [Complex.exp_log h0, Complex.exp_sub, Complex.exp_add, Complex.exp_add, eA t ht, eB t ht, eC t ht, eD t ht])
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  have e01 : f 0 = f 1 := by simp only [hf, la, lb, lc, ld]
  have key : (A 1 + B 1 - (C 1 + D 1)) - Complex.log (f 1) = (A 0 + B 0 - (C 0 + D 0)) - Complex.log (f 0) := key
  rw [e01] at key
  have : ((windNum a p + windNum b q : ℤ) : ℂ) * (2 * π * Complex.I) = ((windNum c r + windNum d s : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast; rw [add_mul, add_mul, ← wA, ← wB, ← wC, ← wD]; linear_combination key
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' this

/-- Two loops whose quotient has a positive real part. -/
theorem wind_ratio {a c : ℝ → ℂ} {p r : ℂ} (ha : ContinuousOn a (Icc 0 1)) (hc : ContinuousOn c (Icc 0 1)) (la : a 0 = a 1) (lc : c 0 = c 1)
    (na : ∀ t ∈ Icc (0:ℝ) 1, a t ≠ p) (nc : ∀ t ∈ Icc (0:ℝ) 1, c t ≠ r) (h : ∀ t ∈ Icc (0:ℝ) 1, 0 < ((a t - p) / (c t - r)).re) : windNum a p = windNum c r := by
  have := wind_four (b := fun _ => 1) (d := fun _ => 1) (q := 0) (s := 0) ha continuousOn_const hc continuousOn_const la rfl lc rfl na (fun _ _ => one_ne_zero) nc
    (fun _ _ => one_ne_zero) fun t ht => by simpa using h t ht
  linarith

/-- A quotient of two numbers near 1. -/
theorem re_quot {u v : ℂ} (hu : ‖u - 1‖ ≤ 1 / 4) (hv : ‖v - 1‖ ≤ 1 / 4) : 0 < (u / v).re := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hu)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hu)
  have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans hv)
  have h4 := abs_le.1 ((Complex.abs_im_le_norm _).trans hv)
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h1 h2 h3 h4
  have h0 : 0 < Complex.normSq v := Complex.normSq_pos.2 fun h => by rw [h] at h3; norm_num at h3
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ h0
  nlinarith [mul_nonneg (show 0 ≤ u.re - 3/4 by linarith) (show 0 ≤ v.re - 3/4 by linarith), abs_le.2 h2, abs_le.2 h4,
    mul_nonneg (show 0 ≤ u.im + 1/4 by linarith) (show 0 ≤ v.im + 1/4 by linarith), mul_nonneg (show 0 ≤ 1/4 - u.im by linarith) (show 0 ≤ 1/4 - v.im by linarith)]

/-- **The local comparison.** -/
theorem wind_local {γ β : ℝ → ℂ} {μ : ℂ → ℂ} {P m : ℂ} {B : Set ℂ} {s₀ s₁ : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1)) (lγ : γ 0 = γ 1)
    (lβ : β 0 = β 1) (hm : m ≠ 0) (hB : B ∈ 𝓝 P) (hμ : ∀ z ∈ B, ∀ ζ ∈ B, ‖μ ζ - μ z - m * (ζ - z)‖ ≤ ‖m‖ / 4 * ‖ζ - z‖)
    (hin : ∀ t ∈ Icc s₀ s₁, t ∈ Icc (0:ℝ) 1 → γ t ∈ B ∧ β t = μ (γ t)) (hout : ∀ t ∈ Icc (0:ℝ) 1, t ∉ Ioo s₀ s₁ → γ t ≠ P ∧ β t ≠ μ P) :
    ∃ r > 0, ∀ z₁ ∈ ball P r, ∀ z₂ ∈ ball P r, z₁ ∉ γ '' Icc 0 1 → z₂ ∉ γ '' Icc 0 1 →
      windNum β (μ z₁) + windNum γ z₂ = windNum β (μ z₂) + windNum γ z₁ := by
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  have hPB := mem_of_mem_nhds hB
  -- `μ` is continuous at `P` and one to one near `P`
  have hlip : ∀ z ∈ B, ∀ ζ ∈ B, ‖μ ζ - μ z‖ ≤ 5 / 4 * ‖m‖ * ‖ζ - z‖ := fun z hz ζ hζ => by
    have h1 := norm_add_le (μ ζ - μ z - m * (ζ - z)) (m * (ζ - z))
    rw [sub_add_cancel, norm_mul] at h1
    have := hμ z hz ζ hζ; linarith
  -- the other times stay away
  set T : Set ℝ := Icc 0 1 \ Ioo s₀ s₁ with hT
  have hTc : IsCompact T := isCompact_Icc.diff isOpen_Ioo
  obtain ⟨d₁, h1, k1⟩ := InteractingSLE.Orientation.exists_ball_disjoint (hTc.image_of_continuousOn (hγ.mono sdiff_subset)).isClosed (w := P) (by
    rintro ⟨t, ht, e⟩; exact (hout t ht.1 ht.2).1 e)
  obtain ⟨d₂, h2, k2⟩ := InteractingSLE.Orientation.exists_ball_disjoint (hTc.image_of_continuousOn (hβ.mono sdiff_subset)).isClosed (w := μ P) (by
    rintro ⟨t, ht, e⟩; exact (hout t ht.1 ht.2).2 e)
  obtain ⟨r₀, h0, k0⟩ := Metric.mem_nhds_iff.1 hB
  set r := min r₀ (min (d₁ / 16) (d₂ / (32 * ‖m‖))) with hr
  have r0 : 0 < r := by positivity
  have hr1 : r ≤ d₁ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hr2 : ‖m‖ * r ≤ d₂ / 32 := by
    have := (min_le_right r₀ _).trans (min_le_right (d₁ / 16) (d₂ / (32 * ‖m‖)))
    calc ‖m‖ * r ≤ ‖m‖ * (d₂ / (32 * ‖m‖)) := by gcongr
      _ = d₂ / 32 := by field_simp
  have rB : ball P r ⊆ B := (ball_subset_ball (min_le_left _ _)).trans k0
  -- the image points are off `β`
  have hoff : ∀ z ∈ ball P r, z ∉ γ '' Icc 0 1 → ∀ t ∈ Icc (0:ℝ) 1, β t ≠ μ z := fun z hz hn t ht e => by
    by_cases h : t ∈ Ioo s₀ s₁
    · obtain ⟨h3, h4⟩ := hin t (Ioo_subset_Icc_self h) ht
      have h5 := hμ z (rB hz) _ h3
      rw [← h4, e, sub_self, zero_sub, norm_neg, norm_mul] at h5
      have h6 : 0 < ‖γ t - z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h7 => hn ⟨t, ht, h7⟩)
      nlinarith [mul_pos hm0 h6]
    · have h5 := k2 _ ⟨t, ⟨ht, h⟩, rfl⟩
      rw [e] at h5
      have h6 := hlip P hPB z (rB hz)
      have h7 : ‖z - P‖ < r := mem_ball_iff_norm.1 hz
      nlinarith [mul_lt_mul_of_pos_left h7 hm0]
  refine ⟨r, r0, fun z₁ hz₁ z₂ hz₂ n₁ n₂ => ?_⟩
  refine wind_four hβ hγ hβ hγ lβ lγ lβ lγ (hoff z₁ hz₁ n₁) (fun t ht e => n₂ ⟨t, ht, e⟩) (hoff z₂ hz₂ n₂) (fun t ht e => n₁ ⟨t, ht, e⟩) fun t ht => ?_
  have g1 : γ t - z₁ ≠ 0 := sub_ne_zero.2 fun e => n₁ ⟨t, ht, e⟩
  have g2 : γ t - z₂ ≠ 0 := sub_ne_zero.2 fun e => n₂ ⟨t, ht, e⟩
  have g3 : β t - μ z₁ ≠ 0 := sub_ne_zero.2 (hoff z₁ hz₁ n₁ t ht)
  have g4 : β t - μ z₂ ≠ 0 := sub_ne_zero.2 (hoff z₂ hz₂ n₂ t ht)
  have h7 : ‖z₁ - P‖ < r := mem_ball_iff_norm.1 hz₁
  have h8 : ‖z₂ - P‖ < r := mem_ball_iff_norm.1 hz₂
  by_cases h : t ∈ Ioo s₀ s₁
  · obtain ⟨h3, h4⟩ := hin t (Ioo_subset_Icc_self h) ht
    have near : ∀ z ∈ ball P r, γ t - z ≠ 0 → ‖(β t - μ z) / (m * (γ t - z)) - 1‖ ≤ 1 / 4 := fun z hz hn => by
      have h5 := hμ z (rB hz) _ h3
      rw [← h4] at h5
      have h6 : 0 < ‖γ t - z‖ := norm_pos_iff.2 hn
      rw [div_sub_one (mul_ne_zero hm hn), norm_div, norm_mul, div_le_iff₀ (mul_pos hm0 h6)]
      linarith
    have e : (β t - μ z₁) * (γ t - z₂) / ((β t - μ z₂) * (γ t - z₁)) = (β t - μ z₁) / (m * (γ t - z₁)) / ((β t - μ z₂) / (m * (γ t - z₂))) := by field_simp
    rw [e]
    exact re_quot (near z₁ hz₁ g1) (near z₂ hz₂ g2)
  · have h5 := k1 _ ⟨t, ⟨ht, h⟩, rfl⟩
    have h6 := k2 _ ⟨t, ⟨ht, h⟩, rfl⟩
    have h12 : ‖z₁ - z₂‖ < 2 * r := by
      have := norm_sub_le (z₁ - P) (z₂ - P); rw [sub_sub_sub_cancel_right] at this; linarith
    have e : (β t - μ z₁) * (γ t - z₂) / ((β t - μ z₂) * (γ t - z₁)) = (β t - μ z₁) / (β t - μ z₂) / ((γ t - z₁) / (γ t - z₂)) := by field_simp
    rw [e]
    refine re_quot ?_ ?_
    · rw [div_sub_one g4, norm_div, div_le_iff₀ (norm_pos_iff.2 g4), sub_sub_sub_cancel_left, norm_sub_rev]
      have h9 := hlip z₂ (rB hz₂) z₁ (rB hz₁)
      have h10 := hlip P hPB z₂ (rB hz₂)
      have h11 := norm_sub_le_norm_sub_add_norm_sub (β t) (μ z₂) (μ P)
      nlinarith [mul_lt_mul_of_pos_left h12 hm0, mul_lt_mul_of_pos_left h8 hm0]
    · rw [div_sub_one g2, norm_div, div_le_iff₀ (norm_pos_iff.2 g2), sub_sub_sub_cancel_left, norm_sub_rev]
      have h11 := norm_sub_le_norm_sub_add_norm_sub (γ t) z₂ P
      linarith

end IGBlueprint.Lib.N79_1FedPtr
