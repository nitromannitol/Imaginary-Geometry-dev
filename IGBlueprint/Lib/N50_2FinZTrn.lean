import IGBlueprint.Lib.N50_2FinZLam

/-!
# Node 50.2, step `LastStep`: the side of a proper line, from the turn of the line

`Trn f ζ n`: seen from `ζ`, the line `f` turns by `n - 1/2` full turns to the left. `up_iff`, `down_iff`: `n = 1` above the line and `n = 0`
below the line. `Trn.move`: the turn does not change under a map which is close to the identity, if the lines correspond to each other
to the right of `ζ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

theorem cis_ad (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by unfold cis; exact Complex.exp_ofReal_mul_I_re x

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I x

variable {x y : ℝ} {z w ζ ζ' : ℂ} {f h : ℝ → ℂ} {n m : ℤ}

theorem arg_mul (h : ArgOf x z) (h' : ArgOf y w) : ArgOf (x + y) (z * w) :=
  ⟨mul_ne_zero h.1 h'.1, by
    conv_lhs => rw [h.2, h'.2]
    rw [cis_ad, norm_mul]; push_cast; ring⟩

theorem arg_self (h : z ≠ 0) : ArgOf z.arg z := ⟨h, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem arg_cis (x : ℝ) : ArgOf x (cis x) := ⟨by unfold cis; exact Complex.exp_ne_zero _, by rw [norm_cis']; simp⟩

theorem arg_turns (n : ℤ) (h : ArgOf x z) : ArgOf (x + 2 * π * n) z := by
  refine ⟨h.1, ?_⟩
  have : cis (2 * π * n) = 1 := by
    unfold cis; rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
  rw [cis_ad, this, mul_one]; exact h.2

theorem arg_re (h : ArgOf x z) : z.re = ‖z‖ * Real.cos x := by
  conv_lhs => rw [h.2]
  rw [Complex.re_ofReal_mul, cis_re]

theorem arg_diff (h : ArgOf x z) (h' : ArgOf y z) : ∃ n : ℤ, y = x + 2 * π * n := by
  have h1 : cis y = cis x := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.1)) (h'.2.symm.trans h.2)
  unfold cis at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- Left of the centre. -/
theorem pin_neg (h : ArgOf x z) (hz : z.re < 0) (h1 : x ∈ Ioo 0 (2 * π)) : x ∈ Ioo (π / 2) (3 * π / 2) := by
  have hn := norm_pos_iff.2 h.1
  rw [arg_re h] at hz
  have hc : Real.cos x < 0 := by by_contra h2; push Not at h2; nlinarith
  constructor
  · by_contra h2; push Not at h2
    exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h1.1, Real.pi_pos], h2⟩) (not_le.2 hc)
  · by_contra h2; push Not at h2
    have := Real.cos_nonneg_of_mem_Icc (x := x - 2 * π) ⟨by linarith, by linarith [h1.2, Real.pi_pos]⟩
    rw [Real.cos_sub_two_pi] at this
    exact absurd this (not_le.2 hc)

/-- Right of the centre. -/
theorem pin_pos (h : ArgOf x z) (hz : 0 < z.re) (h1 : x ∈ Ioo (2 * π * n - π) (2 * π * n + π)) :
    x ∈ Ioo (2 * π * n - π / 2) (2 * π * n + π / 2) := by
  have hn := norm_pos_iff.2 h.1
  rw [arg_re h] at hz
  have hc : 0 < Real.cos (x - n * (2 * π)) := by
    rw [Real.cos_sub_int_mul_two_pi]; by_contra h2; push Not at h2; nlinarith
  by_contra h2
  have h3 : x - n * (2 * π) ≤ -(π / 2) ∨ π / 2 ≤ x - n * (2 * π) := by
    by_contra h4; push Not at h4; exact h2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  rcases h3 with h3 | h3
  · have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(x - n * (2 * π))) (by linarith) (by linarith [h1.1, Real.pi_pos])
    rw [Real.cos_neg] at this; linarith
  · have := Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith [h1.2, Real.pi_pos]); linarith

/-- A small quotient turns by less than a quarter. -/
theorem quot_arg (h : ‖z - 1‖ ≤ 1 / 3) : z ∈ Complex.slitPlane ∧ |z.arg| < π / 2 := by
  have h1 : 0 < z.re := by
    have h2 := (Complex.abs_re_le_norm (z - 1)).trans h
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [(abs_le.1 h2).1]
  exact ⟨Or.inl h1, Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)⟩

/-- Seen from `ζ`, the line turns by `n - 1/2` full turns. -/
def Trn (f : ℝ → ℂ) (ζ : ℂ) (n : ℤ) : Prop := ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, ArgOf (θ t) (f t - ζ)) ∧
  (∀ᶠ t in atBot, θ t ∈ Ioo (π / 2) (3 * π / 2)) ∧ ∀ᶠ t in atTop, θ t ∈ Ioo (2 * π * n - π / 2) (2 * π * n + π / 2)

theorem re_bot (hf : ProperLine f) (ζ : ℂ) : ∀ᶠ t in atBot, (f t - ζ).re < 0 := by
  filter_upwards [hf.lo.eventually (eventually_lt_atBot ζ.re)] with t ht
  have ht : (f t).re < ζ.re := ht
  rw [Complex.sub_re]; linarith

theorem re_top (hf : ProperLine f) (ζ : ℂ) : ∀ᶠ t in atTop, 0 < (f t - ζ).re := by
  filter_upwards [hf.hi.eventually (eventually_gt_atTop ζ.re)] with t ht
  have ht : ζ.re < (f t).re := ht
  rw [Complex.sub_re]; linarith

/-- Two lifts of one curve differ by a constant. -/
theorem lift_diff {θ θ' : ℝ → ℝ} (hc : Continuous θ) (hc' : Continuous θ') (h1 : ∀ t, ArgOf (θ t) (f t - ζ)) (h2 : ∀ t, ArgOf (θ' t) (f t - ζ)) :
    ∃ k : ℤ, ∀ t, θ' t = θ t + 2 * π * k := by
  choose k hk using fun t => arg_diff (h1 t) (h2 t)
  have h3 : Continuous fun t => (k t : ℝ) := by
    have : (fun t => (k t : ℝ)) = fun t => (θ' t - θ t) / (2 * π) := by
      funext t; rw [hk t]; field_simp; ring
    rw [this]; exact (hc'.sub hc).div_const _
  have h4 : Continuous k := (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff).2 h3
  refine ⟨k 0, fun t => ?_⟩
  rw [hk t, PreconnectedSpace.constant inferInstance h4 (x := t) (y := 0)]

theorem trn_unique (h : Trn f ζ n) (h' : Trn f ζ m) : n = m := by
  obtain ⟨θ, a1, a2, a3, a4⟩ := h
  obtain ⟨θ', b1, b2, b3, b4⟩ := h'
  obtain ⟨k, hk⟩ := lift_diff a1 b1 a2 b2
  have hp := Real.pi_pos
  have h0 : k = 0 := by
    obtain ⟨t, h1, h2⟩ := (a3.and b3).exists
    rw [hk t] at h2
    have c1 : (k : ℝ) < 1 := by nlinarith [h1.1, h2.2]
    have c2 : (-1 : ℝ) < k := by nlinarith [h1.2, h2.1]
    have c1 : k < 1 := by exact_mod_cast c1
    have c2 : -1 < k := by exact_mod_cast c2
    omega
  obtain ⟨t, h1, h2⟩ := (a4.and b4).exists
  rw [hk t, h0] at h2
  simp only [Int.cast_zero, mul_zero, add_zero] at h2
  have c1 : (n : ℝ) < m + 1 := by nlinarith [h1.1, h2.2]
  have c2 : (m : ℝ) < n + 1 := by nlinarith [h1.2, h2.1]
  have c1 : n < m + 1 := by exact_mod_cast c1
  have c2 : m < n + 1 := by exact_mod_cast c2
  omega

end IGBlueprint.Lib.N50_2Fin.LastZ
