import IGBlueprint.Lib.N18_1FinBigPath

/-!
# Node 18.1: a simple arc with radial ends is a big chord

`splice γ p q` runs along the segment from zero to `γ p`, along `γ` on `[p, q]`, and along the ray
from `γ q` to infinity. If `|γ|` on `[p, q]` is least at `p` and greatest at `q`, the three pieces
do not meet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_1F (J)

/-- The factor along the radial ends. -/
def spF (p q : ℝ) (t : ℝ≥0) : ℝ := min ((t : ℝ) / p) 1 * max ((t : ℝ) / q) 1

/-- The time in the middle piece. -/
def spC (p q : ℝ) (t : ℝ≥0) : ℝ := max p (min q t)

/-- The middle piece with radial ends. -/
def splice (γ : ℝ → ℂ) (p q : ℝ) (t : ℝ≥0) : ℂ := (spF p q t : ℂ) * γ (spC p q t)

theorem spC_mem {p q : ℝ} (hpq : p < q) (t : ℝ≥0) : spC p q t ∈ Icc p q :=
  ⟨le_max_left _ _, max_le hpq.le (min_le_left _ _)⟩

theorem spF_pos {p q : ℝ} (hp : 0 < p) {t : ℝ≥0} (ht : 0 < t) : 0 < spF p q t :=
  mul_pos (lt_min (div_pos ht hp) one_pos) (lt_max_of_lt_right one_pos)

section Pieces

variable {γ : ℝ → ℂ} {p q : ℝ} (hp : 0 < p) (hpq : p < q) {t : ℝ≥0}
include hp hpq

theorem splice_low (ht : (t : ℝ) ≤ p) : splice γ p q t = (((t : ℝ) / p : ℝ) : ℂ) * γ p := by
  have h1 : (t : ℝ) / p ≤ 1 := (div_le_one hp).2 ht
  have h2 : (t : ℝ) / q ≤ 1 := (div_le_one (hp.trans hpq)).2 (ht.trans hpq.le)
  rw [splice, spF, spC, min_eq_left h1, max_eq_right h2, mul_one, min_eq_right (ht.trans hpq.le),
    max_eq_left ht]

theorem splice_mid (h1 : p ≤ t) (h2 : (t : ℝ) ≤ q) : splice γ p q t = γ t := by
  rw [splice, spF, spC, min_eq_right ((one_le_div hp).2 h1),
    max_eq_right ((div_le_one (hp.trans hpq)).2 h2), mul_one, min_eq_right h2, max_eq_right h1]
  simp

theorem splice_high (ht : q ≤ t) : splice γ p q t = (((t : ℝ) / q : ℝ) : ℂ) * γ q := by
  rw [splice, spF, spC, min_eq_right ((one_le_div hp).2 (hpq.le.trans ht)),
    max_eq_left ((one_le_div (hp.trans hpq)).2 ht), one_mul, min_eq_left ht, max_eq_right hpq.le]

theorem norm_low (ht : (t : ℝ) ≤ p) : ‖splice γ p q t‖ = (t : ℝ) / p * ‖γ p‖ := by
  rw [splice_low hp hpq ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_high (ht : q ≤ t) : ‖splice γ p q t‖ = (t : ℝ) / q * ‖γ q‖ := by
  have hq := hp.trans hpq
  rw [splice_high hp hpq ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end Pieces

/-- **A simple arc with radial ends is a big chord.** -/
theorem big_splice {γ : ℝ → ℂ} {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hc : ContinuousOn γ (Icc p q))
    (hi : InjOn γ (Icc p q)) (him : ∀ u ∈ Icc p q, 0 < (γ u).im) (hlo : ∀ u ∈ Icc p q, ‖γ p‖ ≤ ‖γ u‖)
    (hhi : ∀ u ∈ Icc p q, ‖γ u‖ ≤ ‖γ q‖) : Big (splice γ p q) := by
  have hq := hp.trans hpq
  have hpm : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hqm : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have hne : ∀ u ∈ Icc p q, 0 < ‖γ u‖ := fun u hu => norm_pos_iff.2 fun h => by
    have := him u hu
    rw [h] at this; simp at this
  have hP := hne p hpm
  have hQ := hne q hqm
  -- the moduli separate the pieces
  have key : ∀ t u : ℝ≥0, t < u → splice γ p q t ≠ splice γ p q u := by
    intro t u htu e
    have htu' : (t : ℝ) < u := htu
    have en := congrArg norm e
    rcases lt_or_ge (t : ℝ) p with h1 | h1
    · rw [norm_low hp hpq h1.le] at en
      have h2 : (t : ℝ) / p < 1 := (div_lt_one hp).2 h1
      rcases le_total (u : ℝ) p with h3 | h3
      · rw [norm_low hp hpq h3] at en
        have := mul_right_cancel₀ hP.ne' en
        exact absurd this (div_lt_div_of_pos_right htu' hp).ne
      · have h4 : ‖γ p‖ ≤ ‖splice γ p q u‖ := by
          rcases le_total (u : ℝ) q with h5 | h5
          · rw [splice_mid hp hpq h3 h5]; exact hlo _ ⟨h3, h5⟩
          · rw [norm_high hp hpq h5]
            have := (one_le_div hq).2 h5
            nlinarith [hhi p hpm]
        nlinarith
    · rcases le_or_gt (u : ℝ) q with h3 | h3
      · rw [splice_mid hp hpq h1 (htu'.le.trans h3), splice_mid hp hpq (h1.trans htu'.le) h3] at e
        exact htu'.ne (hi ⟨h1, htu'.le.trans h3⟩ ⟨h1.trans htu'.le, h3⟩ e)
      · rw [norm_high hp hpq h3.le] at en
        have h5 : 1 < (u : ℝ) / q := (one_lt_div hq).2 h3
        rcases le_total (t : ℝ) q with h4 | h4
        · rw [splice_mid hp hpq h1 h4] at en
          have := hhi _ ⟨h1, h4⟩
          nlinarith
        · rw [norm_high hp hpq h4] at en
          have := mul_right_cancel₀ hQ.ne' en
          exact absurd this (div_lt_div_of_pos_right htu' hq).ne
  have hcont : Continuous (splice γ p q) := by
    refine Continuous.mul ?_ (hc.comp_continuous ?_ (spC_mem hpq))
    · refine Complex.continuous_ofReal.comp ?_
      unfold spF
      fun_prop
    · unfold spC
      fun_prop
  refine ⟨hcont, fun t u e => ?_, ?_, fun t ht => ?_, ?_, fun R => ?_, fun R => ?_⟩
  · rcases lt_trichotomy t u with h | h | h
    · exact absurd e (key t u h)
    · exact h
    · exact absurd e.symm (key u t h)
  · simp [splice, spF]
  · rw [splice, Complex.im_ofReal_mul]
    exact mul_pos (spF_pos hp ht) (him _ (spC_mem hpq t))
  · have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ) / q * ‖γ q‖) atTop atTop :=
      ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_div_const hq).atTop_mul_const hQ
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop q.toNNReal] with t ht
    exact (norm_high hp hpq (Real.toNNReal_le_iff_le_coe.1 ht)).symm
  · have hy := him q hqm
    set t : ℝ := max q (q * R / (γ q).im) with ht
    have ht0 : 0 ≤ t := hq.le.trans (le_max_left _ _)
    refine ⟨⟨t, ht0⟩, ?_⟩
    rw [splice_high hp hpq (show q ≤ ((⟨t, ht0⟩ : ℝ≥0) : ℝ) from le_max_left _ _), Complex.im_ofReal_mul]
    show R ≤ t / q * (γ q).im
    have h1 : q * R / (γ q).im ≤ t := le_max_right _ _
    rw [div_le_iff₀ hy] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith
  · have hy : 0 < (J (γ p)).im := N7_1F.J_mem (him p hpm)
    set m : ℝ := max 1 (R / (J (γ p)).im) with hm
    have hm0 : 0 < m := lt_max_of_lt_left one_pos
    have ht0 : 0 < p / m := div_pos hp hm0
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ) = p / m := ⟨⟨_, ht0.le⟩, rfl⟩
    refine ⟨t, NNReal.coe_pos.1 (ht ▸ ht0), ?_⟩
    rw [splice_low hp hpq (ht ▸ div_le_self hp.le (le_max_left _ _)), ht]
    have e : J (((p / m / p : ℝ) : ℂ) * γ p) = (m : ℂ) * J (γ p) := by
      show -(((p / m / p : ℝ) : ℂ) * γ p)⁻¹ = (m : ℂ) * -(γ p)⁻¹
      rw [show p / m / p = m⁻¹ by field_simp, mul_inv, Complex.ofReal_inv, inv_inv, mul_neg]
    rw [e, Complex.im_ofReal_mul]
    exact (div_le_iff₀ hy).1 (le_max_right _ _)

end IGBlueprint.Lib.N18_1Fin
