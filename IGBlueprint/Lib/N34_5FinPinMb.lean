import IGBlueprint.Lib.N34_5FinPinDefs
import IGBlueprint.Lib.N25_1FinIso
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N27_1Q5

/-!
# Node 34.5, step `PinStep`: the chart of the half-plane from the disk

Values, differences, boundary values and the argument of the difference quotients of `mob`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N34_5Fin.Pin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (norm_cis cis_add cis_neg cis_zero norm_cis_sub_le)
open IGBlueprint.Lib.N27_3Fin (argOf_mul argOf_diff argOf_arg)
open IGBlueprint.Lib.N29_7Fin (argOf_div mem_clH)

/-- The boundary value of `mob`. -/
def bdv (v : ℝ) (ζ : ℂ) (s : ℝ) : ℝ := ζ.re - ζ.im * (Real.cos ((s - v) / 2) / Real.sin ((s - v) / 2))

/-- The argument of the difference quotient of `mob`. -/
def lm (v : ℝ) (ω ω' : ℂ) : ℝ := π / 2 - v - (1 - cis (-v) * ω).arg - (1 - cis (-v) * ω').arg

variable {v w s s' : ℝ} {ζ ω ω' : ℂ}

theorem cis_eq (x : ℝ) : cis x = Real.cos x + Real.sin x * Complex.I := by
  unfold cis; rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem one_sub (v s : ℝ) : 1 - cis (-v) * cis s = (2 * Real.sin ((s - v) / 2) : ℝ) * cis ((s - v) / 2 - π / 2) := by
  rw [← cis_add, show -v + s = 2 * ((s - v) / 2) by ring, cis_eq, cis_eq, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two,
    Real.cos_two_mul, Real.sin_two_mul]
  have h : (Real.sin ((s - v) / 2) : ℂ) ^ 2 + (Real.cos ((s - v) / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ((s - v) / 2)
  push_cast at h ⊢
  linear_combination (-2 : ℂ) * h

theorem sin_pos (h1 : v < s) (h2 : s < v + fullTurn) : 0 < Real.sin ((s - v) / 2) := by
  unfold fullTurn at h2
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem arg_one_sub (h1 : v < s) (h2 : s < v + fullTurn) : (1 - cis (-v) * cis s).arg = (s - v) / 2 - π / 2 := by
  have h3 := sin_pos h1 h2
  unfold fullTurn at h2
  rw [one_sub, Complex.arg_real_mul _ (by linarith)]
  unfold cis
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

theorem lm_cis (h1 : v < s) (h2 : s < v + fullTurn) (h1' : v < s') (h2' : s' < v + fullTurn) :
    lm v (cis s) (cis s') = 3 * π / 2 - (s + s') / 2 := by
  unfold lm; rw [arg_one_sub h1 h2, arg_one_sub h1' h2']; ring

theorem ne_of_arc (h1 : v < s) (h2 : s < v + fullTurn) : 1 - cis (-v) * cis s ≠ 0 := by
  rw [one_sub]
  have := (sin_pos h1 h2).ne'
  exact mul_ne_zero (by exact_mod_cast (by positivity)) (Complex.exp_ne_zero _)

theorem ne_iff : 1 - cis (-v) * ω ≠ 0 ↔ ω ≠ cis v := by
  have h : cis (-v) * cis v = 1 := by rw [← cis_add, neg_add_cancel, cis_zero]
  constructor
  · rintro h1 rfl; exact h1 (by rw [h, sub_self])
  · intro h1 h2
    apply h1
    have h3 : cis (-v) ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ h3
    rw [h]; linear_combination -h2

theorem sub_star (ζ : ℂ) : ζ - star ζ = (ζ.im : ℂ) * (2 * Complex.I) := by
  apply Complex.ext
  · simp
  · simp; ring

theorem star_eq (ζ : ℂ) : star ζ = ζ.re - ζ.im * Complex.I := by apply Complex.ext <;> simp

theorem mob_cis (h1 : v < s) (h2 : s < v + fullTurn) : mob v ζ (cis s) = (bdv v ζ s : ℝ) := by
  have h3 := (sin_pos h1 h2).ne'
  have h3' : (Real.sin ((s - v) / 2) : ℂ) ≠ 0 := by exact_mod_cast h3
  have h4 : ((s - v) / 2 - π / 2) = -(π / 2 - (s - v) / 2) := by ring
  unfold mob bdv
  rw [sub_star, one_sub, h4, cis_neg, cis_eq (π / 2 - (s - v) / 2), Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, star_eq,
    div_mul_eq_div_div, div_inv_eq_mul]
  push_cast at h3' ⊢
  field_simp
  linear_combination (ζ.im * Complex.cos ((s - v) / 2) : ℂ) * Complex.I_sq

theorem im_pos (hζ : ζ ∈ H) : 0 < ζ.im := hζ

theorem bdv_lt (hζ : ζ ∈ H) (h1 : v < s) (h2 : s < s') (h3 : s' < v + fullTurn) : bdv v ζ s < bdv v ζ s' := by
  have h4 := sin_pos h1 (h2.trans h3)
  have h5 := sin_pos (h1.trans h2) h3
  have h6 : 0 < Real.sin ((s' - v) / 2 - (s - v) / 2) := by
    unfold fullTurn at h3
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h6
  unfold bdv
  have h7 : Real.cos ((s' - v) / 2) / Real.sin ((s' - v) / 2) < Real.cos ((s - v) / 2) / Real.sin ((s - v) / 2) := by
    rw [div_lt_div_iff₀ h5 h4]; linarith
  nlinarith [mul_lt_mul_of_pos_left h7 (im_pos hζ)]

theorem mob_zero : mob v ζ 0 = ζ := by unfold mob; simp

theorem mob_sub (h1 : ω ≠ cis v) (h2 : ω' ≠ cis v) : mob v ζ ω' - mob v ζ ω =
    ζ.im * (2 * Complex.I * cis (-v)) / ((1 - cis (-v) * ω) * (1 - cis (-v) * ω')) * (ω' - ω) := by
  have h1' := ne_iff.2 h1
  have h2' := ne_iff.2 h2
  unfold mob
  rw [sub_star]
  field_simp
  ring

theorem mob_inj (hζ : ζ ∈ H) (h1 : ω ≠ cis v) (h2 : ω' ≠ cis v) (h : mob v ζ ω = mob v ζ ω') : ω = ω' := by
  have h3 := mob_sub (ζ := ζ) h1 h2
  rw [h, sub_self] at h3
  have h4 : (ζ.im : ℂ) ≠ 0 := by exact_mod_cast (im_pos hζ).ne'
  have h5 : cis (-v) ≠ 0 := Complex.exp_ne_zero _
  rcases mul_eq_zero.1 h3.symm with h6 | h6
  · exact absurd h6 (div_ne_zero (mul_ne_zero h4 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h5))
      (mul_ne_zero (ne_iff.2 h1) (ne_iff.2 h2)))
  · exact (sub_eq_zero.1 h6).symm

/-- The difference quotient of `mob`. -/
theorem argOf_mob (hζ : ζ ∈ H) (h1 : ω ≠ cis v) (h2 : ω' ≠ cis v) (h : ω ≠ ω') :
    ArgOf (lm v ω ω') ((mob v ζ ω' - mob v ζ ω) / (ω' - ω)) := by
  rw [mob_sub h1 h2, mul_div_cancel_right₀ _ (sub_ne_zero.2 h.symm)]
  have h3 : ArgOf (π / 2 - v) (ζ.im * (2 * Complex.I * cis (-v))) := by
    have h4 : (ζ.im : ℂ) * (2 * Complex.I * cis (-v)) = ((2 * ζ.im : ℝ) : ℂ) * cis (π / 2 - v) := by
      rw [sub_eq_add_neg, cis_add, cis_eq (π / 2), Real.cos_pi_div_two, Real.sin_pi_div_two]
      push_cast; ring
    have h5 : (0 : ℝ) < 2 * ζ.im := by have := im_pos hζ; positivity
    rw [h4]
    refine ⟨mul_ne_zero (by exact_mod_cast h5.ne') (Complex.exp_ne_zero _), ?_⟩
    rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5]
  have h6 := argOf_div (argOf_div h3 (argOf_arg (ne_iff.2 h1))) (argOf_arg (ne_iff.2 h2))
  rw [div_div] at h6
  exact h6

theorem mob_im (h1 : ω ≠ cis v) : (mob v ζ ω).im = ζ.im * (1 - ‖ω‖ ^ 2) / ‖1 - cis (-v) * ω‖ ^ 2 := by
  have h2 := ne_iff.2 h1
  have h3 : ‖cis (-v) * ω‖ = ‖ω‖ := by rw [norm_mul, norm_cis, one_mul]
  have h4 : Complex.normSq (1 - cis (-v) * ω) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [← h3, Complex.sq_norm, Complex.sq_norm]
  unfold mob
  rw [sub_star]
  generalize cis (-v) * ω = c at *
  have hN : Complex.normSq (1 - c) = (1 - c.re) ^ 2 + c.im ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hM : Complex.normSq c = c.re ^ 2 + c.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [Complex.add_im, Complex.div_im, hM]
  generalize Complex.normSq (1 - c) = N at *
  simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  field_simp
  rw [hN]
  ring

theorem mob_mem (hζ : ζ ∈ H) (h : ω ∈ D) : mob v ζ ω ∈ H := by
  have h0 : ‖ω‖ < 1 := mem_ball_zero_iff.1 h
  have h1 : ω ≠ cis v := by rintro rfl; rw [norm_cis] at h0; exact lt_irrefl _ h0
  show 0 < (mob v ζ ω).im
  rw [mob_im h1]
  have h2 : 0 < 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
  have h3 : 0 < ‖1 - cis (-v) * ω‖ := norm_pos_iff.2 (ne_iff.2 h1)
  have := im_pos hζ
  positivity

section Ends

variable (hζ : ζ ∈ H) (he : cis v * ζ = cis w * star ζ) (hg : w - v ∈ Ioo 0 fullTurn)
include he hg

omit he in
theorem w_ne : cis w ≠ cis v := ne_iff.1 (ne_of_arc (by linarith [hg.1]) (by linarith [hg.2]))

theorem mob_w : mob v ζ (cis w) = 0 := by
  have h1 := ne_iff.2 (w_ne hg)
  have h2 : cis (-v) * cis v = 1 := by rw [← cis_add, neg_add_cancel, cis_zero]
  unfold mob
  rw [eq_comm, ← sub_eq_zero]
  field_simp
  linear_combination (-cis (-v)) * he + ζ * h2

theorem bdv_w : bdv v ζ w = 0 := by
  have h := mob_cis (ζ := ζ) (show v < w by linarith [hg.1]) (by linarith [hg.2])
  rw [mob_w he hg] at h
  exact_mod_cast h.symm

include hζ

theorem mob_ne (h1 : ω ≠ cis v) (h2 : ω ≠ cis w) : mob v ζ ω ≠ 0 := fun h =>
  h2 (mob_inj hζ h1 (w_ne hg) (h.trans (mob_w he hg).symm))

theorem mob_mem_cl (h0 : ‖ω‖ ≤ 1) (h1 : ω ≠ cis v) (h2 : ω ≠ cis w) : mob v ζ ω ∈ closure H \ {0} := by
  refine ⟨mem_clH.2 ?_, mob_ne hζ he hg h1 h2⟩
  rw [mob_im h1]
  have h3 : 0 ≤ 1 - ‖ω‖ ^ 2 := by nlinarith [norm_nonneg ω]
  have := im_pos hζ
  positivity

theorem bdv_sign (h1 : v < s) (h2 : s < v + fullTurn) : (0 < bdv v ζ s ↔ w < s) ∧ (bdv v ζ s < 0 ↔ s < w) := by
  have h3 := bdv_w he hg
  rcases lt_trichotomy s w with h | h | h
  · have := bdv_lt hζ h1 h (by linarith [hg.2])
    rw [h3] at this
    exact ⟨⟨fun h4 => absurd this h4.not_gt, fun h4 => absurd h h4.not_gt⟩, ⟨fun _ => h, fun _ => this⟩⟩
  · subst h; simp [h3]
  · have := bdv_lt hζ (show v < w by linarith [hg.1]) h h2
    rw [h3] at this
    exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun h4 => absurd this h4.not_gt, fun h4 => absurd h h4.not_gt⟩⟩

end Ends

theorem mob_cont : ContinuousOn (mob v ζ) {ω | ω ≠ cis v} := by
  unfold mob
  exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun ω hω => ne_iff.2 hω)

end IGBlueprint.Lib.N34_5Fin.Pin
