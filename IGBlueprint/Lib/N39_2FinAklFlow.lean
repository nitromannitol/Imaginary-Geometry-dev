import IGBlueprint.Lib.N39_2FinAklGen
import IGBlueprint.Lib.ExtAlbertsKozdronLawlerOde
import IGBlueprint.Lib.N21_1DiskLogFlow

/-!
# The radial flow at a mark as a solution of the tamed equation

For a mark `w = e^{2iz}` which survives up to time `t` the state `(X, Y, L, s)`, `s ≤ t`, read from the radial flow solves
the tamed equation of `ExtAlbertsKozdronLawlerGen` for every small taming (`flow_state` in `N39_2FinAklState`). Here: uniqueness for
the tamed equation (`int_unique`), the radial field in the coordinate `z` (`radQ_exp`) and the rate of the conformal radius.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtAlbertsKozdronLawler
open IGBlueprint.Lib.N21_3 (radialMap_toNNReal)
open IGBlueprint.Lib.N21_1Pair (radialDerivFactor radialImageFactor radialMap_deriv_exp_integral
  continuousOn_radialDerivFactor)

/-- **Uniqueness.** -/
theorem int_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {b : E → E} {K : ℝ≥0}
    (hb : LipschitzWith K b) {x : E} {n U V : ℝ → E} (hU : Continuous U) (hV : Continuous V) {T : ℝ}
    (h1 : ∀ s ∈ Icc (0 : ℝ) T, U s = x + (∫ r in (0 : ℝ)..s, b (U r)) + n s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) T, V s = x + (∫ r in (0 : ℝ)..s, b (V r)) + n s) : EqOn U V (Icc 0 T) := by
  have hd : ∀ {X : ℝ → E}, Continuous X → ∀ s, HasDerivAt (fun s => x + ∫ r in (0 : ℝ)..s, b (X r)) (b (X s)) s :=
    fun hX s => ((hb.continuous.comp hX).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add x
  have hsol : ∀ {X : ℝ → E}, Continuous X → (∀ s ∈ Icc (0 : ℝ) T, X s = x + (∫ r in (0 : ℝ)..s, b (X r)) + n s) →
      ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun s => x + ∫ r in (0 : ℝ)..s, b (X r))
        (b ((x + ∫ r in (0 : ℝ)..s, b (X r)) + n s)) (Ici s) s := fun hX h s hs => by
    rw [← h s (Ico_subset_Icc_self hs)]
    exact (hd hX s).hasDerivWithinAt
  have h := ODE_solution_unique (v := fun s v => b (v + n s)) (K := K) (a := 0) (b := T)
    (fun s => lip_shift hb _) (fun s _ => (hd hU s).continuousAt.continuousWithinAt) (hsol hU h1)
    (fun s _ => (hd hV s).continuousAt.continuousWithinAt) (hsol hV h2) (by simp)
  intro s hs
  rw [h1 s hs, h2 s hs]
  exact congrArg (· + n s) (h hs)

/-! ### Algebra of the radial field -/

theorem radQ_parts {ζ : ℂ} (h : ζ ≠ 1) :
    (radQ ζ).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 ∧ (radQ ζ).im = 2 * ζ.im / ‖1 - ζ‖ ^ 2 := by
  have h0 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 h.symm
  have hn : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  unfold radQ
  rw [Complex.div_re, Complex.div_im, Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq ζ, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  constructor <;> (field_simp; ring)

theorem norm_one_sub_sq (ζ : ℂ) : ‖1 - ζ‖ ^ 2 = 1 + ‖ζ‖ ^ 2 - 2 * ζ.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- The field at `ζ = e^{2i(X + iY)}`. -/
theorem radQ_exp {X Y : ℝ} (hY : 0 < Y) {ζ : ℂ} (hζ : ζ = Complex.exp (2 * Complex.I * (X + Y * Complex.I))) :
    0 < Real.cosh (2 * Y) - Real.cos (2 * X) ∧
    (radQ ζ).re = Real.sinh (2 * Y) / (Real.cosh (2 * Y) - Real.cos (2 * X)) ∧
    (radQ ζ).im = Real.sin (2 * X) / (Real.cosh (2 * Y) - Real.cos (2 * X)) := by
  have hD : 0 < Real.cosh (2 * Y) - Real.cos (2 * X) := by
    have h1 := Real.one_lt_cosh.2 (mul_ne_zero two_ne_zero hY.ne')
    linarith [Real.cos_le_one (2 * X)]
  have he : (2 * Complex.I * (X + Y * Complex.I) : ℂ) = ((-(2 * Y) : ℝ) : ℂ) + ((2 * X : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (2 * (Y : ℂ)) * Complex.I_mul_I
  rw [he] at hζ
  have hre : ζ.re = Real.exp (-(2 * Y)) * Real.cos (2 * X) := by
    rw [hζ, Complex.exp_re]; simp
  have him : ζ.im = Real.exp (-(2 * Y)) * Real.sin (2 * X) := by
    rw [hζ, Complex.exp_im]; simp
  have hn : ‖ζ‖ = Real.exp (-(2 * Y)) := by
    rw [hζ, Complex.norm_exp]; simp
  have hlt : ‖ζ‖ < 1 := by rw [hn, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have h1 : ζ ≠ 1 := fun h => by rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
  obtain ⟨e1, e2⟩ := radQ_parts h1
  have hρ : Real.exp (-(2 * Y)) * Real.exp (2 * Y) = 1 := by rw [← Real.exp_add]; simp
  have hP : ‖1 - ζ‖ ^ 2 = 2 * Real.exp (-(2 * Y)) * (Real.cosh (2 * Y) - Real.cos (2 * X)) := by
    rw [norm_one_sub_sq, hn, hre, Real.cosh_eq]
    linear_combination -hρ
  have hp := Real.exp_pos (-(2 * Y))
  refine ⟨hD, ?_, ?_⟩
  · rw [e1, hP, hn, Real.sinh_eq, div_eq_div_iff (by positivity) hD.ne']
    linear_combination (-(Real.cosh (2 * Y) - Real.cos (2 * X))) * hρ
  · rw [e2, hP, him, div_eq_div_iff (by positivity) hD.ne']
    ring

/-- The rate of the conformal radius. -/
theorem crad_rate {ζ : ℂ} (h : ζ ≠ 1) :
    -(2 * ‖ζ‖ ^ 2 * (radQ ζ).re) + (1 - ‖ζ‖ ^ 2) * ((radQ ζ).re ^ 2 - (radialDerivFactor ζ).re) = 0 := by
  have h0 : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.2 h.symm
  have hn : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have hre : (radialDerivFactor ζ).re = 2 * ((1 - ζ.re) ^ 2 - ζ.im ^ 2) / (‖1 - ζ‖ ^ 2) ^ 2 - 1 := by
    unfold radialDerivFactor
    rw [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.normSq_eq_norm_sq, norm_pow]
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hP := norm_one_sub_sq ζ
  have hs : ζ.im ^ 2 = ‖ζ‖ ^ 2 - ζ.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, (radQ_parts h).1, hs]
  set P := ‖1 - ζ‖ ^ 2
  set a := ‖ζ‖ ^ 2
  set c := ζ.re
  have ha : a = P - 1 + 2 * c := by linarith
  rw [ha]
  field_simp
  ring

end IGBlueprint.Lib.N39_2Fin
