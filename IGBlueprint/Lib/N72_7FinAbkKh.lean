import IGBlueprint.Lib.N72_7FinAbkMob

/-!
# Node 72.7, `AbsBankN`: `kh` in the disc

`circ_kh`: on the closed half-plane `circ y τ ∘ kh ρ τ = dk y ρ`. So `kh ρ τ` is injective and continuous there (`kh_inj`, `kh_cont`). `neg_arc`: if `circ y τ` takes infinity to
the tip `W`, each angle of `(W, y)` comes from a negative real.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_inj)
open IGBlueprint.Lib.N6_3Nest (cdisk)

variable {ρ τ : ℝ}

/-- The first clause of `Clean`: the tip is not on the closed arc. -/
def Cl (ρ τ : ℝ) : Prop := ∀ s ∈ Icc (-1 : ℝ) 1, 0 < 1 - τ * Real.tan (ρ * s / 2)

theorem cos_ne (h0 : 0 < ρ) (h1 : ρ < 1) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : Complex.cos (ρ * ζ / 2) ≠ 0 := fun h => by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have h2 : ‖(ρ : ℂ) * ζ / 2‖ < 1 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have := hζ.2
    simp only [Complex.norm_ofNat]
    nlinarith [norm_nonneg ζ]
  have h3 : ‖(2 * (k : ℂ) + 1) * π / 2‖ = |(2 * (k : ℝ) + 1)| * π / 2 := by
    rw [show (2 * (k : ℂ) + 1) * π / 2 = (((2 * (k : ℝ) + 1) * π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos Real.pi_pos, abs_two]
  rw [hk, h3] at h2
  have h4 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := Int.one_le_abs (by omega)
    exact_mod_cast this
  nlinarith [Real.pi_gt_three]

/-- With `t = tan a` the two sides `1 + i t`, `1 - i t` are `exp (± i a) / cos a`. -/
theorem tan_exp {a : ℂ} (h : Complex.cos a ≠ 0) : (1 + Complex.I * Complex.tan a) * Complex.cos a = Complex.exp (Complex.I * a) ∧
    (1 - Complex.I * Complex.tan a) * Complex.cos a = Complex.exp (-(Complex.I * a)) := by
  have h1 : Complex.tan a * Complex.cos a = Complex.sin a := Complex.tan_mul_cos h
  constructor
  · rw [mul_comm Complex.I a, Complex.exp_mul_I]; linear_combination Complex.I * h1
  · rw [show -(Complex.I * a) = (-a) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; linear_combination -Complex.I * h1

theorem tan_ne (h0 : 0 < ρ) (h1 : ρ < 1) (hc : Cl ρ τ) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : 1 - τ * Complex.tan (ρ * ζ / 2) ≠ 0 := fun h => by
  set a : ℂ := ρ * ζ / 2 with ha
  obtain ⟨e1, e2⟩ := tan_exp (cos_ne h0 h1 hζ)
  have hτ : (τ : ℂ) ≠ 0 := fun e => by rw [e] at h; simp at h
  have ht : Complex.tan a = ((τ⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [eq_comm, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h)
  -- the tangent is real, so `a` is real
  have h3 : ‖1 + Complex.I * Complex.tan a‖ = ‖1 - Complex.I * Complex.tan a‖ := by
    rw [ht, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
  have h4 : ‖Complex.exp (Complex.I * a)‖ = ‖Complex.exp (-(Complex.I * a))‖ := by rw [← e1, ← e2, norm_mul, norm_mul, h3]
  rw [Complex.norm_exp, Complex.norm_exp] at h4
  have h5 := Real.exp_injective h4
  have h6 : a.im = 0 := by simp at h5; linarith
  have h7 : ζ.im = 0 := by
    rw [ha, show (ρ : ℂ) * ζ / 2 = ((ρ / 2 : ℝ) : ℂ) * ζ by push_cast; ring, Complex.im_ofReal_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (by positivity)
  have h8 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h7)
  have h9 : ζ.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ.2)
  have h10 := hc _ h9
  rw [ha, h8] at h
  have h11 : ((1 - τ * Real.tan (ρ * ζ.re / 2) : ℝ) : ℂ) = 0 := by push_cast; exact h
  exact h10.ne' (Complex.ofReal_eq_zero.1 h11)

/-- **`kh` in the disc.** -/
theorem circ_kh (y : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (hc : Cl ρ τ) {z : Sph} (hz : z ∈ closure half) :
    kh ρ τ z ∈ closure half ∧ circ y τ (kh ρ τ z) = dk y ρ z := by
  have hζ : mE z ∈ cdisk 1 := mE_mem hz
  set ζ := mE z with hζd
  set t := Complex.tan (ρ * ζ / 2) with ht
  have hd : 1 - τ * t ≠ 0 := tan_ne h0 h1 hc hζ
  have hcs := cos_ne h0 h1 hζ
  obtain ⟨e1, e2⟩ := tan_exp hcs
  have hm : 1 - Complex.I * t ≠ 0 := fun h => by rw [← ht, h, zero_mul] at e2; exact Complex.exp_ne_zero _ e2.symm
  have k1 : 1 + τ * (t / (1 - τ * t)) + Complex.I * (t / (1 - τ * t)) = (1 + Complex.I * t) / (1 - τ * t) := by field_simp; ring
  have k2 : 1 + τ * (t / (1 - τ * t)) - Complex.I * (t / (1 - τ * t)) = (1 - Complex.I * t) / (1 - τ * t) := by field_simp; ring
  have h2 : mob τ (t / (1 - τ * t)) = Complex.exp (Complex.I * (ρ * ζ)) := by
    unfold mob
    rw [k1, k2, div_div_div_cancel_right₀ hd, div_eq_iff hm]
    refine mul_right_cancel₀ hcs ?_
    rw [mul_assoc, e1, e2, ← Complex.exp_add]
    congr 1; ring
  have h3 : ‖Complex.exp (Complex.I * (ρ * ζ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : 0 ≤ ζ.im := hζ.1
    simp; positivity
  refine ⟨N4_1.pt_mem_closure_half (im_of_mob (by rw [k2]; exact div_ne_zero hm hd) (h2.symm ▸ h3)), ?_⟩
  show circ y τ (pt (t / (1 - τ * t))) = pt (Complex.exp (Complex.I * ((y : ℂ) + ρ * ζ)))
  rw [circ_pt, h2, mul_add, Complex.exp_add, mul_comm Complex.I (y : ℂ)]; rfl

theorem dk_inj (y : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) : InjOn (dk y ρ) (closure half) := by
  intro a ha b hb h
  have h2 := OnePoint.coe_injective h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have h3 : (ρ : ℂ) * (mE a - mE b) = ((n * (2 * π) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    push_cast; linear_combination hn
  have h4 : ‖(ρ : ℂ) * (mE a - mE b)‖ < 2 * π := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h5 := (norm_sub_le (mE a) (mE b)).trans (add_le_add (mE_mem ha).2 (mE_mem hb).2)
    nlinarith [Real.pi_gt_three, norm_nonneg (mE a - mE b)]
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h4
  have h5 : |(n : ℝ)| < 1 := by
    by_contra h6
    nlinarith [Real.two_pi_pos, not_lt.1 h6]
  have h6 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  rw [h6] at h3
  have h7 : mE a - mE b = 0 := by
    have : (ρ : ℂ) * (mE a - mE b) = 0 := by rw [h3]; simp
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast h0.ne')
  exact mE_inj ha hb (sub_eq_zero.1 h7)

theorem kh_inj (h0 : 0 < ρ) (h1 : ρ < 1) (hc : Cl ρ τ) : InjOn (kh ρ τ) (closure half) := fun a ha b hb h =>
  dk_inj 0 h0 h1 ha hb (by rw [← (circ_kh 0 h0 h1 hc ha).2, ← (circ_kh 0 h0 h1 hc hb).2, h])

theorem kh_cont (h0 : 0 < ρ) (h1 : ρ < 1) (hc : Cl ρ τ) : ContinuousOn (kh ρ τ) (closure half) := by
  have hm : ContinuousOn (fun z : Sph => (ρ : ℂ) * mE z / 2) (closure half) := (continuousOn_const.mul mE_cont).div_const 2
  have ht : ContinuousOn (fun z : Sph => Complex.tan (ρ * mE z / 2)) (closure half) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.tan) (Complex.continuousAt_tan.2 (cos_ne h0 h1 (mE_mem hz))) (hm z hz)
  exact OnePoint.continuous_coe.comp_continuousOn (ht.div (continuousOn_const.sub (continuousOn_const.mul ht)) fun z hz => tan_ne h0 h1 hc (mE_mem hz))

/-- **The negative half-line is the arc from the tip to `y`.** -/
theorem neg_arc {y W : ℝ} (hp : circ y τ pole = cpt W) (h1 : W < y) (h2 : y < W + 2 * π) {θ : ℝ} (hθ : θ ∈ Ioo W y) :
    ∃ x < (0 : ℝ), circ y τ (realPt x) = cpt θ := by
  set β := (y - W) / 2 with hβ
  have hb : 0 < β ∧ β < π := ⟨by linarith, by linarith⟩
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  -- the value of `τ`
  have hτ : τ * Real.sin β + Real.cos β = 0 := by
    rw [circ_pole] at hp
    have h3 : cis y * ((τ + Complex.I) / (τ - Complex.I)) = cis W := OnePoint.coe_injective hp
    have h4 : cis y = cis W * cis β * cis β := by
      unfold cis; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hβ]; push_cast; ring
    rw [h4, mul_div_assoc', div_eq_iff sub_ne] at h3
    have h5 : cis β * cis β * (τ + Complex.I) = τ - Complex.I := mul_left_cancel₀ (cis_ne W) (by linear_combination h3)
    have h6 : cis β = Real.cos β + Real.sin β * Complex.I := by unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
    have h7 : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq β
    have h8 : (cis β) * (τ + Complex.I) = (Real.cos β - Real.sin β * Complex.I) * (τ - Complex.I) := by
      have h9 : (Real.cos β - Real.sin β * Complex.I) * cis β = 1 := by rw [h6]; linear_combination h7 - (Real.sin β : ℂ) ^ 2 * Complex.I_sq
      linear_combination (Real.cos β - Real.sin β * Complex.I) * h5 - cis β * (τ + Complex.I) * h9
    rw [h6] at h8
    have h9 := congrArg Complex.im h8
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at h9
    linarith
  set α := (θ - y) / 2 with hα
  have ha : -β < α ∧ α < 0 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsa : Real.sin α < 0 := Real.sin_neg_of_neg_of_neg_pi_lt ha.2 (by linarith)
  have hd : 0 < Real.cos α - τ * Real.sin α := by
    have h3 : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_add] at h3
    have h4 : (Real.cos α - τ * Real.sin α) * Real.sin β = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by linear_combination (-Real.sin α) * hτ
    rw [← h4] at h3
    exact pos_of_mul_pos_left h3 hsb.le
  refine ⟨Real.sin α / (Real.cos α - τ * Real.sin α), div_neg_of_neg_of_pos hsa hd, ?_⟩
  show circ y τ (pt _) = _
  rw [circ_pt]
  have hdc : ((Real.cos α : ℂ) - τ * Real.sin α) ≠ 0 := by exact_mod_cast hd.ne'
  have h6 : cis α = Real.cos α + Real.sin α * Complex.I := by unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
  have h7 : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq α
  have h9 : (Real.cos α - Real.sin α * Complex.I) * cis α = 1 := by rw [h6]; linear_combination h7 - (Real.sin α : ℂ) ^ 2 * Complex.I_sq
  have h8 : mob τ ((Real.sin α / (Real.cos α - τ * Real.sin α) : ℝ) : ℂ) = cis α * cis α := by
    unfold mob
    have hq : ((Real.sin α / (Real.cos α - τ * Real.sin α) : ℝ) : ℂ) * (Real.cos α - τ * Real.sin α) = Real.sin α := by push_cast; exact div_mul_cancel₀ _ (by push_cast at hdc; exact hdc)
    set q : ℂ := ((Real.sin α / (Real.cos α - τ * Real.sin α) : ℝ) : ℂ) with hqd
    rw [div_eq_iff (den_ne (by rw [hqd, Complex.ofReal_im]))]
    refine mul_right_cancel₀ hdc ?_
    have g1 : (1 + τ * q + Complex.I * q) * (Real.cos α - τ * Real.sin α) = cis α := by rw [h6]; linear_combination (τ + Complex.I) * hq
    have g2 : (1 + τ * q - Complex.I * q) * (Real.cos α - τ * Real.sin α) = Real.cos α - Real.sin α * Complex.I := by linear_combination (τ - Complex.I) * hq
    rw [g1, mul_assoc, g2]; linear_combination -cis α * h9
  rw [h8]
  show pt _ = pt (cis θ)
  congr 1
  unfold cis; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [hα]; push_cast; ring

end IGBlueprint.Lib.N72_7Fin.Abk
