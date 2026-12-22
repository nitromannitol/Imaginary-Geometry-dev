import IGBlueprint.Lib.N5_2FinJ

/-! # A symmetric chart of the half plane with an open interval

`koeI α β` maps the upper half of the unit disc with its diameter onto the upper half plane with
the interval `(α, β)`, for `α < 0 < β`: the Koebe map followed by a Möbius map. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N5_2Fin

/-- The size of the Koebe map. -/
def koeR (α β : ℝ) : ℝ := -(α * β) / (β - α)

/-- The chart of the half plane with the interval `(α, β)`. -/
def koeI (α β : ℝ) (z : ℂ) : ℂ := β * koe 1 (koeR α β) z / (β + koe 1 (koeR α β) z)

section

variable {α β : ℝ} (hα : α < 0) (hβ : 0 < β)

include hα hβ

theorem koeR_pos : 0 < koeR α β :=
  div_pos (neg_pos.2 (mul_neg_of_neg_of_pos hα hβ)) (by linarith)

theorem koeR_mul : koeR α β * (β - α) = -(α * β) := by
  unfold koeR
  have : β - α ≠ 0 := by linarith
  field_simp

theorem koeR_lt : koeR α β < β := by
  unfold koeR
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos hβ hβ]

omit hα hβ in
theorem one_sq' : (1 : ℝ) * 1 = 1 := one_mul 1

theorem koeI_den {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (β : ℂ) + koe 1 (koeR α β) z ≠ 0 := by
  intro h
  have h1 := koe_add (ρ := koeR α β) one_sq' hz
  have hr : 0 < ((1 + ((1 : ℝ) : ℂ) * z) / (1 - ((1 : ℝ) : ℂ) * z)).re := cayley_re (by
    rw [norm_sign_mul one_sq']; exact mem_ball_zero_iff.1 hz)
  set s := (1 + ((1 : ℝ) : ℂ) * z) / (1 - ((1 : ℝ) : ℂ) * z) with hs
  have h2 : koe 1 (koeR α β) z = -(β : ℂ) := by linear_combination h
  rw [h2, one_mul] at h1
  have h3 : ((koeR α β - β : ℝ) : ℂ) = (koeR α β : ℂ) * s ^ 2 := by
    rw [← h1]; push_cast; ring
  have hi := congrArg Complex.im h3
  have hre := congrArg Complex.re h3
  rw [Complex.ofReal_im, Complex.im_ofReal_mul, sq, Complex.mul_im] at hi
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, sq, Complex.mul_re] at hre
  have hρ := koeR_pos hα hβ
  have hlt := koeR_lt hα hβ
  have h4 : s.im = 0 := by
    have : koeR α β * (2 * (s.re * s.im)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hρ.ne'
    · rcases mul_eq_zero.1 h with h | h
      · norm_num at h
      · exact (mul_eq_zero.1 h).resolve_left hr.ne'
  rw [h4] at hre
  nlinarith [mul_pos hρ (mul_pos hr hr)]

omit hα in
/-- The Möbius map multiplies the imaginary part by a positive number. -/
theorem mob_im {w : ℂ} (hw : (β : ℂ) + w ≠ 0) :
    ∃ c > 0, (β * w / (β + w)).im = c * w.im := by
  have h2 : 0 < Complex.normSq (β + w) := Complex.normSq_pos.2 hw
  refine ⟨β ^ 2 / Complex.normSq (β + w), by positivity, ?_⟩
  rw [Complex.div_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im]
  field_simp
  ring

/-- **The chart is symmetric.** -/
theorem sym_koeI : Sym 1 (koeI α β) where
  pos := one_pos
  diff := by
    have h := (sym_koe (ρ := koeR α β) one_sq' (koeR_pos hα hβ)).diff
    exact ((differentiableOn_const _).mul h).div ((differentiableOn_const _).add h)
      fun z hz => koeI_den hα hβ hz
  inj := by
    intro z hz z' hz' he
    refine (sym_koe (ρ := koeR α β) one_sq' (koeR_pos hα hβ)).inj hz hz' ?_
    have h1 := koeI_den hα hβ hz
    have h2 := koeI_den hα hβ hz'
    unfold koeI at he
    rw [div_eq_div_iff h1 h2] at he
    have hb : (β : ℂ) * β ≠ 0 := by
      have : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
      exact mul_ne_zero this this
    refine mul_left_cancel₀ hb ?_
    linear_combination he
  real x hx := by
    have hx' := Sym.mem_ball_real.2 hx
    obtain ⟨c, -, hc⟩ := mob_im hβ (koeI_den hα hβ hx')
    unfold koeI
    rw [hc, (sym_koe (ρ := koeR α β) one_sq' (koeR_pos hα hβ)).real x hx, mul_zero]
  up z hz hi := by
    obtain ⟨c, hc0, hc⟩ := mob_im hβ (koeI_den hα hβ hz)
    unfold koeI
    rw [hc]
    exact mul_pos hc0 ((sym_koe (ρ := koeR α β) one_sq' (koeR_pos hα hβ)).up z hz hi)
  zero := by
    unfold koeI
    rw [(sym_koe (ρ := koeR α β) one_sq' (koeR_pos hα hβ)).zero, mul_zero, zero_div]

/-- The diameter goes into the interval. -/
theorem koeI_real {x : ℝ} (hx : |x| < 1) :
    α < (koeI α β x).re ∧ (koeI α β x).re < β := by
  have hρ := koeR_pos hα hβ
  have hlt := koeR_lt hα hβ
  have hm := koeR_mul hα hβ
  have hx' := Sym.mem_ball_real.2 hx
  have hd := koeI_den hα hβ hx'
  have hS := sym_koe (ρ := koeR α β) one_sq' hρ
  have hre := hS.real_eq hx
  set w := (koe 1 (koeR α β) x).re with hw
  have h1 := koe_add (ρ := koeR α β) one_sq' hx'
  have hn : ‖((1 : ℝ) : ℂ) * (x : ℂ)‖ < 1 := by
    rw [norm_sign_mul one_sq']; exact mem_ball_zero_iff.1 hx'
  have hr := cayley_re hn
  obtain ⟨c, -, hi⟩ := cayley_im hn
  have hi0 : ((1 + ((1 : ℝ) : ℂ) * (x : ℂ)) / (1 - ((1 : ℝ) : ℂ) * (x : ℂ))).im = 0 := by
    rw [hi, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, mul_zero]
  have h2 : 0 < w + koeR α β := by
    have h3 := congrArg Complex.re h1
    rw [one_mul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, sq, Complex.mul_re,
      hi0, mul_zero, sub_zero] at h3
    rw [hw, h3]
    positivity
  have hbw : 0 < β + w := by linarith
  have e : koeI α β x = ((β * w / (β + w) : ℝ) : ℂ) := by
    unfold koeI
    rw [hre]
    push_cast
    rfl
  rw [e, Complex.ofReal_re, lt_div_iff₀ hbw, div_lt_iff₀ hbw]
  constructor <;> nlinarith

/-- **The chart is onto** the half plane with the interval. -/
theorem koeI_surj {ζ : ℂ} (hζ : 0 < ζ.im ∨ ζ.im = 0 ∧ α < ζ.re ∧ ζ.re < β) :
    ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ koeI α β z = ζ := by
  have hm := koeR_mul hα hβ
  have hd : (β : ℂ) - ζ ≠ 0 := by
    intro h
    have e : ζ = (β : ℂ) := (sub_eq_zero.1 h).symm
    rw [e] at hζ
    simp at hζ
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
  set w : ℂ := β * ζ / (β - ζ) with hw
  have hwi : 0 < (w + ((1 * koeR α β : ℝ) : ℂ)).im ∨ (w + ((1 * koeR α β : ℝ) : ℂ)).im = 0 ∧
      0 < 1 * (w + ((1 * koeR α β : ℝ) : ℂ)).re := by
    have h2 : 0 < Complex.normSq (β - ζ) := Complex.normSq_pos.2 hd
    have hi : w.im = β ^ 2 / Complex.normSq (β - ζ) * ζ.im := by
      rw [hw, Complex.div_im]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im]
      field_simp
      ring
    rcases hζ with h | ⟨h, h1, h3⟩
    · left
      rw [Complex.add_im, Complex.ofReal_im, add_zero, hi]
      positivity
    · right
      refine ⟨by rw [Complex.add_im, Complex.ofReal_im, add_zero, hi, h, mul_zero], ?_⟩
      have e : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      have e2 : w = ((β * ζ.re / (β - ζ.re) : ℝ) : ℂ) := by
        rw [hw]
        conv_lhs => rw [e]
        push_cast
        rfl
      rw [e2, one_mul, one_mul, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      have h4 : 0 < β - ζ.re := by linarith
      have h5 : 0 < β - α := by linarith
      have h6 : β * ζ.re / (β - ζ.re) + koeR α β = β ^ 2 * (ζ.re - α) / ((β - ζ.re) * (β - α)) := by
        unfold koeR
        field_simp
        ring
      rw [h6]
      have : 0 < ζ.re - α := by linarith
      positivity
  obtain ⟨z, hz, hz0, hzw⟩ := koe_surj (σ := 1) one_sq' (koeR_pos hα hβ) hwi
  refine ⟨z, hz, hz0, ?_⟩
  have h1 : koe 1 (koeR α β) z = w := add_right_cancel hzw
  unfold koeI
  rw [h1, hw]
  have h3 : (β : ℂ) + β * ζ / (β - ζ) = β * β / (β - ζ) := by field_simp; ring
  rw [h3]
  field_simp

end

end IGBlueprint.Lib.ExtWangWuLevel
