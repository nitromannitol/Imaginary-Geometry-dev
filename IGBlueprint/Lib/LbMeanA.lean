import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

/-! # A bounded Lyapunov function for the gap when it reaches the endpoints

Let `κ ≥ 0`, `q > 0` with `4κ < q`. Put `β = -4κ/q ∈ (-1, 0]`, `ℓ = 2m/q`, and
`ψ(v) = e^{ℓ v} (sin(v/4) cos(v/4)^β - sin(v/2)/4)`, `f(y) = -∫₀^y ψ`. Then on `[0, 2π)`
`(q/2) f'' + (κ cot(y/2) - m) f' ≤ -(q/16) e^{-2π|ℓ|}` (`gen_bound`), and the oscillation of `f`
on `[0, c]`, `c < 2π`, is at most `e^{2π|ℓ|} (4/(β+1) + π/2)` (`fL_sub_le`): the antiderivative
of `sin(v/4) cos(v/4)^β` is `-(4/(β+1)) cos(v/4)^{β+1}`, bounded because `β > -1`. -/

namespace IGBlueprint.Lib.LbMean

/-- The bracket of `ψ`. -/
def pP (β v : ℝ) : ℝ := Real.sin (v / 4) * Real.cos (v / 4) ^ β - Real.sin (v / 2) / 4

/-- Its derivative. -/
def dP (β v : ℝ) : ℝ :=
  Real.cos (v / 4) * (1 / 4) * Real.cos (v / 4) ^ β +
    Real.sin (v / 4) * (-Real.sin (v / 4) * (1 / 4) * β * Real.cos (v / 4) ^ (β - 1)) -
      Real.cos (v / 2) * (1 / 2) / 4

/-- The weight `ψ`. -/
def ψF (l β v : ℝ) : ℝ := Real.exp (l * v) * pP β v

/-- Its derivative. -/
def dψF (l β v : ℝ) : ℝ := Real.exp (l * v) * l * pP β v + Real.exp (l * v) * dP β v

/-- The Lyapunov function `f(y) = -∫₀^y ψ`. -/
def fL (l β y : ℝ) : ℝ := -∫ v in (0 : ℝ)..y, ψF l β v

/-- The open interval where `cos(v/4) > 0`. -/
def VV : Set ℝ := Ioo (-(2 * π)) (2 * π)

theorem isOpen_VV : IsOpen VV := isOpen_Ioo

theorem cos_pos_of_mem {v : ℝ} (hv : v ∈ VV) : 0 < Real.cos (v / 4) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [hv.1, hv.2]

theorem hasDerivAt_div4 (v : ℝ) : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) v :=
  (hasDerivAt_id' v).div_const 4

theorem hasDerivAt_pP (β : ℝ) {v : ℝ} (hv : v ∈ VV) : HasDerivAt (pP β) (dP β v) v := by
  have hc := cos_pos_of_mem hv
  have h1 := (hasDerivAt_div4 v).sin
  have h2 := ((hasDerivAt_div4 v).cos).rpow_const (p := β) (Or.inl hc.ne')
  have h3 := ((hasDerivAt_id' v).div_const 2).sin
  have h := (h1.mul h2).sub (h3.div_const 4)
  exact (show HasDerivAt (pP β) _ v from h).congr_deriv (by unfold dP; ring)

theorem hasDerivAt_ψF (l β : ℝ) {v : ℝ} (hv : v ∈ VV) : HasDerivAt (ψF l β) (dψF l β v) v := by
  have he := ((hasDerivAt_id' v).const_mul l).exp
  have h := he.mul (hasDerivAt_pP β hv)
  exact (show HasDerivAt (ψF l β) _ v from h).congr_deriv (by unfold dψF; ring)

theorem continuousOn_ψF (l β : ℝ) : ContinuousOn (ψF l β) VV :=
  fun v hv => (hasDerivAt_ψF l β hv).continuousAt.continuousWithinAt

theorem contDiffOn_ψF (l β : ℝ) {n : WithTop ℕ∞} : ContDiffOn ℝ n (ψF l β) VV := by
  have hlin : ContDiff ℝ n (fun v : ℝ => v / 4) := contDiff_id.div_const 4
  have hc : ContDiffOn ℝ n (fun v : ℝ => Real.cos (v / 4) ^ β) VV :=
    (Real.contDiff_cos.comp hlin).contDiffOn.rpow_const_of_ne fun v hv => (cos_pos_of_mem hv).ne'
  have hs : ContDiff ℝ n (fun v : ℝ => Real.sin (v / 4)) := Real.contDiff_sin.comp hlin
  have hs2 : ContDiff ℝ n (fun v : ℝ => Real.sin (v / 2) / 4) :=
    (Real.contDiff_sin.comp (contDiff_id.div_const 2)).div_const 4
  have he : ContDiff ℝ n (fun v : ℝ => Real.exp (l * v)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  exact he.contDiffOn.mul ((hs.contDiffOn.mul hc).sub hs2.contDiffOn)

theorem uIcc_subset_VV {y : ℝ} (hy : y ∈ VV) : uIcc 0 y ⊆ VV := by
  have h0 : (0 : ℝ) ∈ VV := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  intro z hz
  rcases hz with ⟨h1, h2⟩
  constructor
  · exact lt_of_lt_of_le (lt_min h0.1 hy.1) h1
  · exact lt_of_le_of_lt h2 (max_lt h0.2 hy.2)

theorem hasDerivAt_fL (l β : ℝ) {y : ℝ} (hy : y ∈ VV) :
    HasDerivAt (fL l β) (-ψF l β y) y := by
  have hI : IntervalIntegrable (ψF l β) volume 0 y :=
    ((continuousOn_ψF l β).mono (uIcc_subset_VV hy)).intervalIntegrable
  have hm := (continuousOn_ψF l β).stronglyMeasurableAtFilter (μ := volume) isOpen_VV y hy
  have hc := (continuousOn_ψF l β).continuousAt (isOpen_VV.mem_nhds hy)
  exact (intervalIntegral.integral_hasDerivAt_right hI hm hc).neg

theorem contDiffOn_fL (l β : ℝ) : ContDiffOn ℝ 3 (fL l β) VV := by
  have h3 : (3 : WithTop ℕ∞) = 2 + 1 := rfl
  rw [h3, contDiffOn_succ_iff_deriv_of_isOpen isOpen_VV]
  refine ⟨fun y hy => (hasDerivAt_fL l β hy).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by decide), ?_⟩
  refine ((contDiffOn_ψF l β).neg).congr fun y hy => ?_
  exact (hasDerivAt_fL l β hy).deriv

/-! ### The generator bound -/

theorem gen_core {q κ β y : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) (hβ : q * β = -4 * κ) (hβ1 : β ≤ 1)
    (hy : y ∈ Ico 0 (2 * π)) :
    q / 16 ≤ q / 2 * dP β y + κ * Real.cot (y / 2) * pP β y := by
  rcases eq_or_lt_of_le hy.1 with h0 | hpos
  · subst h0
    simp only [dP, pP, zero_div, Real.sin_zero, Real.cos_zero, Real.one_rpow, Real.cot_eq_cos_div_sin, div_zero]
    linarith
  set S := Real.sin (y / 4) with hS
  set C := Real.cos (y / 4) with hC
  have hSpos : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hy.2])
  have hCpos : 0 < C := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hy.2]⟩
  have hC1 : C ≤ 1 := Real.cos_le_one _
  set w := C ^ β with hw
  set wC := C ^ (β - 1) with hwC
  have r2 : wC * C = w := by
    rw [hwC, Real.rpow_sub_one hCpos.ne', div_mul_cancel₀ _ hCpos.ne']
  have hs2 : Real.sin (y / 2) = 2 * S * C := by
    rw [show y / 2 = 2 * (y / 4) by ring, Real.sin_two_mul]
  have hc2 : Real.cos (y / 2) = 2 * C ^ 2 - 1 := by
    rw [show y / 2 = 2 * (y / 4) by ring, Real.cos_two_mul]
  have r3 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set ct := Real.cot (y / 2) with hct
  have r1 : ct * (2 * S * C) = 2 * C ^ 2 - 1 := by
    rw [hct, Real.cot_eq_cos_div_sin, hs2, hc2, div_mul_cancel₀]
    positivity
  have hG : q / 2 * dP β y + κ * ct * pP β y =
      q / 2 * (C * (1 / 4) * w + S * (-S * (1 / 4) * β * wC) - (2 * C ^ 2 - 1) * (1 / 2) / 4) +
        κ * ct * (S * w - 2 * S * C / 4) := by
    simp only [dP, pP, hs2, hc2]
    rfl
  have key : C * (q / 2 * (C * (1 / 4) * w + S * (-S * (1 / 4) * β * wC) -
      (2 * C ^ 2 - 1) * (1 / 2) / 4) + κ * ct * (S * w - 2 * S * C / 4) -
        (q / 8 + κ / 2) * (C * w - C ^ 2 + 1 / 2)) = 0 := by
    linear_combination (κ * (w - C / 2) / 2) * r1 + (-(q / 8) * β * S ^ 2) * r2 +
      (-(w * S ^ 2 / 8)) * hβ + (κ * w / 2) * r3
  have hG' : q / 2 * dP β y + κ * ct * pP β y = (q / 8 + κ / 2) * (C * w - C ^ 2 + 1 / 2) := by
    rw [hG]
    have := (mul_eq_zero.1 key).resolve_left hCpos.ne'
    linarith
  have hwC1 : C ≤ w := by
    have := Real.rpow_le_rpow_of_exponent_ge hCpos hC1 hβ1
    rwa [Real.rpow_one] at this
  rw [hG']
  have : C ^ 2 ≤ C * w := by nlinarith
  nlinarith

theorem gen_bound {q κ m l β y : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) (hl : q * l = 2 * m)
    (hβ : q * β = -4 * κ) (hβ1 : β ≤ 1) (hy : y ∈ Ico 0 (2 * π)) :
    q / 16 * Real.exp (-(2 * π * |l|)) ≤
      q / 2 * dψF l β y + (κ * Real.cot (y / 2) - m) * ψF l β y := by
  have hcore := gen_core hq hκ hβ hβ1 hy
  have e1 : q / 2 * dψF l β y + (κ * Real.cot (y / 2) - m) * ψF l β y =
      Real.exp (l * y) * (q / 2 * dP β y + κ * Real.cot (y / 2) * pP β y) := by
    simp only [dψF, ψF]
    have : m = q * l / 2 := by linarith
    rw [this]
    ring
  rw [e1]
  have hE : Real.exp (-(2 * π * |l|)) ≤ Real.exp (l * y) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : -(|l| * y) ≤ l * y := by
      have := neg_abs_le l
      nlinarith [hy.1]
    have h2 : |l| * y ≤ |l| * (2 * π) := mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg l)
    linarith
  have hq16 : 0 ≤ q / 16 := by positivity
  calc q / 16 * Real.exp (-(2 * π * |l|)) ≤ q / 16 * Real.exp (l * y) :=
        mul_le_mul_of_nonneg_left hE hq16
    _ = Real.exp (l * y) * (q / 16) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le

/-! ### The oscillation bound -/

/-- The antiderivative of `sin(v/4) cos(v/4)^β`. -/
def qQ (β v : ℝ) : ℝ := -(4 / (β + 1)) * Real.cos (v / 4) ^ (β + 1)

theorem hasDerivAt_qQ {β v : ℝ} (hβ : -1 < β) (hv : v ∈ VV) :
    HasDerivAt (qQ β) (Real.sin (v / 4) * Real.cos (v / 4) ^ β) v := by
  have hc := cos_pos_of_mem hv
  have h := (((hasDerivAt_div4 v).cos).rpow_const (p := β + 1) (Or.inl hc.ne')).const_mul
    (-(4 / (β + 1)))
  have hb : β + 1 ≠ 0 := by linarith
  refine (show HasDerivAt (qQ β) _ v from h).congr_deriv ?_
  rw [show β + 1 - 1 = β by ring]
  field_simp

theorem qQ_mem {β v : ℝ} (hβ : -1 < β) (hv : v ∈ VV) : qQ β v ∈ Icc (-(4 / (β + 1))) 0 := by
  have hc := cos_pos_of_mem hv
  have hb : 0 < 4 / (β + 1) := div_pos (by norm_num) (by linarith)
  have h0 : 0 ≤ Real.cos (v / 4) ^ (β + 1) := Real.rpow_nonneg hc.le _
  have h1 : Real.cos (v / 4) ^ (β + 1) ≤ 1 :=
    Real.rpow_le_one hc.le (Real.cos_le_one _) (by linarith)
  unfold qQ
  constructor <;> nlinarith

theorem abs_ψF_le {l β v : ℝ} (hv : v ∈ Icc 0 (2 * π)) :
    |ψF l β v| ≤ Real.exp (2 * π * |l|) *
      (Real.sin (v / 4) * Real.cos (v / 4) ^ β + 1 / 4) := by
  have hS : 0 ≤ Real.sin (v / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hv.1]) (by linarith [hv.2, Real.pi_pos])
  have hw : 0 ≤ Real.cos (v / 4) ^ β := by
    rcases eq_or_lt_of_le hv.2 with h | h
    · subst h
      rw [show 2 * π / 4 = π / 2 by ring, Real.cos_pi_div_two]
      exact Real.rpow_nonneg le_rfl _
    · exact Real.rpow_nonneg (cos_pos_of_mem ⟨by linarith [hv.1, Real.pi_pos], h⟩).le _
  have hE : Real.exp (l * v) ≤ Real.exp (2 * π * |l|) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : l * v ≤ |l| * v := mul_le_mul_of_nonneg_right (le_abs_self l) hv.1
    have h2 : |l| * v ≤ |l| * (2 * π) := mul_le_mul_of_nonneg_left hv.2 (abs_nonneg l)
    linarith
  have hP : |pP β v| ≤ Real.sin (v / 4) * Real.cos (v / 4) ^ β + 1 / 4 := by
    unfold pP
    have := Real.abs_sin_le_one (v / 2)
    have hSw := mul_nonneg hS hw
    rw [abs_le] at this ⊢
    constructor <;> nlinarith [this.1, this.2]
  rw [ψF, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hE hP (abs_nonneg _) (Real.exp_pos _).le

/-- The oscillation constant. -/
def oscC (l β : ℝ) : ℝ := Real.exp (2 * π * |l|) * (4 / (β + 1) + π / 2)

theorem abs_integral_ψF_le {l β y z : ℝ} (hβ : -1 < β) (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z < 2 * π) : |∫ v in y..z, ψF l β v| ≤ oscC l β := by
  have hsub : Icc y z ⊆ VV := fun v hv =>
    ⟨by linarith [hv.1, Real.pi_pos], lt_of_le_of_lt hv.2 hz⟩
  have hsubu : uIcc y z ⊆ VV := by rw [uIcc_of_le hyz]; exact hsub
  have hcont : ContinuousOn (ψF l β) (uIcc y z) := (continuousOn_ψF l β).mono hsubu
  have hg : ContinuousOn (fun v => Real.sin (v / 4) * Real.cos (v / 4) ^ β) (uIcc y z) :=
    fun v hv => by
      have hc := cos_pos_of_mem (hsubu hv)
      exact ((Real.continuous_sin.comp (continuous_id.div_const 4)).continuousAt.mul
        ((Real.continuous_cos.comp (continuous_id.div_const 4)).continuousAt.rpow_const
          (Or.inl hc.ne'))).continuousWithinAt
  have hgI := hg.intervalIntegrable (μ := volume)
  have hQ : ∫ v in y..z, Real.sin (v / 4) * Real.cos (v / 4) ^ β = qQ β z - qQ β y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv => hasDerivAt_qQ hβ (hsubu hv)) hgI
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := ψF l β) (μ := volume) hyz
  have h2 : ∫ v in y..z, |ψF l β v| ≤ ∫ v in y..z, Real.exp (2 * π * |l|) *
      (Real.sin (v / 4) * Real.cos (v / 4) ^ β + 1 / 4) := by
    refine intervalIntegral.integral_mono_on hyz hcont.intervalIntegrable.abs
      ((hgI.add intervalIntegrable_const).const_mul _) fun v hv => abs_ψF_le ?_
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hgI
    intervalIntegrable_const, hQ, intervalIntegral.integral_const, smul_eq_mul] at h2
  have hqz := qQ_mem hβ (hsub ⟨hyz, le_rfl⟩)
  have hqy := qQ_mem hβ (hsub ⟨le_rfl, hyz⟩)
  have hE := Real.exp_pos (2 * π * |l|)
  have h3 : qQ β z - qQ β y + (z - y) * (1 / 4) ≤ 4 / (β + 1) + π / 2 := by
    nlinarith [hqz.1, hqz.2, hqy.1, hqy.2]
  unfold oscC
  calc |∫ v in y..z, ψF l β v| ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hE.le

theorem fL_sub_le {l β y z : ℝ} (hβ : -1 < β) (hy : y ∈ Ico 0 (2 * π)) (hz : z ∈ Ico 0 (2 * π)) :
    fL l β y - fL l β z ≤ oscC l β := by
  have hyV : y ∈ VV := ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hzV : z ∈ VV := ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
  have hI : ∀ a ∈ VV, IntervalIntegrable (ψF l β) volume 0 a := fun a ha =>
    ((continuousOn_ψF l β).mono (uIcc_subset_VV ha)).intervalIntegrable
  have e1 : fL l β y - fL l β z = ∫ v in y..z, ψF l β v := by
    unfold fL
    rw [← intervalIntegral.integral_interval_sub_left (hI z hzV) (hI y hyV)]
    ring
  rw [e1]
  rcases le_total y z with h | h
  · exact le_trans (le_abs_self _) (abs_integral_ψF_le hβ hy.1 h hz.2)
  · rw [intervalIntegral.integral_symm]
    exact le_trans (neg_le_abs _) (abs_integral_ψF_le hβ hz.1 h hy.2)

end IGBlueprint.Lib.LbMean
