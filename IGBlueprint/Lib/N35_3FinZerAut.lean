import IGBlueprint.Lib.N35_3FinZerWord
import IGBlueprint.Lib.N24_1FinDir

/-!
# Node 35.3: automorphisms of the disk

`aut θ c d = cis θ (d+c)/(1+c̄d)` with inverse `autI θ c`, on the closed disk, and the opening of the second circle:
if `S` is the inverse automorphism, `S ∘ o.f` is again the chart of an opening (`chart_match`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N35_3Zer

open IGBlueprint IGBlueprint.Lib

def aut (θ : ℝ) (c : ℂ) (d : ℂ) : ℂ := cis θ * ((d + c)/(1 + star c * d))

def autI (θ : ℝ) (c : ℂ) (d : ℂ) : ℂ := (cis (-θ) * d - c)/(1 - star c * (cis (-θ) * d))

variable {θ : ℝ} {c : ℂ}

theorem cis_neg_mul (θ : ℝ) : cis (-θ) * cis θ = 1 := by
  unfold cis; rw [← Complex.exp_add]; push_cast; rw [neg_mul, neg_add_cancel, Complex.exp_zero]

theorem norm_cis_one (θ : ℝ) : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ

theorem star_mul_norm_lt (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : ‖star c * d‖ < 1 := by
  rw [norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans_lt hc

theorem den_ne (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : 1 + star c * d ≠ 0 := fun h => by
  have h1 := star_mul_norm_lt hc hd
  rw [show star c * d = -1 by linear_combination h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

theorem den_ne' (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : 1 - star c * d ≠ 0 := fun h => by
  have h1 := star_mul_norm_lt hc hd
  rw [show star c * d = 1 by linear_combination -h, norm_one] at h1
  exact lt_irrefl _ h1

theorem norm_core (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ < 1) : ‖(d + c)/(1 + star c * d)‖ < 1 := by
  have h0 : 0 < ‖1 + star c * d‖ := norm_pos_iff.2 (den_ne hc hd.le)
  rw [norm_div, div_lt_one h0]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have h1 : Complex.normSq (1 + star c * d) - Complex.normSq (d + c) =
      (1 - Complex.normSq c) * (1 - Complex.normSq d) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h2 : Complex.normSq c < 1 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hc two_ne_zero
  have h3 : Complex.normSq d < 1 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_lt_one₀ (norm_nonneg _) hd two_ne_zero
  have := mul_pos (sub_pos.2 h2) (sub_pos.2 h3)
  linarith

theorem aut_mem (hc : ‖c‖ < 1) : MapsTo (aut θ c) D D := fun d hd => by
  rw [D, mem_ball_zero_iff] at hd ⊢
  rw [aut, norm_mul, norm_cis_one, one_mul]
  exact norm_core hc hd

theorem autI_mem (hc : ‖c‖ < 1) : MapsTo (autI θ c) D D := fun d hd => by
  rw [D, mem_ball_zero_iff] at hd ⊢
  have h := norm_core (c := -c) (by rwa [norm_neg]) (d := cis (-θ) * d) (by rwa [norm_mul, norm_cis_one, one_mul])
  rwa [star_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

theorem autI_aut (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : autI θ c (aut θ c d) = d := by
  have h1 := den_ne hc hd
  have h2 : 1 - star c * c ≠ 0 := den_ne' hc hc.le
  have e : cis (-θ) * aut θ c d = (d + c)/(1 + star c * d) := by
    rw [aut, ← mul_assoc, cis_neg_mul, one_mul]
  have h3 : 1 - star c * ((d + c)/(1 + star c * d)) = (1 - star c * c)/(1 + star c * d) := by
    field_simp; ring
  rw [autI, e, h3, div_eq_iff (div_ne_zero h2 h1), ← mul_div_assoc, eq_div_iff h1, sub_mul,
    div_mul_cancel₀ _ h1]
  ring

theorem aut_autI (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : aut θ c (autI θ c d) = d := by
  set e := cis (-θ) * d with he
  have hen : ‖e‖ ≤ 1 := by rwa [he, norm_mul, norm_cis_one, one_mul]
  have h1 := den_ne' hc hen
  have h2 : 1 - star c * c ≠ 0 := den_ne' hc hc.le
  have hd' : d = cis θ * e := by rw [he, ← mul_assoc, mul_comm (cis θ), cis_neg_mul, one_mul]
  have h3 : 1 + star c * ((e - c)/(1 - star c * e)) = (1 - star c * c)/(1 - star c * e) := by
    field_simp; ring
  rw [autI, ← he, aut, h3]
  conv_rhs => rw [hd']
  congr 1
  rw [div_eq_iff (div_ne_zero h2 h1), ← mul_div_assoc, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
  ring

theorem aut_diff (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : DifferentiableAt ℂ (aut θ c) d := by
  unfold aut
  exact ((differentiableAt_fun_id.add_const c).div ((differentiableAt_fun_id.const_mul (star c)).const_add 1)
    (den_ne hc hd)).const_mul _

theorem autI_diff (hc : ‖c‖ < 1) {d : ℂ} (hd : ‖d‖ ≤ 1) : DifferentiableAt ℂ (autI θ c) d := by
  unfold autI
  exact (((differentiableAt_fun_id.const_mul _).sub_const c)).div
    (((differentiableAt_fun_id.const_mul (cis (-θ))).const_mul (star c)).const_sub 1)
    (den_ne' hc (by rwa [norm_mul, norm_cis_one, one_mul]))

theorem aut_injOn (hc : ‖c‖ < 1) : InjOn (aut θ c) D := fun x hx y hy h => by
  rw [← autI_aut (θ := θ) hc (mem_ball_zero_iff.1 hx).le, h, autI_aut hc (mem_ball_zero_iff.1 hy).le]

theorem aut_bij (hc : ‖c‖ < 1) : BijOn (aut θ c) D D :=
  ⟨aut_mem hc, aut_injOn hc, fun d hd => ⟨autI θ c d, autI_mem hc hd, aut_autI hc (mem_ball_zero_iff.1 hd).le⟩⟩

theorem aut_zero : aut θ c 0 = cis θ * c := by simp [aut]

theorem norm_aut_zero : ‖aut θ c 0‖ = ‖c‖ := by rw [aut_zero, norm_mul, norm_cis_one, one_mul]

/-- **The chart of the second opening.** `z'` is the point of the half-plane over `aut θ c 0`. -/
theorem chart_match (hc : ‖c‖ < 1) (a a' : CircleWord) (z : ℂ) (R x : ℝ) (hz : 0 < z.im)
    (h0 : cis a.w = aut θ c (cis a'.w)) {w : ℂ} (hw : 0 ≤ w.im) :
    let o : Opening := ⟨a, z, R, x⟩
    let o' : Opening := ⟨a', o.inv (aut θ c 0), R, x⟩
    aut θ c (o'.f w) = o.f w := by
  intro o o'
  have hz' : 0 < o.z.im := hz
  set P := o.poleImage with hP
  have hPn : ‖P‖ = 1 := N24_1Fin.norm_pole hz'
  have hP0 : P ≠ 0 := N24_1Fin.pole_ne_zero hz'
  set u := aut θ c 0 with hu
  have hun : ‖u‖ < 1 := by rw [hu, norm_aut_zero]; exact hc
  have hPu : P - u ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h] at hun; exact absurd hPn hun.ne
  have huP : u - P ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hPu
  have hPs : P * star P = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hPn]; norm_num
  have hdn : 1 - star u * P ≠ 0 := den_ne' hun hPn.le
  set z' : ℂ := o.inv u with hz1
  have ez : z' * (u - P) = u * star z - P * z := by
    rw [hz1, Opening.inv, ← hP, div_mul_cancel₀ _ huP]
  have ezs : star z' * (1 - star u * P) = star z - star u * P * z := by
    have h1 := congrArg star ez
    simp only [star_mul', star_sub, star_star] at h1
    linear_combination (-P) * h1 + (star z - star z') * hPs
  have hz'0 : 0 < z'.im := by
    have hm := N24_1Fin.f_inv_D hz' (v := u) (by rw [D, mem_ball_zero_iff]; exact hun)
    exact hm.2
  have hw1 : w - star z' ≠ 0 := N35_3Zer.sub_conj_ne' hz'0 hw
  have hw2 : w - star z ≠ 0 := N35_3Zer.sub_conj_ne' hz hw
  -- the inverse automorphism of the first chart
  have key : ∀ y : ℂ, y - star z ≠ 0 → y - star z' ≠ 0 → ‖P * (y - z)/(y - star z)‖ ≤ 1 →
      autI θ c (P * (y - z)/(y - star z)) =
        (cis (-θ) * (P - u)/(1 - star u * P)) * ((y - z')/(y - star z')) := fun y h1 h2 h3 => by
    have h4 : c = cis (-θ) * u := by rw [hu, aut_zero, ← mul_assoc, cis_neg_mul, one_mul]
    have h5 : star c * cis (-θ) = star u := by
      rw [hu, aut_zero, star_mul']
      have : star (cis θ) = cis (-θ) := by
        unfold cis; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
      rw [this, mul_comm]
    have h6 : 1 - star u * (P * (y - z)/(y - star z)) = (1 - star u * P) * (y - star z')/(y - star z) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
      linear_combination ezs
    have h7 : cis (-θ) * (P * (y - z)/(y - star z)) - c = cis (-θ) * (P - u) * (y - z')/(y - star z) := by
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1, h4]
      linear_combination (-cis (-θ)) * ez
    rw [autI, ← mul_assoc (star c), h5, h6, h7]
    field_simp
  have hfn : ∀ y : ℂ, 0 ≤ y.im → ‖o.f y‖ ≤ 1 := fun y hy => by
    have h1 : y - star z ≠ 0 := N35_3Zer.sub_conj_ne' hz hy
    show ‖P * (y - z)/(y - star z)‖ ≤ 1
    rw [norm_div, norm_mul, hPn, one_mul, div_le_one (norm_pos_iff.2 h1)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    nlinarith [mul_nonneg hy hz.le]
  have hs0 : star z' ≠ 0 := fun h => by
    rw [star_eq_zero] at h; rw [h] at hz'0; simp at hz'0
  have hz0' : z' ≠ 0 := fun h => by rw [h] at hz'0; simp at hz'0
  have hzs : star z ≠ 0 := fun h => by
    rw [star_eq_zero] at h; rw [h] at hz; simp at hz
  have e0 := key 0 (by rw [zero_sub]; exact neg_ne_zero.2 hzs) (by rw [zero_sub]; exact neg_ne_zero.2 hs0)
    (hfn 0 (by simp))
  have e1 : P * (0 - z)/(0 - star z) = cis a.w := N24_1Fin.f_zero (o := o) hz'
  rw [e1, h0, autI_aut hc (norm_cis_one _).le] at e0
  have e2 : cis (-θ) * (P - u)/(1 - star u * P) = cis a'.w * star z' / z' := by
    rw [e0]; field_simp; ring
  have e3 : autI θ c (o.f w) = o'.f w := by
    have := key w hw2 hw1 (hfn w hw)
    rw [e2] at this
    refine this.trans ?_
    show cis a'.w * star z' / z' * ((w - z')/(w - star z')) = (cis a'.w * star z' / z') * (w - z')/(w - star z')
    exact (mul_div_assoc _ _ _).symm
  rw [← e3, aut_autI hc (hfn w hw)]

end IGBlueprint.Lib.N35_3Zer
