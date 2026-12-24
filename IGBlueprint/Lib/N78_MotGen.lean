import IGBlueprint.Lib.N78_MotLyp
import InteractingSLE.Spec.Ito.TwoPointGen

/-!
# Node 78.1, `ContThinStep`: the drift of the function of `N78_MotLyp`

`gen_G`: the drift of the bounded function is at most `-c (Im f)² / |f|⁴`; `gen_F`: with a small power of the conformal radius the drift is nonpositive.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex InteractingSLE InteractingSLE.Ito
open scoped Real

namespace IGBlueprint.Lib.N78_Mot

variable {nL nR : ℕ} {κ : ℝ} {p : Coord nL nR × ℝ}

/-- A function which does not depend on the Brownian motion. -/
theorem gen_first {F : Coord nL nR × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F p) (h : ∀ q y, F (q, y) = F (q, 0)) (v : Coord nL nR) :
    itoGen F p v = partialFst F p v ∧ partialSnd F p = 0 := by
  have hc : ∀ q : Coord nL nR × ℝ, HasDerivAt (fun y => F (q.1, y)) 0 q.2 := fun q => by
    have : (fun y => F (q.1, y)) = fun _ => F (q.1, 0) := funext fun y => h q.1 y
    rw [this]; exact hasDerivAt_const _ _
  have hcont : Tendsto (fun y : ℝ => ((p.1, y) : Coord nL nR × ℝ)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h2 : partialSndSnd F p = 0 := by
    refine partialSndSnd_eq_of_hasDerivAt hF (g := fun _ => 0) ?_ (hasDerivAt_const _ _)
    refine (hcont.eventually (hF.eventually (by simp))).mono fun y hy => ?_
    exact partialSnd_eq_of_hasDerivAt (hy.differentiableAt (by norm_num)) (hc _)
  exact ⟨by rw [itoGen, h2]; ring, partialSnd_eq_of_hasDerivAt (hF.differentiableAt (by norm_num)) (hc p)⟩

theorem invIm (f : ℂ) : (f⁻¹).im = -(f.im / ‖f‖ ^ 2) := by rw [Complex.inv_im, Complex.normSq_eq_norm_sq]; ring
theorem invRe (f : ℂ) : (f⁻¹).re = f.re / ‖f‖ ^ 2 := by rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
theorem sq_norm (f : ℂ) : ‖f‖ ^ 2 = f.re ^ 2 + f.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- One angle along the flow. -/
theorem line_arg {f : ℂ} (hf : f ≠ 0) {a : ℝ} (ha : a ≠ 0) {Q : ℂ} (hQ : Q = f - a) (hi : 0 < Q.im) :
    HasDerivAt (fun t : ℝ => arg (Q + t • (2 / f - ((2 / a : ℝ) : ℂ)))) (2 / a * (f.im / ‖f‖ ^ 2)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Q + t • (2 / f - ((2 / a : ℝ) : ℂ))) (2 / f - ((2 / a : ℝ) : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (2 / f - ((2 / a : ℝ) : ℂ))).const_add Q
  have h2 := hasDerivAt_arg_comp h1 (by simpa using mem_slitPlane_of_im_pos hi)
  refine h2.congr_deriv ?_
  have h0 : f - (a : ℂ) ≠ 0 := fun h => by rw [hQ, h] at hi; simp at hi
  simp only [zero_smul, add_zero]
  rw [hQ, im_two_div_sub_div f hf ha h0, invIm]
  ring

/-- **The drift of the angles.** -/
theorem gen_an (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i) :
    itoGen (an ρL ρR) p (coordDensity ρL ρR aL aR (coordF κ p)) =
      -((∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) := by
  rw [(gen_first (cd_an ρL ρR hp) (fun _ _ => rfl) _).1]
  refine partialFst_eq_of_hasDerivAt ((cd_an (n := 1) ρL ρR hp).differentiableAt one_ne_zero) ?_
  have h1 : HasDerivAt (fun t : ℝ => ∑ i, |ρL i| / 2 * arg (p.1.2.1 i + t • (2 / coordF κ p - ((2 / aL i : ℝ) : ℂ))))
      (∑ i, |ρL i| / 2 * (2 / aL i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) 0 :=
    HasDerivAt.fun_sum fun i _ => (line_arg (coordF_ne hp) (haL i).ne (hQL i) (hp.2.1 i)).const_mul (|ρL i| / 2)
  have h2 : HasDerivAt (fun t : ℝ => ∑ i, |ρR i| / 2 * arg (p.1.2.2.1 i + t • (2 / coordF κ p - ((2 / aR i : ℝ) : ℂ))))
      (∑ i, |ρR i| / 2 * (2 / aR i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) 0 :=
    HasDerivAt.fun_sum fun i _ => (line_arg (coordF_ne hp) (haR i).ne' (hQR i) (hp.2.2 i)).const_mul (|ρR i| / 2)
  have h3 := HasDerivAt.fun_sub h1 h2
  suffices e : (∑ i, |ρL i| / 2 * (2 / aL i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2))) - ∑ i, |ρR i| / 2 * (2 / aR i * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) =
      -((∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|) * ((coordF κ p).im / ‖coordF κ p‖ ^ 2)) by
    rw [e] at h3; exact h3
  rw [add_mul, Finset.sum_mul, Finset.sum_mul, neg_add, sub_eq_add_neg]
  simp only [← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have := (haL i).ne
    rw [abs_of_neg (haL i)]; field_simp
  · have := (haR i).ne'
    rw [abs_of_pos (haR i)]; field_simp

/-- **The drift of the sine.** -/
theorem gen_sn (hκ : 0 ≤ κ) (hp : p ∈ obsRegion κ) {v : Coord nL nR} {μ : ℝ} (hv : v.1 = 2 / coordF κ p - (μ : ℂ)) :
    itoGen (sn κ) p v = -((coordF κ p).im * ((4 - κ) * (coordF κ p).re ^ 2 + κ / 2 * (coordF κ p).im ^ 2) / ‖coordF κ p‖ ^ 5) +
      μ * ((coordF κ p).re * (coordF κ p).im / ‖coordF κ p‖ ^ 3) := by
  have h0 : ‖coordF κ p‖ ≠ 0 := norm_ne_zero_iff.2 (coordF_ne hp)
  have hsq := sq_norm (coordF κ p)
  have hi : v.1.im = -(2 * (coordF κ p).im / ‖coordF κ p‖ ^ 2) := by
    rw [hv, div_eq_mul_inv, sub_im, ofReal_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, im_ofReal_mul, invIm]; ring
  have hr : v.1.re = 2 * (coordF κ p).re / ‖coordF κ p‖ ^ 2 - μ := by
    rw [hv, div_eq_mul_inv, sub_re, ofReal_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, re_ofReal_mul, invRe]; ring
  rw [itoGen, pf_sn hp, pss_sn hκ hp, hi, hr]
  generalize ‖coordF κ p‖ = r at *
  generalize (coordF κ p).re = x at *
  generalize (coordF κ p).im = y at *
  field_simp
  rw [show r ^ 2 = x ^ 2 + y ^ 2 from hsq]
  ring

/-- **The drift of the bounded function.** -/
theorem gen_G (h0 : 0 < κ) (h4 : κ < 4) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i) :
    itoGen (G κ ρL ρR) p (coordDensity ρL ρR aL aR (coordF κ p)) ≤
      -(min (4 - κ) (κ / 2) * ((coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4)) := by
  have e : G κ ρL ρR = fun q => (fun _ => base ρR) q + (fun q => sn κ q + an ρL ρR q) q := rfl
  have hc : itoGen (fun _ : Coord nL nR × ℝ => base ρR) p (coordDensity ρL ρR aL aR (coordF κ p)) = 0 := by
    rw [(gen_first contDiffAt_const (fun _ _ => rfl) _).1]
    exact partialFst_eq_of_hasDerivAt (differentiableAt_const _) (hasDerivAt_const _ _)
  rw [e, itoGen_add contDiffAt_const ((cd_sn hp).add (cd_an ρL ρR hp)), itoGen_add (cd_sn hp) (cd_an ρL ρR hp), hc,
    gen_an ρL ρR hp hQL hQR haL haR, gen_sn h0.le hp (μ := ∑ i, ρL i / (-aL i) + ∑ i, ρR i / (-aR i)) rfl]
  have hr : 0 < ‖coordF κ p‖ := norm_pos_iff.2 (coordF_ne hp)
  have hy : 0 < (coordF κ p).im := hp.1
  have hsq := sq_norm (coordF κ p)
  have hyr := Complex.im_le_norm (coordF κ p)
  have hxr := Complex.abs_re_le_norm (coordF κ p)
  set r := ‖coordF κ p‖
  set x := (coordF κ p).re
  set y := (coordF κ p).im
  set S := ∑ i, |ρL i| / |aL i| + ∑ i, |ρR i| / |aR i|
  set μ := ∑ i, ρL i / (-aL i) + ∑ i, ρR i / (-aR i)
  have hμ : |μ| ≤ S := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_) <;>
      exact Finset.sum_congr rfl fun i _ => by rw [abs_div, abs_neg]
  have h1 : μ * (x * y / r ^ 3) ≤ S * (y / r ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hμ ?_ (abs_nonneg _) ((abs_nonneg _).trans hμ)
    rw [abs_div, abs_mul, abs_of_pos hy, abs_of_pos (pow_pos hr 3), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hxr (by positivity : 0 ≤ y * r ^ 2)]
  have hm : 0 < min (4 - κ) (κ / 2) := lt_min (by linarith) (by linarith)
  have h2 : min (4 - κ) (κ / 2) * (y ^ 2 / r ^ 4) ≤ y * ((4 - κ) * x ^ 2 + κ / 2 * y ^ 2) / r ^ 5 := by
    have h3 : min (4 - κ) (κ / 2) * r ^ 2 ≤ (4 - κ) * x ^ 2 + κ / 2 * y ^ 2 := by
      rw [hsq, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    calc _ ≤ y * (min (4 - κ) (κ / 2) * r ^ 2) / r ^ 5 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have := mul_le_mul_of_nonneg_left hyr (by positivity : 0 ≤ min (4 - κ) (κ / 2) * y * r ^ 6)
          nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hy.le) (by positivity)
  linarith

/-- **The drift of the power of the conformal radius.** -/
theorem gen_E (a : ℝ) (hp : p ∈ obsRegion κ) {v : Coord nL nR} {μ : ℝ} (hv : v.1 = 2 / coordF κ p - (μ : ℂ)) (hL : v.2.2.2 = -(2 / coordF κ p ^ 2)) :
    itoGen (fun p : Coord nL nR × ℝ => Real.exp (-a * lcr κ p)) p v =
      Real.exp (-a * lcr κ p) * (a * (4 * ((coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4))) ∧
      partialSnd (fun p : Coord nL nR × ℝ => Real.exp (-a * lcr κ p)) p = 0 := by
  have him : ∀ q : Coord nL nR × ℝ, (coordF κ q).im = q.1.1.im := fun q => by simp [coordF]
  obtain ⟨h1, h2⟩ := gen_first (F := fun p : Coord nL nR × ℝ => Real.exp (-a * lcr κ p)) (cd_E a hp) (fun q y => by simp [lcr, him]) v
  refine ⟨h1.trans ?_, h2⟩
  refine partialFst_eq_of_hasDerivAt ((cd_E (n := 1) a hp).differentiableAt one_ne_zero) ?_
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_F κ p v)
  have hy : 0 < (coordF κ p).im := hp.1
  have hl := hi.log (by simp only [Function.comp_apply, line_at]; exact hy.ne')
  have hd : HasDerivAt (fun t : ℝ => (p.1.2.2.2 + t • v.2.2.2).re) (v.2.2.2).re 0 := by
    have h3 : HasDerivAt (fun t : ℝ => p.1.2.2.2 + t • v.2.2.2) v.2.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2.2.2).const_add p.1.2.2.2
    exact reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  have h3 := ((hl.sub hd).const_mul (-a)).exp
  refine h3.congr_deriv ?_
  have e0 : ∀ q : Coord nL nR, (p.1 + (0 : ℝ) • q, p.2) = p := fun q => by simp
  have h0 : ‖coordF κ p‖ ≠ 0 := norm_ne_zero_iff.2 (coordF_ne hp)
  have hi' : v.1.im = -(2 * (coordF κ p).im / ‖coordF κ p‖ ^ 2) := by
    rw [hv, div_eq_mul_inv, sub_im, ofReal_im, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, im_ofReal_mul, invIm]; ring
  have hL' : (v.2.2.2).re = -(2 * (((coordF κ p).re ^ 2 - (coordF κ p).im ^ 2) / ‖coordF κ p‖ ^ 4)) := by
    rw [hL, div_eq_mul_inv, ← inv_pow, neg_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, re_ofReal_mul, sq, mul_re, invIm, invRe]
    field_simp
  have key : v.1.im / (coordF κ p).im - (v.2.2.2).re = -(4 * ((coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4)) := by
    rw [hi', hL']
    have hsq := sq_norm (coordF κ p)
    field_simp
    rw [hsq]; ring
  have e1 : (p.1.2.2.2 + (0 : ℝ) • v.2.2.2).re = (p.1.2.2.2).re := by simp
  simp only [Pi.sub_apply, Function.comp_apply, imCLM_apply, line_at, e1]
  rw [key]
  simp only [lcr]; ring

/-- **The product has a nonpositive drift.** -/
theorem gen_F (h0 : 0 < κ) (h4 : κ < 4) {a : ℝ} (ha : 0 ≤ a) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (ha' : 4 * a * top ρL ρR ≤ min (4 - κ) (κ / 2))
    (hp : p ∈ obsRegion κ) {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hQL : ∀ i, p.1.2.1 i = coordF κ p - aL i) (hQR : ∀ i, p.1.2.2.1 i = coordF κ p - aR i) (haL : ∀ i, aL i < 0) (haR : ∀ i, 0 < aR i) :
    itoGen (F κ a ρL ρR) p (coordDensity ρL ρR aL aR (coordF κ p)) ≤ 0 := by
  have hE := gen_E (κ := κ) a hp (v := coordDensity ρL ρR aL aR (coordF κ p)) (μ := ∑ i, ρL i / (-aL i) + ∑ i, ρR i / (-aR i)) rfl rfl
  have hG := gen_G h0 h4 ρL ρR hp hQL hQR haL haR
  have hb := (G_mem ρL ρR hp).2
  unfold F
  rw [itoGen_mul (cd_E a hp) (cd_G ρL ρR hp), hE.1, hE.2]
  have hs : 0 ≤ (coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4 := by positivity
  set s := (coordF κ p).im ^ 2 / ‖coordF κ p‖ ^ 4
  have hx := Real.exp_pos (-a * lcr κ p)
  have h1 : G κ ρL ρR p * (a * (4 * s)) ≤ min (4 - κ) (κ / 2) * s := by
    calc _ ≤ top ρL ρR * (a * (4 * s)) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 4 * a * top ρL ρR * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' hs
  have := mul_nonneg hx.le (by linarith : 0 ≤ -(G κ ρL ρR p * (a * (4 * s)) + itoGen (G κ ρL ρR) p (coordDensity ρL ρR aL aR (coordF κ p))))
  nlinarith

end IGBlueprint.Lib.N78_Mot
