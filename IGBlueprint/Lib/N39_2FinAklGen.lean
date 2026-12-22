import IGBlueprint.Lib.ExtAlbertsKozdronLawlerGen

/-!
# A supersolution for the one-point estimate of radial `SLE₂`

State `(X, Y, L, t)` as in `ExtAlbertsKozdronLawlerGen`: `X + iY` the position of the mark seen from the driver, `L` the
logarithm of the relative conformal radius. With `D = cosh 2Y - cos 2X` and `r = sinh 2Y / √D` the function
`lyap ε = 8 ε^{3/4} e^{-3L/4} r³ + ε^{7/8} e^{-7L/8} (1 + 2 r² - 8 r³ + 40 sinh² 2Y)` has a nonpositive generator
(`lyap_gen`), is nonnegative as long as `log ε ≤ L` (`lyap_nonneg`), is at least one at `L = log ε` (`one_le_lyap`) and
is at most `C ε^{3/4}` at the start (`lyap_start`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N39_2Fin

open QuantumZipper QuantumZipper.FrozenMart
open IGBlueprint.Lib.ExtAlbertsKozdronLawler

/-! ### Linearity of the generator -/

section Lin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {e : E} {F G : E → ℝ} {x : E}

theorem dgen_add (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    dynkinGen b e (fun y => F y + G y) x = dynkinGen b e F x + dynkinGen b e G x := by
  unfold dynkinGen
  have h1 : fderiv ℝ (fun y => F y + G y) x = fderiv ℝ F x + fderiv ℝ G x :=
    fderiv_fun_add (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num))
  have h2 : iteratedFDeriv ℝ 2 (fun y => F y + G y) x = iteratedFDeriv ℝ 2 F x + iteratedFDeriv ℝ 2 G x :=
    iteratedFDeriv_add_apply hF hG
  rw [h1, h2]
  simp only [add_apply]
  ring

theorem dgen_mul (c : ℝ) (hF : ContDiffAt ℝ 2 F x) :
    dynkinGen b e (fun y => c * F y) x = c * dynkinGen b e F x := by
  unfold dynkinGen
  have h1 : fderiv ℝ (fun y => c * F y) x = c • fderiv ℝ F x :=
    fderiv_const_mul (hF.differentiableAt (by norm_num)) c
  have h2 : iteratedFDeriv ℝ 2 (fun y => c * F y) x = c • iteratedFDeriv ℝ 2 F x :=
    iteratedFDeriv_const_smul_apply (a := c) hF
  rw [h1, h2]
  simp only [smul_apply, smul_eq_mul]
  ring

end Lin

/-! ### The terms -/

/-- `e^{-aL} D^p (sinh 2Y)^n`. -/
def tm (a p : ℝ) (n : ℕ) : St → ℝ := tf (fun z => Real.exp (-a * z.1)) p n

theorem tm_apply (a p : ℝ) (n : ℕ) (x : St) :
    tm a p n x = Real.exp (-a * x.2.2.1) * Dt x ^ p * Real.sinh (2 * x.2.1) ^ n := rfl

theorem contDiffOn_tm (a p : ℝ) (n : ℕ) : ContDiffOn ℝ 3 (tm a p n) Off := by
  have h := contDiffOn_tf (h := fun z : ℝ × ℝ => Real.exp (-a * z.1)) (V := univ)
    (ContDiff.contDiffOn (by fun_prop)) p n
  rwa [inter_univ] at h

theorem contDiffAt_tm (a p : ℝ) (n : ℕ) {x : St} (hx : 0 < Dt x) : ContDiffAt ℝ 2 (tm a p n) x :=
  ((contDiffOn_tm a p n).contDiffAt (isOpen_Off.mem_nhds hx)).of_le (by norm_num)

theorem gen_tm {δ : ℝ} (hδ : 0 < δ) (a p : ℝ) (n : ℕ) {x : St} (h0 : -1 ≤ x.2.1) (h1 : x.2.1 ≤ 1)
    (hD : δ ≤ Dt x) :
    dynkinGen (drift δ) noise (tm a p n) x =
      Real.exp (-a * x.2.2.1) * (a * (Real.sinh (2 * x.2.1) / Dt x) ^ 2 + gm p n x) *
        (Dt x ^ p * Real.sinh (2 * x.2.1) ^ n) := by
  have h := gen_mono (h := fun z : ℝ × ℝ => Real.exp (-a * z.1)) (p := p) (n := n) hδ h0 h1 hD
    (by fun_prop) (h' := Real.exp (-a * x.2.2.1) * (a * (Real.sinh (2 * x.2.1) / Dt x) ^ 2)) (by
      have h2 : HasDerivAt (fun r : ℝ => -a * (x.2.2.1 + r * -(Real.sinh (2 * x.2.1) / Dt x) ^ 2))
          (-a * (1 * -(Real.sinh (2 * x.2.1) / Dt x) ^ 2)) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).const_mul _
      have h3 := h2.exp
      simp only [zero_mul, add_zero] at h3
      exact h3.congr_deriv (by ring))
  rw [show tm a p n = tf (fun z : ℝ × ℝ => Real.exp (-a * z.1)) p n from rfl, h]
  ring

/-! ### The supersolution -/

/-- The supersolution. -/
def lyap (ε : ℝ) (x : St) : ℝ :=
  8 * ε ^ (3 / 4 : ℝ) * tm (3 / 4) (-(3 / 2)) 3 x +
    (ε ^ (7 / 8 : ℝ) * tm (7 / 8) 0 0 x + (2 * ε ^ (7 / 8 : ℝ) * tm (7 / 8) (-1) 2 x +
      (-8 * ε ^ (7 / 8 : ℝ) * tm (7 / 8) (-(3 / 2)) 3 x + 40 * ε ^ (7 / 8 : ℝ) * tm (7 / 8) 0 2 x)))

theorem contDiffOn_lyap (ε : ℝ) : ContDiffOn ℝ 3 (lyap ε) Off := by
  have h := fun a p n => contDiffOn_tm a p n
  unfold lyap
  exact (contDiffOn_const.mul (h _ _ _)).add ((contDiffOn_const.mul (h _ _ _)).add
    ((contDiffOn_const.mul (h _ _ _)).add ((contDiffOn_const.mul (h _ _ _)).add (contDiffOn_const.mul (h _ _ _)))))

/-- The powers of `D` in terms of `u = D^{-1/2}`. -/
theorem pow_half {D : ℝ} (hD : 0 < D) : ∃ u : ℝ, 0 < u ∧ u ^ 2 * D = 1 ∧ D ^ (-1 : ℝ) = u ^ 2 ∧
    D ^ (-(3 / 2) : ℝ) = u ^ 3 := by
  have h2 : ∀ n : ℕ, (D ^ (-(1 / 2) : ℝ)) ^ n = D ^ (-(1 / 2) * n : ℝ) := fun n => by
    rw [Real.rpow_mul hD.le, Real.rpow_natCast]
  have h3 : D ^ (-1 : ℝ) = (D ^ (-(1 / 2) : ℝ)) ^ 2 := by rw [h2]; norm_num
  refine ⟨D ^ (-(1 / 2) : ℝ), Real.rpow_pos_of_pos hD _, ?_, h3, by rw [h2]; norm_num⟩
  rw [← h3, Real.rpow_neg_one, inv_mul_cancel₀ hD.ne']

/-- Bounds between `D`, `C = cosh 2Y` and `s = sinh 2Y`. -/
theorem sinh_sq_le (x : St) : Real.sinh (2 * x.2.1) ^ 2 ≤ 2 * Real.cosh (2 * x.2.1) * Dt x := by
  have h1 := Real.cosh_sq (2 * x.2.1)
  have h2 := Real.one_le_cosh (2 * x.2.1)
  have h3 := Real.cos_le_one (2 * x.1)
  have h4 : Real.cosh (2 * x.2.1) - 1 ≤ Dt x := by unfold Dt; linarith
  nlinarith

/-- The polynomial inequality behind `lyap_gen`. -/
theorem key_ineq {C D s u : ℝ} (hC : 1 ≤ C) (hu : 0 < u) (hD : u ^ 2 * D = 1) (hs : 0 ≤ s)
    (hsD : s ^ 2 ≤ 2 * C * D) :
    7 / 8 + 7 / 4 * (s * u) ^ 2 - 2 * C - (s * u) ^ 3 + 6 * (s * u) * D + 35 * s ^ 2 - 80 * C * D ≤ 0 := by
  have hD0 : 0 < D := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sq_nonneg u) (neg_nonneg.2 h)]
  set r := s * u with hr
  have hr0 : 0 ≤ r := mul_nonneg hs hu.le
  have h1 : r ^ 2 ≤ 2 * C := by
    have : r ^ 2 = u ^ 2 * s ^ 2 := by rw [hr]; ring
    rw [this]
    calc u ^ 2 * s ^ 2 ≤ u ^ 2 * (2 * C * D) := mul_le_mul_of_nonneg_left hsD (sq_nonneg u)
      _ = 2 * C * (u ^ 2 * D) := by ring
      _ = 2 * C := by rw [hD, mul_one]
  have h2 : r ≤ 3 / 2 * C := by nlinarith
  have h3 : 6 * r * D ≤ 9 * C * D := by nlinarith
  have h4 : 0 < C * D := by positivity
  have h5 : 7 / 8 + 7 / 4 * r ^ 2 - 2 * C - r ^ 3 ≤ 0 := by
    nlinarith [mul_nonneg hr0 (sq_nonneg (r - 7 / 6)), sq_nonneg (r - 7 / 6)]
  nlinarith

/-- **The generator of the supersolution is nonpositive.** -/
theorem lyap_gen {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {x : St} (h0 : 0 ≤ x.2.1) (h1 : x.2.1 ≤ 1)
    (hD : δ ≤ Dt x) : dynkinGen (drift δ) noise (lyap ε) x ≤ 0 := by
  have hDp : 0 < Dt x := hδ.trans_le hD
  have hc := fun a p n => contDiffAt_tm a p n hDp
  have hm := fun (c a p : ℝ) (n : ℕ) => (contDiffAt_const (c := c)).mul (hc a p n)
  have hg := fun a p n => gen_tm hδ a p n (by linarith : -1 ≤ x.2.1) h1 hD
  unfold lyap
  rw [dgen_add (hm _ _ _ _) ((hm _ _ _ _).add ((hm _ _ _ _).add ((hm _ _ _ _).add (hm _ _ _ _)))),
    dgen_add (hm _ _ _ _) ((hm _ _ _ _).add ((hm _ _ _ _).add (hm _ _ _ _))),
    dgen_add (hm _ _ _ _) ((hm _ _ _ _).add (hm _ _ _ _)), dgen_add (hm _ _ _ _) (hm _ _ _ _),
    dgen_mul _ (hc _ _ _), dgen_mul _ (hc _ _ _), dgen_mul _ (hc _ _ _), dgen_mul _ (hc _ _ _), dgen_mul _ (hc _ _ _),
    hg, hg, hg, hg, hg]
  obtain ⟨u, hu, huD, e1, e2⟩ := pow_half hDp
  have hs0 : 0 ≤ Real.sinh (2 * x.2.1) := Real.sinh_nonneg_iff.2 (by linarith)
  have hk := key_ineq (Real.one_le_cosh (2 * x.2.1)) hu huD hs0 (sinh_sq_le x)
  have hcs := Real.cosh_sq (2 * x.2.1)
  have hsc := Real.sin_sq_add_cos_sq (2 * x.1)
  have hDe : Real.cos (2 * x.1) = Real.cosh (2 * x.2.1) - Dt x := by unfold Dt; ring
  have hDu : Dt x = (u ^ 2)⁻¹ := by field_simp; linarith
  rw [e1, e2, Real.rpow_zero]
  simp only [gm]
  set s := Real.sinh (2 * x.2.1)
  set C := Real.cosh (2 * x.2.1)
  set D := Dt x
  set c := Real.cos (2 * x.1)
  set S := Real.sin (2 * x.1)
  have hS : S ^ 2 = 1 - (C - D) ^ 2 := by rw [← hDe]; linarith
  have hC2 : C ^ 2 = s ^ 2 + 1 := hcs
  -- the multipliers
  have hi : ∀ z : ℝ, z / D = z * u ^ 2 := fun z => by rw [hDu, div_inv_eq_mul]
  have g3 : ((-(3 / 2) : ℝ) ^ 2 * S ^ 2 - -(3 / 2) * s ^ 2) / D ^ 2 + (-(3 / 2) * c - ((3 : ℕ) : ℝ) * C) / D =
      -(3 / 4) - 3 / 4 * (s / D) ^ 2 := by
    rw [hS, hDe]
    have hDn : D ≠ 0 := hDp.ne'
    push_cast
    field_simp
    linear_combination (-12 : ℝ) * hC2
  have g2 : ((-1 : ℝ) ^ 2 * S ^ 2 - -1 * s ^ 2) / D ^ 2 + (-1 * c - ((2 : ℕ) : ℝ) * C) / D = -(C / D) := by
    rw [hS, hDe]
    have hDn : D ≠ 0 := hDp.ne'
    push_cast
    field_simp
    linear_combination (-1 : ℝ) * hC2
  rw [g3, g2]
  have p1 : 0 < ε ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have p2 : 0 < ε ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  have p3 := Real.exp_pos (-(3 / 4) * x.2.2.1)
  have p4 := Real.exp_pos (-(7 / 8) * x.2.2.1)
  set a1 := ε ^ (3 / 4 : ℝ)
  set a2 := ε ^ (7 / 8 : ℝ)
  set b1 := Real.exp (-(3 / 4) * x.2.2.1)
  set b2 := Real.exp (-(7 / 8) * x.2.2.1)
  have t1 : 0 ≤ a1 * b1 * (u ^ 3 * s ^ 3) := by positivity
  have t2 : a2 * b2 * (s ^ 2 * u ^ 4) *
      (7 / 8 + 7 / 4 * (s * u) ^ 2 - 2 * C - (s * u) ^ 3 + 6 * (s * u) * D + 35 * s ^ 2 - 80 * C * D) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hk
  have hDu1 : D = D * (u ^ 2 * D) := by rw [huD, mul_one]
  have t3 : a2 * b2 * (s ^ 2 * u ^ 4) *
      (7 / 8 + 7 / 4 * (s * u) ^ 2 - 2 * C - (s * u) ^ 3 + 6 * (s * u) * D + 35 * s ^ 2 - 80 * C * D) =
      a2 * b2 * (7 / 8 * (s ^ 2 * u ^ 4) + 2 * (7 / 8 * (s ^ 2 * u ^ 4) - C * u ^ 2) * (u ^ 2 * s ^ 2) -
        8 * (1 / 8 * (s ^ 2 * u ^ 4) - 3 / 4) * (u ^ 3 * s ^ 3) +
        40 * (7 / 8 * (s ^ 2 * u ^ 4) - 2 * C * u ^ 2) * s ^ 2) := by
    linear_combination (a2 * b2 * (s ^ 2 * u ^ 2) * (6 * s * u - 80 * C)) * huD
  rw [t3] at t2
  have e3 : (0 : ℝ) ^ 2 * S ^ 2 - 0 * s ^ 2 = 0 := by ring
  rw [e3, zero_div]
  simp only [hi]
  push_cast
  refine le_trans (le_of_eq ?_) (add_nonpos (neg_nonpos.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) t1)) t2)
  ring

/-! ### The values of the supersolution -/

theorem tm_nonneg (a p : ℝ) (n : ℕ) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) : 0 ≤ tm a p n x := by
  rw [tm_apply]
  have h1 : 0 ≤ Real.sinh (2 * x.2.1) := Real.sinh_nonneg_iff.2 (by linarith)
  have h2 := Real.rpow_pos_of_pos hD p
  positivity

/-- `ε^{7/8} e^{-7L/8} ≤ ε^{3/4} e^{-3L/4}` for `log ε ≤ L`. -/
theorem weight_le {ε L : ℝ} (hε : 0 < ε) (hL : Real.log ε ≤ L) :
    ε ^ (7 / 8 : ℝ) * Real.exp (-(7 / 8) * L) ≤ ε ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4) * L) := by
  rw [Real.rpow_def_of_pos hε, Real.rpow_def_of_pos hε, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem weight_eq {ε : ℝ} (hε : 0 < ε) (a : ℝ) : ε ^ a * Real.exp (-a * Real.log ε) = 1 := by
  rw [Real.rpow_def_of_pos hε, ← Real.exp_add, ← Real.exp_zero]
  congr 1; ring

/-- The supersolution is at least `ε^{7/8} e^{-7L/8}`. -/
theorem le_lyap {ε : ℝ} (hε : 0 < ε) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (hL : Real.log ε ≤ x.2.2.1) :
    ε ^ (7 / 8 : ℝ) * Real.exp (-(7 / 8) * x.2.2.1) ≤ lyap ε x := by
  have h1 := weight_le hε hL
  have h2 : 0 ≤ Dt x ^ (-(3 / 2) : ℝ) * Real.sinh (2 * x.2.1) ^ 3 := by
    have := tm_nonneg 0 (-(3 / 2)) 3 hD h0
    rwa [tm_apply, neg_zero, zero_mul, Real.exp_zero, one_mul] at this
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have p2 : 0 < ε ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
  have h4 := mul_nonneg p2.le (tm_nonneg (7 / 8) (-1) 2 hD h0)
  have h5 := mul_nonneg p2.le (tm_nonneg (7 / 8) 0 2 hD h0)
  have h6 : tm (7 / 8) 0 0 x = Real.exp (-(7 / 8) * x.2.2.1) := by
    rw [tm_apply, Real.rpow_zero, pow_zero, mul_one, mul_one]
  unfold lyap
  rw [h6, tm_apply (3 / 4), tm_apply (7 / 8) (-(3 / 2))]
  linarith

theorem lyap_nonneg {ε : ℝ} (hε : 0 < ε) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (hL : Real.log ε ≤ x.2.2.1) :
    0 ≤ lyap ε x :=
  le_trans (by have := Real.rpow_pos_of_pos hε (7 / 8); positivity) (le_lyap hε hD h0 hL)

theorem one_le_lyap {ε : ℝ} (hε : 0 < ε) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (hL : x.2.2.1 = Real.log ε) :
    1 ≤ lyap ε x := by
  have h := le_lyap hε hD h0 hL.ge
  rwa [hL, weight_eq hε] at h

/-- The constant of the estimate. -/
def cAkl : ℝ := 100 * Real.cosh 2 ^ 3

theorem cAkl_pos : 0 < cAkl := by unfold cAkl; have := Real.cosh_pos 2; positivity

/-- **The upper bound**, from `r = sinh 2Y / √D ≤ 2 cosh 2` for `0 ≤ Y ≤ 1`. -/
theorem lyap_le {ε : ℝ} (hε : 0 < ε) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (h1 : x.2.1 ≤ 1)
    (hL : Real.log ε ≤ x.2.2.1) :
    lyap ε x ≤ cAkl * (ε ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4) * x.2.2.1)) := by
  obtain ⟨u, hu, huD, e1, e2⟩ := pow_half hD
  have hsD := sinh_sq_le x
  have hs0 : 0 ≤ Real.sinh (2 * x.2.1) := Real.sinh_nonneg_iff.2 (by linarith)
  have hC1 := Real.one_le_cosh (2 * x.2.1)
  have hC2 : Real.cosh (2 * x.2.1) ≤ Real.cosh 2 := cosh_le_two ⟨by linarith, by linarith⟩
  have hsC := (le_abs_self _).trans (abs_sinh_le_cosh (2 * x.2.1))
  have h2 := weight_le hε hL
  have p2 : 0 < ε ^ (7 / 8 : ℝ) * Real.exp (-(7 / 8) * x.2.2.1) :=
    mul_pos (Real.rpow_pos_of_pos hε _) (Real.exp_pos _)
  unfold lyap cAkl
  simp only [tm_apply, e1, e2, Real.rpow_zero, pow_zero, mul_one]
  set s := Real.sinh (2 * x.2.1)
  set C := Real.cosh (2 * x.2.1)
  set K := Real.cosh 2
  set a := ε ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4) * x.2.2.1) with ha
  set d := ε ^ (7 / 8 : ℝ) * Real.exp (-(7 / 8) * x.2.2.1) with hd
  have hK : 1 ≤ K := hC1.trans hC2
  have hr0 : 0 ≤ u * s := mul_nonneg hu.le hs0
  have hr2 : (u * s) ^ 2 ≤ 2 * K := by
    calc (u * s) ^ 2 = u ^ 2 * s ^ 2 := by ring
      _ ≤ u ^ 2 * (2 * C * Dt x) := mul_le_mul_of_nonneg_left hsD (sq_nonneg u)
      _ = 2 * C * (u ^ 2 * Dt x) := by ring
      _ ≤ 2 * K := by rw [huD, mul_one]; linarith
  have hr : u * s ≤ 2 * K := by nlinarith
  have hr3 : u ^ 3 * s ^ 3 ≤ 4 * K ^ 2 := by
    calc u ^ 3 * s ^ 3 = (u * s) ^ 2 * (u * s) := by ring
      _ ≤ (2 * K) * (2 * K) := mul_le_mul hr2 hr hr0 (by linarith)
      _ = 4 * K ^ 2 := by ring
  have hs2 : s ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hs0 (hsC.trans hC2) 2
  have hr3' : 0 ≤ u ^ 3 * s ^ 3 := by positivity
  have k1 : K ≤ K ^ 3 := by nlinarith [sq_nonneg K, mul_nonneg (sub_nonneg.2 hK) (sq_nonneg K)]
  have k2 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have h3 : 1 + 2 * (u ^ 2 * s ^ 2) + 40 * s ^ 2 ≤ 45 * K ^ 3 := by
    have : u ^ 2 * s ^ 2 = (u * s) ^ 2 := by ring
    rw [this]; linarith
  have h4 : d * (1 + 2 * (u ^ 2 * s ^ 2) + 40 * s ^ 2) ≤ a * (45 * K ^ 3) :=
    mul_le_mul h2 h3 (by positivity) (p2.le.trans h2)
  have h5 : a * (8 * (u ^ 3 * s ^ 3)) ≤ a * (32 * K ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (p2.le.trans h2)
  have h6 : 0 ≤ d * (u ^ 3 * s ^ 3) := mul_nonneg p2.le hr3'
  have h7 : 0 ≤ a * K ^ 3 := by have := p2.le.trans h2; positivity
  refine le_trans (le_of_eq (b := a * (8 * (u ^ 3 * s ^ 3)) + d * (1 + 2 * (u ^ 2 * s ^ 2) + 40 * s ^ 2) -
    8 * (d * (u ^ 3 * s ^ 3))) (by rw [ha, hd]; ring)) ?_
  linarith

theorem lyap_start {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (h1 : x.2.1 ≤ 1)
    (hL : x.2.2.1 = 0) : lyap ε x ≤ cAkl * ε ^ (3 / 4 : ℝ) := by
  have h := lyap_le hε hD h0 h1 (by rw [hL]; exact Real.log_nonpos hε.le hε1)
  rwa [hL, mul_zero, Real.exp_zero, mul_one] at h

theorem lyap_bdd {ε : ℝ} (hε : 0 < ε) {x : St} (hD : 0 < Dt x) (h0 : 0 ≤ x.2.1) (h1 : x.2.1 ≤ 1)
    (hL : Real.log ε ≤ x.2.2.1) : |lyap ε x| ≤ cAkl := by
  rw [abs_of_nonneg (lyap_nonneg hε hD h0 hL)]
  refine (lyap_le hε hD h0 h1 hL).trans ?_
  have h2 : ε ^ (3 / 4 : ℝ) * Real.exp (-(3 / 4) * x.2.2.1) ≤ 1 := by
    rw [← weight_eq hε (3 / 4)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_pos_of_pos hε _).le
  exact (mul_le_mul_of_nonneg_left h2 cAkl_pos.le).trans_eq (mul_one _)

theorem measurable_lyap (ε : ℝ) : Measurable (lyap ε) := by
  unfold lyap tm tf Dt
  fun_prop

end IGBlueprint.Lib.N39_2Fin
