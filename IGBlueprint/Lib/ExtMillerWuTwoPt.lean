import IGBlueprint.Lib.ExtMillerWuDyn

/-!
# Miller–Wu, interior dimension: the one- and two-point martingales of the reverse flow

With `Z, Z'` the centred reverse flows from two points of `ℍ` and `L, L'` the logarithms of the
moduli of their derivatives, `twoF = e^{a(L+L')} (Y Y')^{-g} (|Z||Z'|)^{2r} (|Z'-Z||Z'-Z̄|)^{-2g}`,
`g = κ r²/2`, has vanishing generator.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart
open IGBlueprint.Lib.ExtBeffara
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- **The generator of an exponential**, from derivatives along lines. -/
theorem dynkinGen_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {e x : E}
    {ℓ : E → ℝ} (hℓ : ContDiffAt ℝ 3 ℓ x) {β γ' : ℝ} {γ : ℝ → ℝ}
    (h1 : HasDerivAt (fun s : ℝ => ℓ (x + s • b x)) β 0)
    (h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ℓ (x + s • e)) (γ s) s) (h3 : HasDerivAt γ γ' 0) :
    dynkinGen b e (fun y => Real.exp (ℓ y)) x =
      Real.exp (ℓ x) * (β + 1 / 2 * (γ' + γ 0 ^ 2)) := by
  have hF : ContDiffAt ℝ 3 (fun y => Real.exp (ℓ y)) x :=
    Real.contDiff_exp.contDiffAt.comp x hℓ
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hF.differentiableAt (by norm_num)),
    iteratedFDeriv_two_eq_deriv_deriv_line (hF.of_le (by norm_num))]
  have e1 : deriv (fun s : ℝ => Real.exp (ℓ (x + s • b x))) 0 = Real.exp (ℓ x) * β := by
    have := h1.exp
    simpa using this.deriv
  have e2 : deriv (fun s : ℝ => Real.exp (ℓ (x + s • e))) = fun s =>
      Real.exp (ℓ (x + s • e)) * γ s := funext fun s => (h2 s).exp.deriv
  have e3 : deriv (fun s : ℝ => Real.exp (ℓ (x + s • e)) * γ s) 0 =
      Real.exp (ℓ x) * (γ' + γ 0 ^ 2) := by
    have := (h2 0).exp.mul h3
    have h4 := this.deriv
    simp only [zero_smul, add_zero] at h4
    rw [show (fun s : ℝ => Real.exp (ℓ (x + s • e)) * γ s) =
      (fun s : ℝ => Real.exp (ℓ (x + s • e))) * γ from rfl, h4]
    ring
  rw [e1, e2, e3]
  ring

/-- Derivative of `log (X² + Y²)` along a line. -/
theorem hasDerivAt_logN {X Y a b : ℝ} (s : ℝ) (hN : (X + s * a) ^ 2 + (Y + s * b) ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log ((X + s * a) ^ 2 + (Y + s * b) ^ 2))
      ((2 * (X + s * a) * a + 2 * (Y + s * b) * b) / ((X + s * a) ^ 2 + (Y + s * b) ^ 2)) s := by
  have h1 := (((hasDerivAt_id' s).mul_const a).const_add X).fun_pow 2
  have h2 := (((hasDerivAt_id' s).mul_const b).const_add Y).fun_pow 2
  have := (h1.fun_add h2).log hN
  refine this.congr_deriv ?_
  simp only [one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]

/-- Second derivative of `log (X² + Y²)` in the horizontal direction. -/
theorem hasDerivAt_logN' {X Y a : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun s : ℝ => 2 * (X + s * a) * a / ((X + s * a) ^ 2 + Y ^ 2))
      (2 * a ^ 2 * (Y ^ 2 - X ^ 2) / (X ^ 2 + Y ^ 2) ^ 2) 0 := by
  have hN : (X + 0 * a) ^ 2 + Y ^ 2 ≠ 0 := by positivity
  have h0 := ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add X
  have h1 := (h0.const_mul 2).mul_const a
  have h2 := (h0.fun_pow 2).add_const (Y ^ 2)
  refine (h1.fun_div h2 hN).congr_deriv ?_
  simp only [zero_mul, add_zero, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  congr 1
  ring

/-- The state of two points of the reverse flow. -/
abbrev St : Type := (ℂ × ℝ) × (ℂ × ℝ)

/-- The drift of two points. -/
def twoDrift (y₀ : ℝ) (p : St) : St := (rsDrift y₀ p.1, rsDrift y₀ p.2)

/-- The noise direction of two points. -/
def twoNoise (κ : ℝ) : St := (rsNoise κ, rsNoise κ)

/-- The logarithm of the two-point function; `g = κ r²/2`. -/
def twoL (κ r : ℝ) (p : St) : ℝ :=
  rsLam κ r * (p.1.2 + p.2.2) - κ * r ^ 2 / 2 * (Real.log p.1.1.im + Real.log p.2.1.im) +
    r * (Real.log (p.1.1.re ^ 2 + p.1.1.im ^ 2) + Real.log (p.2.1.re ^ 2 + p.2.1.im ^ 2)) -
    κ * r ^ 2 / 2 * (Real.log ((p.2.1.re - p.1.1.re) ^ 2 + (p.2.1.im - p.1.1.im) ^ 2) +
      Real.log ((p.2.1.re - p.1.1.re) ^ 2 + (p.2.1.im + p.1.1.im) ^ 2))

/-- The two-point function. -/
def twoF (κ r : ℝ) (p : St) : ℝ := Real.exp (twoL κ r p)

/-- The domain of the two-point function. -/
def twoDom : Set St := {p | 0 < p.1.1.im ∧ 0 < p.2.1.im ∧ p.1.1 ≠ p.2.1}

theorem isOpen_twoDom : IsOpen twoDom :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_fst))).inter
    ((isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).inter
      (isOpen_ne_fun (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)))

theorem dist_pos_of_mem {p : St} (h : p.1.1 ≠ p.2.1) :
    0 < (p.2.1.re - p.1.1.re) ^ 2 + (p.2.1.im - p.1.1.im) ^ 2 := by
  by_contra hn
  have h1 : (p.2.1.re - p.1.1.re) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p.2.1.re - p.1.1.re), sq_nonneg (p.2.1.im - p.1.1.im)]
  have h2 : (p.2.1.im - p.1.1.im) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p.2.1.re - p.1.1.re), sq_nonneg (p.2.1.im - p.1.1.im)]
  exact h (Complex.ext (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h1])
    (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 h2]))

theorem contDiffOn_twoL (κ r : ℝ) : ContDiffOn ℝ 3 (twoL κ r) twoDom := by
  have re1 : ContDiff ℝ 3 fun p : St => p.1.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have im1 : ContDiff ℝ 3 fun p : St => p.1.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have re2 : ContDiff ℝ 3 fun p : St => p.2.1.re :=
    Complex.reCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have im2 : ContDiff ℝ 3 fun p : St => p.2.1.im :=
    Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  have l1 : ContDiff ℝ 3 fun p : St => p.1.2 := contDiff_snd.comp contDiff_fst
  have l2 : ContDiff ℝ 3 fun p : St => p.2.2 := contDiff_snd.comp contDiff_snd
  unfold twoL
  refine (((contDiffOn_const.mul (l1.add l2).contDiffOn).sub (contDiffOn_const.mul
    ((im1.contDiffOn.log fun p hp => hp.1.ne').add (im2.contDiffOn.log fun p hp => hp.2.1.ne')))).add
    (contDiffOn_const.mul ((((re1.pow 2).add (im1.pow 2)).contDiffOn.log fun p hp => ?_).add
      (((re2.pow 2).add (im2.pow 2)).contDiffOn.log fun p hp => ?_)))).sub
    (contDiffOn_const.mul (((((re2.sub re1).pow 2).add ((im2.sub im1).pow 2)).contDiffOn.log
      fun p hp => (dist_pos_of_mem hp.2.2).ne').add
      ((((re2.sub re1).pow 2).add ((im2.add im1).pow 2)).contDiffOn.log fun p hp => ?_)))
  · have := hp.1; positivity
  · have := hp.2.1; positivity
  · have := hp.1; have := hp.2.1; positivity

theorem contDiffOn_twoF (κ r : ℝ) : ContDiffOn ℝ 3 (twoF κ r) twoDom :=
  Real.contDiff_exp.comp_contDiffOn (contDiffOn_twoL κ r)

/-- The algebra behind the two-point martingale. -/
theorem two_alg {κ r X Y U V : ℝ} (hY : 0 < Y) (hV : 0 < V)
    (hD : 0 < (U - X) ^ 2 + (V - Y) ^ 2) :
    (-(κ * r ^ 2 / 2) * ((2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
        2 * (V - Y) * (2 * V / (U ^ 2 + V ^ 2) - 2 * Y / (X ^ 2 + Y ^ 2))) /
          ((U - X) ^ 2 + (V - Y) ^ 2) +
      (2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
        2 * (V + Y) * (2 * V / (U ^ 2 + V ^ 2) + 2 * Y / (X ^ 2 + Y ^ 2))) /
          ((U - X) ^ 2 + (V + Y) ^ 2))) =
      -(4 * κ * r ^ 2) * (X / (X ^ 2 + Y ^ 2)) * (U / (U ^ 2 + V ^ 2)) := by
  have h1 : 0 < X ^ 2 + Y ^ 2 := by positivity
  have h2 : 0 < U ^ 2 + V ^ 2 := by positivity
  have h3 : 0 < (U - X) ^ 2 + (V + Y) ^ 2 := by positivity
  have e1 : 2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
      2 * (V - Y) * (2 * V / (U ^ 2 + V ^ 2) - 2 * Y / (X ^ 2 + Y ^ 2)) =
      ((U - X) ^ 2 + (V - Y) ^ 2) * (4 * (X * U - Y * V) / ((X ^ 2 + Y ^ 2) * (U ^ 2 + V ^ 2))) := by
    field_simp; ring
  have e2 : 2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
      2 * (V + Y) * (2 * V / (U ^ 2 + V ^ 2) + 2 * Y / (X ^ 2 + Y ^ 2)) =
      ((U - X) ^ 2 + (V + Y) ^ 2) * (4 * (X * U + Y * V) / ((X ^ 2 + Y ^ 2) * (U ^ 2 + V ^ 2))) := by
    field_simp; ring
  rw [e1, e2, mul_div_cancel_left₀ _ hD.ne', mul_div_cancel_left₀ _ h3.ne']
  field_simp; ring

/-- The one-point part of the generator. -/
theorem one_alg {κ r X Y : ℝ} (hY : 0 < Y) :
    rsLam κ r * (2 * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2) -
      κ * r ^ 2 / 2 * ((2 * Y / (X ^ 2 + Y ^ 2)) / Y) +
      r * ((2 * X * (-(2 * X) / (X ^ 2 + Y ^ 2)) + 2 * Y * (2 * Y / (X ^ 2 + Y ^ 2))) /
        (X ^ 2 + Y ^ 2)) +
      1 / 2 * (r * (2 * κ * (Y ^ 2 - X ^ 2) / (X ^ 2 + Y ^ 2) ^ 2) +
        4 * r ^ 2 * κ * X ^ 2 / (X ^ 2 + Y ^ 2) ^ 2) = 0 := by
  have h1 : 0 < X ^ 2 + Y ^ 2 := by positivity
  simp only [rsLam]
  field_simp
  ring

/-- **The two-point function has vanishing generator.** -/
theorem dynkinGen_twoF {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) {y₀ : ℝ} {p : St} (hp : p ∈ twoDom)
    (h1 : y₀ ≤ p.1.1.im) (h2 : y₀ ≤ p.2.1.im) :
    dynkinGen (twoDrift y₀) (twoNoise κ) (twoF κ r) p = 0 := by
  obtain ⟨⟨Z, L⟩, ⟨W, L'⟩⟩ := p
  obtain ⟨hY, hV, hne⟩ := hp
  simp only at hY hV hne h1 h2
  have hD : 0 < (W.re - Z.re) ^ 2 + (W.im - Z.im) ^ 2 := dist_pos_of_mem (p := ((Z, L), (W, L'))) hne
  set X := Z.re with hX
  set Y := Z.im with hYd
  set U := W.re with hU
  set V := W.im with hVd
  set c := -√κ with hc
  have hc2 : c ^ 2 = κ := by rw [hc, neg_sq, Real.sq_sqrt hκ]
  set γ : ℝ → ℝ := fun s => r * (2 * (X + s * c) * c / ((X + s * c) ^ 2 + Y ^ 2) +
    2 * (U + s * c) * c / ((U + s * c) ^ 2 + V ^ 2)) with hγ
  have hdr : twoDrift y₀ ((Z, L), (W, L')) = ((-(2 / Z), (2 / Z ^ 2).re), (-(2 / W), (2 / W ^ 2).re)) := by
    simp only [twoDrift, rsDrift, proj_of_le h1, proj_of_le h2]
  have hN1 : 0 < X ^ 2 + Y ^ 2 := by positivity
  have hN2 : 0 < U ^ 2 + V ^ 2 := by positivity
  have hD2 : 0 < (U - X) ^ 2 + (V + Y) ^ 2 := by positivity
  have hlin := (dynkinGen_exp (b := twoDrift y₀) (e := twoNoise κ) (x := ((Z, L), (W, L')))
    ((contDiffOn_twoL κ r).contDiffAt (isOpen_twoDom.mem_nhds ⟨hY, hV, hne⟩))
    (β := rsLam κ r * (2 * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2 +
        2 * (U ^ 2 - V ^ 2) / (U ^ 2 + V ^ 2) ^ 2) -
      κ * r ^ 2 / 2 * ((2 * Y / (X ^ 2 + Y ^ 2)) / Y + (2 * V / (U ^ 2 + V ^ 2)) / V) +
      r * ((2 * X * (-(2 * X) / (X ^ 2 + Y ^ 2)) + 2 * Y * (2 * Y / (X ^ 2 + Y ^ 2))) /
        (X ^ 2 + Y ^ 2) + (2 * U * (-(2 * U) / (U ^ 2 + V ^ 2)) + 2 * V * (2 * V / (U ^ 2 + V ^ 2))) /
        (U ^ 2 + V ^ 2)) -
      κ * r ^ 2 / 2 * ((2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
        2 * (V - Y) * (2 * V / (U ^ 2 + V ^ 2) - 2 * Y / (X ^ 2 + Y ^ 2))) /
          ((U - X) ^ 2 + (V - Y) ^ 2) +
      (2 * (U - X) * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2)) +
        2 * (V + Y) * (2 * V / (U ^ 2 + V ^ 2) + 2 * Y / (X ^ 2 + Y ^ 2))) /
          ((U - X) ^ 2 + (V + Y) ^ 2)))
    (γ := γ) (γ' := r * (2 * c ^ 2 * (Y ^ 2 - X ^ 2) / (X ^ 2 + Y ^ 2) ^ 2 +
      2 * c ^ 2 * (V ^ 2 - U ^ 2) / (U ^ 2 + V ^ 2) ^ 2)) ?_ ?_ ?_)
  · have e : (fun p : St => Real.exp (twoL κ r p)) = twoF κ r := rfl
    rw [e] at hlin
    rw [hlin]
    refine mul_eq_zero_of_right _ ?_
    have a1 := two_alg (κ := κ) (r := r) hY hV hD
    have a2 := one_alg (κ := κ) (r := r) (X := X) hY
    have a3 := one_alg (κ := κ) (r := r) (X := U) hV
    have a4 : γ 0 ^ 2 = 4 * r ^ 2 * κ * X ^ 2 / (X ^ 2 + Y ^ 2) ^ 2 +
        4 * r ^ 2 * κ * U ^ 2 / (U ^ 2 + V ^ 2) ^ 2 +
        2 * (4 * κ * r ^ 2) * (X / (X ^ 2 + Y ^ 2)) * (U / (U ^ 2 + V ^ 2)) := by
      simp only [hγ, zero_mul, add_zero]
      rw [← hc2]
      field_simp
      ring
    rw [a4, hc2]
    linear_combination a1 + a2 + a3
  · rw [hdr]
    have eL : ∀ s : ℝ, twoL κ r (((Z, L), (W, L')) + s • ((-(2 / Z), (2 / Z ^ 2).re),
        (-(2 / W), (2 / W ^ 2).re))) =
      rsLam κ r * ((L + s * (2 * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2)) +
          (L' + s * (2 * (U ^ 2 - V ^ 2) / (U ^ 2 + V ^ 2) ^ 2))) -
        κ * r ^ 2 / 2 * (Real.log (Y + s * (2 * Y / (X ^ 2 + Y ^ 2))) +
          Real.log (V + s * (2 * V / (U ^ 2 + V ^ 2)))) +
        r * (Real.log ((X + s * (-(2 * X) / (X ^ 2 + Y ^ 2))) ^ 2 +
            (Y + s * (2 * Y / (X ^ 2 + Y ^ 2))) ^ 2) +
          Real.log ((U + s * (-(2 * U) / (U ^ 2 + V ^ 2))) ^ 2 +
            (V + s * (2 * V / (U ^ 2 + V ^ 2))) ^ 2)) -
        κ * r ^ 2 / 2 * (Real.log ((U - X + s * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2))) ^ 2 +
            (V - Y + s * (2 * V / (U ^ 2 + V ^ 2) - 2 * Y / (X ^ 2 + Y ^ 2))) ^ 2) +
          Real.log ((U - X + s * (-(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2))) ^ 2 +
            (V + Y + s * (2 * V / (U ^ 2 + V ^ 2) + 2 * Y / (X ^ 2 + Y ^ 2))) ^ 2)) := by
      intro s
      have i1 : (-(2 / Z)).re = -(2 * X) / (X ^ 2 + Y ^ 2) := by rw [Complex.neg_re, re_two_div]; ring
      have i2 : (-(2 / Z)).im = 2 * Y / (X ^ 2 + Y ^ 2) := by rw [Complex.neg_im, im_two_div]; ring
      have i3 : (-(2 / W)).re = -(2 * U) / (U ^ 2 + V ^ 2) := by rw [Complex.neg_re, re_two_div]; ring
      have i4 : (-(2 / W)).im = 2 * V / (U ^ 2 + V ^ 2) := by rw [Complex.neg_im, im_two_div]; ring
      simp only [twoL, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
        Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, i1, i2, i3, i4, re_two_div_sq,
        ← hX, ← hYd, ← hU, ← hVd]
      congr 1
      congr 2 <;> congr 1 <;> ring
    simp only [eL]
    have l1 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (X ^ 2 - Y ^ 2) / (X ^ 2 + Y ^ 2) ^ 2)).const_add
      L).fun_add (((hasDerivAt_id' (0 : ℝ)).mul_const
        (2 * (U ^ 2 - V ^ 2) / (U ^ 2 + V ^ 2) ^ 2)).const_add L')).const_mul (rsLam κ r)
    have l2 := (((((hasDerivAt_id' (0 : ℝ)).mul_const (2 * Y / (X ^ 2 + Y ^ 2))).const_add Y).log
      (by simpa using hY.ne')).fun_add ((((hasDerivAt_id' (0 : ℝ)).mul_const
        (2 * V / (U ^ 2 + V ^ 2))).const_add V).log (by simpa using hV.ne'))).const_mul (κ * r ^ 2 / 2)
    have l3 := ((hasDerivAt_logN (X := X) (Y := Y) (a := -(2 * X) / (X ^ 2 + Y ^ 2))
      (b := 2 * Y / (X ^ 2 + Y ^ 2)) 0 (by simpa using hN1.ne')).fun_add
      (hasDerivAt_logN (X := U) (Y := V) (a := -(2 * U) / (U ^ 2 + V ^ 2))
      (b := 2 * V / (U ^ 2 + V ^ 2)) 0 (by simpa using hN2.ne'))).const_mul r
    have l4 := ((hasDerivAt_logN (X := U - X) (Y := V - Y)
      (a := -(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2))
      (b := 2 * V / (U ^ 2 + V ^ 2) - 2 * Y / (X ^ 2 + Y ^ 2)) 0 (by simpa using hD.ne')).fun_add
      (hasDerivAt_logN (X := U - X) (Y := V + Y)
      (a := -(2 * U) / (U ^ 2 + V ^ 2) + 2 * X / (X ^ 2 + Y ^ 2))
      (b := 2 * V / (U ^ 2 + V ^ 2) + 2 * Y / (X ^ 2 + Y ^ 2)) 0
        (by simpa using hD2.ne'))).const_mul (κ * r ^ 2 / 2)
    refine (((l1.fun_sub l2).fun_add l3).fun_sub l4).congr_deriv ?_
    simp only [zero_mul, add_zero, one_mul]
  · intro s
    have eL : ∀ s : ℝ, twoL κ r (((Z, L), (W, L')) + s • twoNoise κ) =
        (rsLam κ r * (L + L') - κ * r ^ 2 / 2 * (Real.log Y + Real.log V) -
          κ * r ^ 2 / 2 * (Real.log ((U - X) ^ 2 + (V - Y) ^ 2) +
            Real.log ((U - X) ^ 2 + (V + Y) ^ 2))) +
        r * (Real.log ((X + s * c) ^ 2 + (Y + s * 0) ^ 2) +
          Real.log ((U + s * c) ^ 2 + (V + s * 0) ^ 2)) := by
      intro s
      simp only [twoL, twoNoise, rsNoise, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_zero,
        add_zero, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        ← hX, ← hYd, ← hU, ← hVd, ← hc]
      rw [show U + s * c - (X + s * c) = U - X by ring]
      ring
    simp only [eL]
    have hs1 : (X + s * c) ^ 2 + (Y + s * 0) ^ 2 ≠ 0 := by rw [mul_zero, add_zero]; positivity
    have hs2 : (U + s * c) ^ 2 + (V + s * 0) ^ 2 ≠ 0 := by rw [mul_zero, add_zero]; positivity
    refine ((((hasDerivAt_logN s hs1).fun_add (hasDerivAt_logN s hs2)).const_mul r).const_add _).congr_deriv ?_
    simp only [hγ, mul_zero, add_zero]
  · exact ((hasDerivAt_logN' (X := X) (a := c) hY).fun_add
      (hasDerivAt_logN' (X := U) (a := c) hV)).const_mul r

end IGBlueprint.Lib.ExtMillerWu
