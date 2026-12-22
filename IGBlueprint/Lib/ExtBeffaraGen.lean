import QuantumZipper.Proofs.RS.MartingaleBoundGen

/-!
# Test functions for the lower bound on the dimension of SLE

For the reverse Loewner flow `u = X + iY` with `L = log |u'|`, the generator of
`genTest a c r = e^{aL} Y^c (X²+Y²)^r` is computed for arbitrary exponents. A combination of three
such functions (`barTest`) is superharmonic; it controls the angle of the reverse flow under the
Rohde–Schramm weight.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtBeffara

open QuantumZipper QuantumZipper.RS QuantumZipper.FwdHolo QuantumZipper.FrozenMart

/-- `e^{aL} Y^c (X² + Y²)^r`. -/
def genTest (a c r : ℝ) (x : ℂ × ℝ) : ℝ :=
  Real.exp (a * x.2) * x.1.im ^ c * (x.1.re ^ 2 + x.1.im ^ 2) ^ r

theorem rsTest_eq_genTest (κ r : ℝ) :
    rsTest κ r = genTest (rsLam κ r) (rsZeta κ r - 2 * r) r := rfl

theorem genTest_nonneg (a c r : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) : 0 ≤ genTest a c r x := by
  unfold genTest
  have := Real.rpow_nonneg (show (0 : ℝ) ≤ x.1.re ^ 2 + x.1.im ^ 2 by positivity) r
  have := Real.rpow_nonneg hx.le c
  positivity

theorem contDiffOn_genTest (a c r : ℝ) : ContDiffOn ℝ 3 (genTest a c r) rsDom := by
  have him : ContDiff ℝ 3 (fun x : ℂ × ℝ => x.1.im) :=
    Complex.imCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (n := 3))
  have hre : ContDiff ℝ 3 (fun x : ℂ × ℝ => x.1.re) :=
    Complex.reCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (n := 3))
  have h1 : ContDiff ℝ 3 (fun x : ℂ × ℝ => Real.exp (a * x.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiffOn ℝ 3 (fun x : ℂ × ℝ => x.1.im ^ c) rsDom :=
    him.contDiffOn.rpow_const_of_ne fun x hx => ne_of_gt hx
  have h3 : ContDiffOn ℝ 3 (fun x : ℂ × ℝ => (x.1.re ^ 2 + x.1.im ^ 2) ^ r) rsDom :=
    ((hre.pow 2).add (him.pow 2)).contDiffOn.rpow_const_of_ne fun x hx => by
      have : 0 < x.1.im := hx
      positivity
  exact (h1.contDiffOn.mul h2).mul h3

theorem genTest_line (a c r : ℝ) (x v : ℂ × ℝ) (s : ℝ) :
    genTest a c r (x + s • v) = Real.exp (a * (x.2 + s * v.2)) *
      (x.1.im + s * v.1.im) ^ c *
      ((x.1.re + s * v.1.re) ^ 2 + (x.1.im + s * v.1.im) ^ 2) ^ r := by
  simp only [genTest, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]

/-- **The generator of `genTest`** where the taming is inactive. -/
theorem dynkinGen_genTest {κ : ℝ} (hκ : 0 ≤ κ) (a c r : ℝ) {y₀ : ℝ} {x : ℂ × ℝ}
    (hx : 0 < x.1.im) (hy : y₀ ≤ x.1.im) :
    dynkinGen (rsDrift y₀) (rsNoise κ) (genTest a c r) x = genTest a c r x *
      ((2 * a + 2 * c - 4 * r + r * κ + 2 * κ * r * (r - 1)) * x.1.re ^ 2 +
        (-2 * a + 2 * c + 4 * r + r * κ) * x.1.im ^ 2) / (x.1.re ^ 2 + x.1.im ^ 2) ^ 2 := by
  have hF : ContDiffAt ℝ 3 (genTest a c r) x :=
    (contDiffOn_genTest a c r).contDiffAt (isOpen_rsDom.mem_nhds hx)
  unfold dynkinGen
  rw [fderiv_apply_eq_deriv_line (hF.differentiableAt (by norm_num)),
    iteratedFDeriv_two_eq_deriv_deriv_line (hF.of_le (by norm_num))]
  have e1 : (fun s : ℝ => genTest a c r (x + s • rsDrift y₀ x)) = fun s =>
      Real.exp (a * (x.2 + s * (rsDrift y₀ x).2)) *
      (x.1.im + s * (rsDrift y₀ x).1.im) ^ c *
      ((x.1.re + s * (rsDrift y₀ x).1.re) ^ 2 + (x.1.im + s * (rsDrift y₀ x).1.im) ^ 2) ^ r :=
    funext fun s => genTest_line a c r x _ s
  have e2 : (fun s : ℝ => genTest a c r (x + s • rsNoise κ)) = fun s =>
      (Real.exp (a * x.2) * x.1.im ^ c) *
      ((x.1.re + s * (-Real.sqrt κ)) ^ 2 + x.1.im ^ 2) ^ r := by
    funext s
    rw [genTest_line]
    simp [rsNoise]
  rw [e1, e2, (hasDerivAt_rsAux1 _ _ _ _ _ _ _ _ _ hx).deriv, deriv_deriv_rsAux2 _ _ _ _ _ hx]
  simp only [rsDrift, proj_of_le hy]
  rw [re_two_div_sq]
  simp only [Complex.neg_re, Complex.neg_im, re_two_div, im_two_div]
  obtain ⟨k, hk0, rfl⟩ : ∃ k, 0 ≤ k ∧ κ = k ^ 2 := ⟨Real.sqrt κ, Real.sqrt_nonneg _,
    (Real.sq_sqrt hκ).symm⟩
  rw [Real.sqrt_sq hk0]
  have hN : 0 < x.1.re ^ 2 + x.1.im ^ 2 := by positivity
  simp only [genTest]
  field_simp
  ring

/-! ### Linearity of the generator -/

theorem dynkinGen_add' {b : ℂ × ℝ → ℂ × ℝ} {e : ℂ × ℝ} {F G : ℂ × ℝ → ℝ} {x : ℂ × ℝ}
    (hF : ContDiffAt ℝ 3 F x) (hG : ContDiffAt ℝ 3 G x) :
    dynkinGen b e (fun y => F y + G y) x = dynkinGen b e F x + dynkinGen b e G x := by
  unfold dynkinGen
  have h1 : fderiv ℝ (fun y => F y + G y) x = fderiv ℝ F x + fderiv ℝ G x :=
    fderiv_fun_add (hF.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num))
  have h2 : iteratedFDeriv ℝ 2 (fun y => F y + G y) x =
      iteratedFDeriv ℝ 2 F x + iteratedFDeriv ℝ 2 G x :=
    iteratedFDeriv_add_apply (hF.of_le (by norm_num)) (hG.of_le (by norm_num))
  rw [h1, h2]
  simp only [add_apply]
  ring

theorem dynkinGen_const_mul' {b : ℂ × ℝ → ℂ × ℝ} {e : ℂ × ℝ} {F : ℂ × ℝ → ℝ} {x : ℂ × ℝ}
    (C : ℝ) (hF : ContDiffAt ℝ 3 F x) :
    dynkinGen b e (fun y => C * F y) x = C * dynkinGen b e F x := by
  unfold dynkinGen
  have h1 : fderiv ℝ (fun y => C * F y) x = C • fderiv ℝ F x :=
    fderiv_const_mul (hF.differentiableAt (by norm_num)) C
  have h2 : iteratedFDeriv ℝ 2 (fun y => C * F y) x = C • iteratedFDeriv ℝ 2 F x :=
    iteratedFDeriv_const_smul_apply (a := C) (hF.of_le (by norm_num))
  rw [h1, h2]
  simp only [smul_apply, smul_eq_mul]
  ring

/-! ### The barrier -/

/-- The barrier `M R₁ - C₂ M Y^d + C₃ M`, with `M = rsTest κ r`, `R₁ = ((X²+Y²)/Y²)^η Y^d`. -/
def barTest (κ r η d C₂ C₃ : ℝ) (x : ℂ × ℝ) : ℝ :=
  genTest (rsLam κ r) (rsZeta κ r - 2 * r - 2 * η + d) (r + η) x +
    (-C₂ * genTest (rsLam κ r) (rsZeta κ r - 2 * r + d) r x + C₃ * rsTest κ r x)

theorem contDiffOn_barTest (κ r η d C₂ C₃ : ℝ) : ContDiffOn ℝ 3 (barTest κ r η d C₂ C₃) rsDom :=
  (contDiffOn_genTest _ _ _).add ((contDiffOn_const.mul (contDiffOn_genTest _ _ _)).add
    (contDiffOn_const.mul (contDiffOn_rsTest κ r)))

/-- `M Y^d` and `M R₁` in terms of `M`. -/
theorem genTest_shift_im (a c r d : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    genTest a (c + d) r x = genTest a c r x * x.1.im ^ d := by
  unfold genTest; rw [Real.rpow_add hx]; ring

theorem genTest_shift_ratio (a c r η d : ℝ) {x : ℂ × ℝ} (hx : 0 < x.1.im) :
    genTest a (c - 2 * η + d) (r + η) x =
      genTest a c r x * (((x.1.re ^ 2 + x.1.im ^ 2) / x.1.im ^ 2) ^ η * x.1.im ^ d) := by
  have hN : 0 < x.1.re ^ 2 + x.1.im ^ 2 := by positivity
  unfold genTest
  rw [Real.rpow_add hx, Real.rpow_sub hx, Real.rpow_add hN, Real.div_rpow hN.le (by positivity),
    ← Real.rpow_natCast x.1.im 2, ← Real.rpow_mul hx.le]
  push_cast
  field_simp

/-- **The barrier is superharmonic**, when `2d ≤ η (8 + κ - 4κr - 2κη)`, `0 < d`, `0 < η ≤ 1` and
`C₂ = (2d + κη)/(2d)`. -/
theorem dynkinGen_barTest_le {κ : ℝ} (hκ : 0 < κ) {r η d C₂ C₃ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hd : 0 < d) (hdη : 2 * d ≤ η * (8 + κ - 4 * κ * r - 2 * κ * η))
    (hC₂ : C₂ = (2 * d + κ * η) / (2 * d)) {y₀ : ℝ} {x : ℂ × ℝ} (hx : 0 < x.1.im)
    (hy : y₀ ≤ x.1.im) :
    dynkinGen (rsDrift y₀) (rsNoise κ) (barTest κ r η d C₂ C₃) x ≤ 0 := by
  have hn := isOpen_rsDom.mem_nhds hx
  have h1 := (contDiffOn_genTest (rsLam κ r) (rsZeta κ r - 2 * r - 2 * η + d) (r + η)).contDiffAt hn
  have h2 := (contDiffOn_genTest (rsLam κ r) (rsZeta κ r - 2 * r + d) r).contDiffAt hn
  have h3 := (contDiffOn_rsTest κ r).contDiffAt hn
  have e : dynkinGen (rsDrift y₀) (rsNoise κ) (barTest κ r η d C₂ C₃) x =
      dynkinGen (rsDrift y₀) (rsNoise κ)
        (genTest (rsLam κ r) (rsZeta κ r - 2 * r - 2 * η + d) (r + η)) x +
      (-C₂ * dynkinGen (rsDrift y₀) (rsNoise κ)
        (genTest (rsLam κ r) (rsZeta κ r - 2 * r + d) r) x +
        C₃ * dynkinGen (rsDrift y₀) (rsNoise κ) (rsTest κ r) x) := by
    unfold barTest
    rw [dynkinGen_add' h1 ((contDiffAt_const.mul h2).add (contDiffAt_const.mul h3)),
      dynkinGen_add' (contDiffAt_const.mul h2) (contDiffAt_const.mul h3),
      dynkinGen_const_mul' _ h2, dynkinGen_const_mul' _ h3]
  rw [e, dynkinGen_rsTest hκ.le r hx hy, dynkinGen_genTest hκ.le _ _ _ hx hy,
    dynkinGen_genTest hκ.le _ _ _ hx hy, genTest_shift_ratio _ _ _ _ _ hx,
    genTest_shift_im _ _ _ _ hx]
  set M := genTest (rsLam κ r) (rsZeta κ r - 2 * r) r x with hM
  have hM0 : 0 ≤ M := genTest_nonneg _ _ _ hx
  set N := x.1.re ^ 2 + x.1.im ^ 2 with hN
  have hN0 : 0 < N := by positivity
  set D := x.1.im ^ d with hD
  have hD0 : 0 < D := Real.rpow_pos_of_pos hx _
  set Q := (N / x.1.im ^ 2) ^ η with hQ
  have hQ1 : 1 ≤ N / x.1.im ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul, hN]; nlinarith [sq_nonneg x.1.re]
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos (by positivity) _
  have hQle : Q * x.1.im ^ 2 ≤ N := by
    have h : Q ≤ N / x.1.im ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hQ1 hη1
    rwa [le_div_iff₀ (by positivity)] at h
  have eX : 2 * rsLam κ r + 2 * (rsZeta κ r - 2 * r - 2 * η + d) - 4 * (r + η) + (r + η) * κ +
      2 * κ * (r + η) * ((r + η) - 1) = 2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η) := by
    simp only [rsLam, rsZeta]; ring
  have eY : -2 * rsLam κ r + 2 * (rsZeta κ r - 2 * r - 2 * η + d) + 4 * (r + η) + (r + η) * κ =
      2 * d + κ * η := by
    simp only [rsLam, rsZeta]; ring
  have eX2 : 2 * rsLam κ r + 2 * (rsZeta κ r - 2 * r + d) - 4 * r + r * κ +
      2 * κ * r * (r - 1) = 2 * d := by
    simp only [rsLam, rsZeta]; ring
  have eY2 : -2 * rsLam κ r + 2 * (rsZeta κ r - 2 * r + d) + 4 * r + r * κ = 2 * d := by
    simp only [rsLam, rsZeta]; ring
  rw [eX, eY, eX2, eY2]
  have hfin : M * (Q * D) * ((2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η)) * x.1.re ^ 2 +
      (2 * d + κ * η) * x.1.im ^ 2) - C₂ * (M * D * (2 * d * x.1.re ^ 2 + 2 * d * x.1.im ^ 2))
      ≤ 0 := by
    have e2 : C₂ * (M * D * (2 * d * x.1.re ^ 2 + 2 * d * x.1.im ^ 2)) =
        M * D * ((2 * d + κ * η) * N) := by
      rw [hC₂, hN]; field_simp
    rw [e2]
    have h4 : 0 ≤ M * D := mul_nonneg hM0 hD0.le
    have h5 : Q * ((2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η)) * x.1.re ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hQ0.le
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    have h6 : (2 * d + κ * η) * (Q * x.1.im ^ 2) ≤ (2 * d + κ * η) * N :=
      mul_le_mul_of_nonneg_left hQle (by positivity)
    have h7 := mul_nonpos_of_nonneg_of_nonpos h4
      (show Q * ((2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η)) * x.1.re ^ 2) +
        ((2 * d + κ * η) * (Q * x.1.im ^ 2) - (2 * d + κ * η) * N) ≤ 0 by linarith)
    linarith [h7]
  have e3 : M * (Q * D) * ((2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η)) * x.1.re ^ 2 +
      (2 * d + κ * η) * x.1.im ^ 2) / N ^ 2 +
      (-C₂ * (M * D * (2 * d * x.1.re ^ 2 + 2 * d * x.1.im ^ 2) / N ^ 2) + C₃ * 0) =
      (M * (Q * D) * ((2 * d - η * (8 + κ - 4 * κ * r - 2 * κ * η)) * x.1.re ^ 2 +
        (2 * d + κ * η) * x.1.im ^ 2) - C₂ * (M * D * (2 * d * x.1.re ^ 2 + 2 * d * x.1.im ^ 2)))
        / N ^ 2 := by ring
  rw [e3]
  exact div_nonpos_of_nonpos_of_nonneg hfin (by positivity)

end IGBlueprint.Lib.ExtBeffara
