import IGBlueprint.Lib.N31_1FinN2Gr

/-!
# Node 31.1, piece N2: the Green function of the disc in a window

`ker_disc`: the Green function of the unit disc read by `v ↦ exp (i (ρ + η v))` against the one of the half disc of
radius `Λ`, near a point `x` of the half disc of radius `4`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3

/-! ### The disc -/

/-- The window chart, with real parameters. -/
def ex (ρ η : ℝ) (v : ℂ) : ℂ := Complex.exp (Complex.I * (ρ + η * v))

theorem ex_norm (ρ η : ℝ) (v : ℂ) : ‖ex ρ η v‖ = Real.exp (-(η * v.im)) := by
  unfold ex
  rw [Complex.norm_exp]
  congr 1
  simp

theorem ex_sub (ρ η : ℝ) (v w : ℂ) : ‖ex ρ η v - ex ρ η w‖ ^ 2 =
    4 * Real.exp (-(η * v.im)) * Real.exp (-(η * w.im)) * ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 := by
  have h : ex ρ η v - ex ρ η w = 2 * Complex.I *
      Complex.exp (Complex.I * (ρ + η * (v + w) / 2)) * Complex.sin (η * (v - w) / 2) := by
    rw [Complex.sin]
    have e1 : ex ρ η v = Complex.exp (Complex.I * (ρ + η * (v + w) / 2)) *
        Complex.exp (η * (v - w) / 2 * Complex.I) := by
      rw [← Complex.exp_add]; unfold ex; congr 1; ring
    have e2 : ex ρ η w = Complex.exp (Complex.I * (ρ + η * (v + w) / 2)) *
        Complex.exp (-(η * (v - w) / 2) * Complex.I) := by
      rw [← Complex.exp_add]; unfold ex; congr 1; ring
    rw [e1, e2]
    ring_nf
    rw [Complex.I_sq]; ring
  have h2 : ‖Complex.exp (Complex.I * (ρ + η * (v + w) / 2))‖ ^ 2 =
      Real.exp (-(η * v.im)) * Real.exp (-(η * w.im)) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have h3 : Complex.I * (ρ + η * (v + w) / 2) = Complex.I * (ρ + ((η / 2 : ℝ) : ℂ) * (v + w)) := by
      push_cast; ring
    rw [h3]
    simp
    ring
  rw [h, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_pow, mul_pow, h2]
  ring

theorem sinh_le' {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.sinh t ≤ t * (1 + t ^ 2) := by
  have b1 := Real.exp_bound (x := t) (by rwa [abs_of_nonneg h0]) (n := 3) (by norm_num)
  have b2 := Real.exp_bound (x := -t) (by rwa [abs_neg, abs_of_nonneg h0]) (n := 3) (by norm_num)
  rw [abs_neg] at b2
  rw [abs_of_nonneg h0] at b1 b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 b2).1
  norm_num at c1 c2
  rw [Real.sinh_eq]
  nlinarith [pow_nonneg h0 3]

theorem sin_ge {s : ℂ} (h : ‖s‖ ^ 2 ≤ 1 / 4) : ‖s‖ ^ 2 ≤ ‖Complex.sin s‖ ^ 2 * (1 + 2 * ‖s‖ ^ 2) := by
  have h1 : ‖s‖ ≤ 1 := by nlinarith [norm_nonneg s]
  have h2 := Complex.sin_bound h1
  have h3 : ‖s‖ - ‖s‖ ^ 3 / 6 - ‖s‖ ^ 5 / 100 ≤ ‖Complex.sin s‖ := by
    have a1 : ‖s‖ ≤ ‖Complex.sin s‖ + ‖Complex.sin s - (s - s ^ 3 / 6)‖ + ‖s ^ 3 / 6‖ := by
      have : s = Complex.sin s - (Complex.sin s - (s - s ^ 3 / 6)) + s ^ 3 / 6 := by ring
      conv_lhs => rw [this]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    rw [norm_div, norm_pow, Complex.norm_ofNat] at a1
    linarith
  set a := ‖s‖ with ha
  have a0 : 0 ≤ a := norm_nonneg s
  have h4 : a * (1 - a ^ 2 / 2) ≤ ‖Complex.sin s‖ := by
    refine le_trans ?_ h3
    have : a ^ 5 ≤ a ^ 3 := pow_le_pow_of_le_one a0 h1 (by norm_num)
    nlinarith [pow_nonneg a0 3]
  have h5 : (a * (1 - a ^ 2 / 2)) ^ 2 ≤ ‖Complex.sin s‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg a0 (by linarith)) h4 2
  have h6 : 1 ≤ (1 - a ^ 2 / 2) ^ 2 * (1 + 2 * a ^ 2) := by
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) (sq_nonneg a)]
  calc a ^ 2 = a ^ 2 * 1 := by ring
    _ ≤ a ^ 2 * ((1 - a ^ 2 / 2) ^ 2 * (1 + 2 * a ^ 2)) := by gcongr
    _ = (a * (1 - a ^ 2 / 2)) ^ 2 * (1 + 2 * a ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem poly_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 16) :
    (1 + r / 2) * (1 + 9 / 4 * r) ^ 2 ≤ 1 + 10 * r ∧ (1 + 64 * r) * (1 + 10 * r) ≤ 1 + 120 * r := by
  have h2 : r ^ 2 ≤ r / 16 := by nlinarith
  have h3 : r ^ 3 ≤ r / 16 := by nlinarith [mul_nonneg h0 h0]
  constructor <;> nlinarith

theorem num_le {a b c d A r N M : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 16) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hac : a ≤ c * (1 + 9 / 4 * r)) (hbd : b ≤ d * (1 + 9 / 4 * r)) (hcd : c * d = A * M)
    (hM : M ≤ N * (1 + r / 2)) : a * b ≤ A * (1 + 10 * r) * N := by
  have p1 := (poly_le h0 h1).1
  have p0 : 0 ≤ (1 + 9 / 4 * r) ^ 2 := by positivity
  calc a * b ≤ (c * (1 + 9 / 4 * r)) * (d * (1 + 9 / 4 * r)) := mul_le_mul hac hbd hb (ha.trans hac)
    _ = A * M * (1 + 9 / 4 * r) ^ 2 := by rw [← hcd]; ring
    _ ≤ A * (N * (1 + r / 2)) * (1 + 9 / 4 * r) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hA) p0
    _ = A * N * ((1 + r / 2) * (1 + 9 / 4 * r) ^ 2) := by ring
    _ ≤ A * N * (1 + 10 * r) := mul_le_mul_of_nonneg_left p1 (mul_nonneg hA hN)
    _ = _ := by ring

theorem ex_norm_lt {ρ η : ℝ} (hη : 0 < η) {u : ℂ} (hu : 0 < u.im) : ‖ex ρ η u‖ < 1 := by
  rw [ex_norm, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by have := mul_pos hη hu; linarith)

/-- The numerator of the disc. -/
theorem disc_num {ρ η : ℝ} {v w : ℂ} (h0 : 0 < ‖Complex.sin (η * (v - w) / 2)‖ ^ 2) :
    (1 - ‖ex ρ η v‖ ^ 2) * (1 - ‖ex ρ η w‖ ^ 2) / ‖ex ρ η v - ex ρ η w‖ ^ 2 =
      Real.sinh (η * v.im) * Real.sinh (η * w.im) / ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 ∧
      ex ρ η v ≠ ex ρ η w := by
  have one : ∀ u : ℂ, 1 - ‖ex ρ η u‖ ^ 2 = 2 * Real.exp (-(η * u.im)) * Real.sinh (η * u.im) := by
    intro u
    rw [ex_norm, Real.sinh_eq]
    have : Real.exp (-(η * u.im)) * Real.exp (η * u.im) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-1 : ℝ) * this
  have p1 := Real.exp_pos (-(η * v.im))
  have p2 := Real.exp_pos (-(η * w.im))
  constructor
  · rw [one, one, ex_sub, div_eq_div_iff (by positivity) h0.ne']
    ring
  · intro h
    have h1 := ex_sub ρ η v w
    rw [h, sub_self, norm_zero] at h1
    have : 0 < 4 * Real.exp (-(η * v.im)) * Real.exp (-(η * w.im)) *
      ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 := by positivity
    rw [← h1] at this
    norm_num at this

/-- The numerator of the disc against the one of the half-plane. -/
theorem disc_le {Λ η : ℝ} (hΛ : 16 ≤ Λ) (hη : 0 < η) (hηΛ : Λ * η ≤ 1) {x v w : ℂ} (hx : 0 < x.im)
    (hx4 : ‖x‖ < 4) (hv : v ∈ closedBall x (x.im / 2)) (hw : w ∈ closedBall x (x.im / 2)) (hvw : v ≠ w) :
    0 < ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 ∧
    0 ≤ Real.sinh (η * v.im) * Real.sinh (η * w.im) / ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 ∧
    Real.sinh (η * v.im) * Real.sinh (η * w.im) / ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 ≤
      4 * v.im * w.im / ‖v - w‖ ^ 2 * (1 + 10 * (x.im / Λ) ^ 2) ∧ (x.im / Λ) ^ 2 ≤ 1 / 16 := by
  obtain ⟨hv1, hv2, hv3⟩ := near hx4 hv
  obtain ⟨hw1, hw2, hw3⟩ := near hx4 hw
  have pv : 0 < v.im := by linarith
  have pw : 0 < w.im := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hx4' : x.im ≤ 4 := (Complex.im_le_norm x).trans hx4.le
  have hs : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  have hyΛ : x.im / Λ ≤ 1 / 4 := by rw [div_le_iff₀ hΛ0]; linarith
  have hyΛ0 : 0 < x.im / Λ := by positivity
  have hηy : η * x.im ≤ x.im / Λ := by rw [le_div_iff₀ hΛ0]; nlinarith
  have hηy2 : (η * x.im) ^ 2 ≤ (x.im / Λ) ^ 2 := pow_le_pow_left₀ (by positivity) hηy 2
  have hr1 : (x.im / Λ) ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hyΛ0.le hyΛ 2; norm_num at this ⊢; exact this
  have hr0 : 0 ≤ (x.im / Λ) ^ 2 := sq_nonneg _
  generalize (x.im / Λ) ^ 2 = r at *
  have ns : ‖(η : ℂ) * (v - w) / 2‖ ^ 2 = η ^ 2 * ‖v - w‖ ^ 2 / 4 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le, Complex.norm_ofNat]; ring
  generalize (η : ℂ) * (v - w) / 2 = s at *
  have ns1 : ‖s‖ ^ 2 ≤ r / 4 := by
    have h1 : (η * ‖v - w‖) ^ 2 ≤ (η * x.im) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (near_sub hv hw) hη.le) 2
    rw [ns]; linarith [mul_pow η ‖v - w‖ 2]
  have hsin := sin_ge (s := s) (by linarith)
  have ns0 : 0 < ‖s‖ ^ 2 := by rw [ns]; positivity
  have hsin0 : 0 < ‖Complex.sin s‖ ^ 2 := by
    by_contra h
    have : ‖Complex.sin s‖ ^ 2 * (1 + 2 * ‖s‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have sh : ∀ t : ℝ, 0 < t → t ≤ 3 * x.im / 2 → 0 ≤ Real.sinh (η * t) ∧
      Real.sinh (η * t) ≤ η * t * (1 + 9 / 4 * r) := by
    intro t h0 h1
    have h2 : η * t ≤ 3 / 2 * (η * x.im) := by
      have := mul_le_mul_of_nonneg_left h1 hη.le; linarith
    have h3 : 0 < η * t := by positivity
    refine ⟨by
      rw [Real.sinh_eq]
      have := Real.exp_le_exp.2 (show -(η * t) ≤ η * t by linarith)
      linarith, (sinh_le' h3.le (by linarith)).trans ?_⟩
    have h4 : (η * t) ^ 2 ≤ 9 / 4 * r := by
      have := pow_le_pow_left₀ h3.le h2 2
      rw [mul_pow] at this
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) h3.le
  obtain ⟨sv0, sv⟩ := sh v.im pv hv2
  obtain ⟨sw0, sw⟩ := sh w.im pw hw2
  refine ⟨hsin0, by positivity, ?_, hr1⟩
  rw [div_le_iff₀ hsin0]
  refine num_le (M := ‖s‖ ^ 2) hsin0.le (by positivity) hr0 hr1 sv0 sw0 sv sw ?_
    (hsin.trans (mul_le_mul_of_nonneg_left (by linarith) hsin0.le))
  rw [ns]
  field_simp

theorem ker_disc {Λ ρ η : ℝ} (hΛ : 16 ≤ Λ) (hη : 0 < η) (hηΛ : Λ * η ≤ 1) {x v w : ℂ} (hx : 0 < x.im)
    (hx4 : ‖x‖ < 4) (hv : v ∈ closedBall x (x.im / 2)) (hw : w ∈ closedBall x (x.im / 2)) (hvw : v ≠ w) :
    discG 0 1 (ex ρ η v) (ex ρ η w) - greenH (jk Λ v) (jk Λ w) ≤ 120 * (x.im / Λ) ^ 2 := by
  obtain ⟨hv1, hv2, hv3⟩ := near hx4 hv
  obtain ⟨hw1, hw2, hw3⟩ := near hx4 hw
  have pv : 0 < v.im := by linarith
  have pw : 0 < w.im := by linarith
  obtain ⟨e, j1, j2, j3, -⟩ := jk_ratio (Λ := Λ) (by linarith) pv pw (by linarith) (by linarith) hvw
  have hr := ratio_half hΛ hx hx4 hv hw
  have hs : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  obtain ⟨hsin0, hX0, hXA, hr1⟩ := disc_le hΛ hη hηΛ hx hx4 hv hw hvw
  obtain ⟨hX, hne⟩ := disc_num (ρ := ρ) hsin0
  rw [discG_eq (ex_norm_lt hη pv) (ex_norm_lt hη pw) hne, greenH_eq j1 j2 j3, hX, e]
  have hr0 : 0 ≤ (x.im / Λ) ^ 2 := sq_nonneg _
  have hA0 : 0 ≤ 4 * v.im * w.im / ‖v - w‖ ^ 2 := by positivity
  generalize Real.sinh (η * v.im) * Real.sinh (η * w.im) / ‖Complex.sin (η * (v - w) / 2)‖ ^ 2 = X at *
  generalize (Λ ^ 2 - ‖v‖ ^ 2) * (Λ ^ 2 - ‖w‖ ^ 2) / ‖(Λ : ℂ) ^ 2 - v * w‖ ^ 2 = β at *
  generalize 4 * v.im * w.im / ‖v - w‖ ^ 2 = A at *
  generalize (x.im / Λ) ^ 2 = r at *
  have hβ0 : 0 ≤ β := by
    by_contra h
    have : β * (1 + 64 * r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (by positivity)
    linarith
  refine log_cmp hX0 (by positivity) (by positivity) (hXA.trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA0
  calc 1 + 10 * r = 1 * (1 + 10 * r) := by ring
    _ ≤ (β * (1 + 64 * r)) * (1 + 10 * r) := mul_le_mul_of_nonneg_right hr (by linarith)
    _ = β * ((1 + 64 * r) * (1 + 10 * r)) := by ring
    _ ≤ β * (1 + 120 * r) := mul_le_mul_of_nonneg_left (poly_le hr0 hr1).2 hβ0

end IGBlueprint.Lib.N31_1Fin
