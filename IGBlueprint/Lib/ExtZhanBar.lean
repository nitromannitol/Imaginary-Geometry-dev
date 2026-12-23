import IGBlueprint.Lib.ExtZhanMass

/-! # The barrier function with a small gap factor -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.ExtZhan

variable {κ l : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The five linear forms `y_a, y_b, y_a + y_b, y_c, y_c - y_a`. -/
def forms (a b c : ι) : Fin 5 → (ι → ℝ) →L[ℝ] ℝ :=
  let e : ι → (ι → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
  ![e a, e b, e a + e b, e c, e c - e a]

/-- The exponents. -/
def expo (l s : ℝ) : Fin 5 → ℝ := if l < 0 then ![l, -l, 0, -s, s] else ![l, l, -(2 * l), -s, s]

/-- The barrier. -/
def bar (l s : ℝ) (a b c : ι) : (ι → ℝ) → ℝ := lin (expo l s) (forms a b c)

/-- The radial part of the barrier. -/
def Vf (l z : ℝ) : ℝ := if l < 0 then z ^ l else (z / (1 + z) ^ 2) ^ l

omit [Fintype ι] [DecidableEq ι] in
theorem forms_pos {a b c : ι} {y : ι → ℝ} (ha : 0 < y a) (hc : y a < y c) (hb : y c < y b) (k : Fin 5) :
    0 < forms a b c k y := by
  fin_cases k <;> simp [forms] <;> linarith

omit [Fintype ι] [DecidableEq ι] in
theorem bar_eq (l s : ℝ) {a b c : ι} {y : ι → ℝ} (ha : 0 < y a) (hc : y a < y c) (hb : y c < y b) :
    bar l s a b c y = Vf l (y a / y b) * ((y c - y a) / y c) ^ s := by
  have hc0 := ha.trans hc
  have hb0 := hc0.trans hb
  have hg : 0 < y c - y a := by linarith
  have hs : 0 < y a + y b := by linarith
  have e2 : ((y c - y a) / y c) ^ s = Real.exp (s * (Real.log (y c - y a) - Real.log (y c))) := by
    rw [Real.rpow_def_of_pos (div_pos hg hc0), Real.log_div hg.ne' hc0.ne', mul_comm]
  rw [bar, lin, Vf, e2, expo]
  split_ifs with h
  · rw [Real.rpow_def_of_pos (div_pos ha hb0), Real.log_div ha.ne' hb0.ne', ← Real.exp_add]
    congr 1
    simp [Fin.sum_univ_succ, forms]; ring
  · have e1 : y a / y b / (1 + y a / y b) ^ 2 = y a * y b / (y a + y b) ^ 2 := by
      field_simp; ring
    rw [e1, Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul ha.ne' hb0.ne', Real.log_pow, ← Real.exp_add]
    congr 1
    simp [Fin.sum_univ_succ, forms]; ring

/-- The algebra for a negative exponent. -/
theorem alg_neg {p q r s : ℝ} (hκ : 0 < κ) (hl : lc κ ≤ l) (h : l < 0) (hs : 0 < s)
    (hs1 : κ * s ≤ 4 - κ) (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p) :
    2 * (l * (p ^ 2 - r ^ 2) - s * q ^ 2 - s * (p * q)) +
      κ / 2 * ((l * (p - r) - s * q) ^ 2 - (l * (p ^ 2 - r ^ 2) - s * q ^ 2)) -
      pl κ l * (2 * (p - r) ^ 2) ≤ -(s * (κ / 2) * (p * q)) := by
  have hk4 : κ < 4 := by nlinarith
  have h1 : κ / 2 - 2 ≤ κ * l := by
    have h1 : κ / 2 - 2 = κ * lc κ := by rw [lc]; field_simp
    rw [h1]; exact mul_le_mul_of_nonneg_left hl hκ.le
  have e : 2 * (l * (p ^ 2 - r ^ 2) - s * q ^ 2 - s * (p * q)) +
      κ / 2 * ((l * (p - r) - s * q) ^ 2 - (l * (p ^ 2 - r ^ 2) - s * q ^ 2)) -
      pl κ l * (2 * (p - r) ^ 2) + s * (κ / 2) * (p * q) =
      (4 - κ) * l * (r * (p - r)) - s * q * ((4 - κ - κ * s) / 2 * q + (2 - κ / 2) * r +
        (κ * l - (κ / 2 - 2)) * (p - r)) := by rw [pl]; ring
  have h2 : (4 - κ) * l * (r * (p - r)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le)
      (mul_nonneg hr.le (by linarith))
  have h3 : 0 ≤ s * q * ((4 - κ - κ * s) / 2 * q + (2 - κ / 2) * r +
      (κ * l - (κ / 2 - 2)) * (p - r)) := by
    have hq : 0 < q := by linarith
    refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact mul_nonneg (by linarith) hq.le
    · exact mul_nonneg (by linarith) hr.le
    · exact mul_nonneg (by linarith) (by linarith)
  linarith

/-- The algebra for a nonnegative exponent; `d = (p - r)^2 / (p + r)`. -/
theorem alg_pos {p q r s d m : ℝ} (hκ : 0 < κ) (h : 0 ≤ l) (hs : 0 < s)
    (hs1 : κ * s ≤ 4 - κ) (hr : 0 < r) (hrq : r ≤ q) (hqp : q ≤ p) (hd : d * (p + r) = (p - r) ^ 2)
    (hm : m * (p + r) = 2 * (p * r)) :
    2 * (l * (p ^ 2 + r ^ 2) - 2 * l * (p * r) - s * q ^ 2 - s * (p * q)) +
      κ / 2 * ((l * d - s * q) ^ 2 - (l * (p ^ 2 + r ^ 2) - 2 * l * m ^ 2 - s * q ^ 2)) -
      pl κ l * (2 * (p - r) ^ 2) ≤ -(s * (κ / 2) * (p * q)) := by
  have hk4 : κ < 4 := by nlinarith
  have hq : 0 < q := by linarith
  have hp : 0 < p := by linarith
  have hpr : 0 < p + r := by linarith
  have hd0 : 0 ≤ d := by
    by_contra hcon
    have := mul_neg_of_neg_of_pos (not_le.1 hcon) hpr
    linarith [sq_nonneg (p - r)]
  have hd1 : d ≤ p - r := by
    have : d * (p + r) ≤ (p - r) * (p + r) := by rw [hd]; nlinarith [mul_nonneg hr.le (sub_nonneg.2 (hrq.trans hqp))]
    exact le_of_mul_le_mul_right this hpr
  have hd2 : d ^ 2 ≤ (p - r) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
  have hm1 : m ^ 2 ≤ p * r := by
    have h1 : (m * (p + r)) ^ 2 ≤ p * r * (p + r) ^ 2 := by
      rw [hm]; nlinarith [mul_nonneg (mul_pos hp hr).le (sq_nonneg (p - r))]
    rw [mul_pow] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  have e : 2 * (l * (p ^ 2 + r ^ 2) - 2 * l * (p * r) - s * q ^ 2 - s * (p * q)) +
      κ / 2 * ((l * d - s * q) ^ 2 - (l * (p ^ 2 + r ^ 2) - 2 * l * m ^ 2 - s * q ^ 2)) -
      pl κ l * (2 * (p - r) ^ 2) + s * (κ / 2) * (p * q) =
      κ * l * (m ^ 2 - p * r) + κ / 2 * l ^ 2 * (d ^ 2 - (p - r) ^ 2) -
        s * q * ((4 - κ - κ * s) / 2 * q + (2 - κ / 2) * p + κ * l * d) := by rw [pl]; ring
  have h2 : κ * l * (m ^ 2 - p * r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h3 : κ / 2 * l ^ 2 * (d ^ 2 - (p - r) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h4 : 0 ≤ s * q * ((4 - κ - κ * s) / 2 * q + (2 - κ / 2) * p + κ * l * d) := by
    refine mul_nonneg (by positivity) (add_nonneg (add_nonneg ?_ ?_) (by positivity))
    · exact mul_nonneg (by linarith) hq.le
    · exact mul_nonneg (by linarith) hp.le
  linarith

/-- **The barrier inequality.** -/
theorem gen_bar {a b c : ι} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hUC : ∀ y ∈ U, 0 < y a ∧ y a < y c ∧ y c < y b) {s : ℝ} (hκ : 0 < κ) (hl : lc κ ≤ l)
    (hs : 0 < s) (hs1 : κ * s ≤ 4 - κ) {y : ι → ℝ} (hy : y ∈ U) :
    gen κ (bar l s a b c) y - lamR (sg a b (pl κ l)) y * bar l s a b c y ≤
      -(s * (κ / 2) * (1 / y a * (1 / y c))) * bar l s a b c y := by
  obtain ⟨ha, hac, hcb⟩ := hUC y hy
  have hc := ha.trans hac
  have hb := hc.trans hcb
  have hg : y c - y a ≠ 0 := by linarith
  rw [bar, gen_lin hU _ _ (fun z hz k => forms_pos (hUC z hz).1 (hUC z hz).2.1 (hUC z hz).2.2 k) hy,
    lamR_sg, mul_comm _ (lin (expo l s) (forms a b c) y), mul_comm _ (lin (expo l s) (forms a b c) y),
    ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (lin_pos _ _ _).le
  have i1 : 1 / y b ≤ 1 / y c := one_div_le_one_div_of_le hc hcb.le
  have i2 : 1 / y c ≤ 1 / y a := one_div_le_one_div_of_le ha hac.le
  have i0 : 0 < 1 / y b := by positivity
  have eg : ((y c)⁻¹ - (y a)⁻¹) / (y c - y a) = -(1 / y a * (1 / y c)) := by field_simp; ring
  unfold expo
  split_ifs with h
  · refine le_trans (le_of_eq ?_) (alg_neg (p := 1 / y a) (q := 1 / y c) (r := 1 / y b) hκ hl h hs hs1 i0 i1 i2)
    simp only [Fin.sum_univ_succ, forms, pw]
    simp [eg, pw]
    field_simp
    ring
  · have hsum : y a + y b ≠ 0 := by positivity
    refine le_trans (le_of_eq ?_) (alg_pos (p := 1 / y a) (q := 1 / y c) (r := 1 / y b)
      (d := (1 / y a - 1 / y b) ^ 2 / (1 / y a + 1 / y b)) (m := 2 / (y a + y b)) hκ (not_lt.1 h) hs hs1 i0 i1 i2
      (by field_simp) (by field_simp; ring))
    simp only [Fin.sum_univ_succ, forms, pw]
    simp [eg, pw]
    field_simp
    ring

end IGBlueprint.Lib.ExtZhan
