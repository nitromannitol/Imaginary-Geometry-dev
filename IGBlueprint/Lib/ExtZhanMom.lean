import IGBlueprint.Lib.ExtZhanExp

/-! # Moment bounds for `exp (-Λ)`: value and derivatives near the diagonal -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {W : ℝ → ℝ} {ι : Type} [Fintype ι]

theorem lamR_nonneg {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (y : ι → ℝ) : 0 ≤ lamR m y :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by have := hm i j; positivity

theorem lamR_ge {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (y : ι → ℝ) (a b : ι) :
    m a b * (2 * (1 / y a - 1 / y b) ^ 2) ≤ lamR m y := by
  have h1 : ∀ i j, 0 ≤ m i j * (2 * (1 / y i - 1 / y j) ^ 2) := fun i j => by
    have := hm i j; positivity
  exact (Finset.single_le_sum (f := fun j => m a j * (2 * (1 / y a - 1 / y j) ^ 2)) (fun j _ => h1 a j)
    (Finset.mem_univ b)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, m i j * (2 * (1 / y i - 1 / y j) ^ 2))
      (fun i _ => Finset.sum_nonneg fun j _ => h1 i j) (Finset.mem_univ a))

theorem integrable_lamT (h : Alive W) (hT : Tame W) (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) : IntegrableOn (fun s => lamT W m s x) (Ioi 0) :=
  (locL1_lamT h hT m a b 0).integrable (fun _ hx => h.measurable_lamT m (Cfg.pos hx)) hx

theorem acc_eq_lamT (m : ι → ι → ℝ) (x : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    acc W x (lamR m) t = ∫ s in Ioc 0 t, lamT W m s x := by
  rw [acc, intervalIntegral.integral_of_le ht]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp only [lamT, max_eq_left hs.1.le]

theorem tendsto_acc (h : Alive W) (hT : Tame W) (m : ι → ι → ℝ) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) : Tendsto (acc W x (lamR m)) atTop (𝓝 (Lam W m x)) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (integrable_lamT h hT m hx) tendsto_id
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [acc_eq_lamT m x ht]; exact intervalIntegral.integral_of_le ht

theorem acc_le_Lam (h : Alive W) (hT : Tame W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {t : ℝ} (ht : 0 ≤ t) : acc W x (lamR m) t ≤ Lam W m x := by
  rw [acc_eq_lamT m x ht]
  exact setIntegral_mono_set (integrable_lamT h hT m hx)
    (ae_of_all _ fun s => lamR_nonneg hm _) (Ioc_subset_Ioi_self).eventuallyLE

theorem L2_le_acc (h : Alive W) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {t : ℝ} (ht : 0 ≤ t) :
    m a b * L2 W (x a) (x b) t ≤ acc W x (lamR m) t := by
  have h1 := h.contOn_comp (Cfg.pos hx) (contOn_lamR m)
  have h2 := h.contOn_l2 (Cfg.pos hx a) (Cfg.pos hx b)
  rw [L2, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on ht (intervalIntegrable_of_Ici (continuousOn_const.mul h2) le_rfl ht)
    (intervalIntegrable_of_Ici h1 le_rfl ht) fun s _ => lamR_ge hm (Xv W x s) a b

theorem Lam_nonneg {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (x : ι → ℝ) : 0 ≤ Lam W m x :=
  integral_nonneg fun _ => lamR_nonneg hm _

/-- The observable of `ExtZhanMaster` in product form. -/
theorem Alive.Zm_eq (h : Alive W) {u v : ℝ} (hu : 0 < u) (huv : u < v) (M η : ℝ) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : Zm W u v M j (j * η) t = Real.exp (-(M * L2 W u v t)) *
      ((v - u) * (D W v t / X W u t * Real.exp (η * In W u t))) ^ j := by
  have hd : 0 < v - u := by linarith
  have hX := h.X_pos hu ht
  have e : (v - u) * (D W v t / X W u t * Real.exp (η * In W u t)) =
      Real.exp (Real.log (v - u) - In W v t - Real.log (X W u t) + η * In W u t) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hd, Real.exp_log hX, D_eq, Real.exp_neg]
    field_simp
  rw [e, ← Real.exp_nat_mul, ← Real.exp_add, Zm]
  congr 1; ring

theorem iSup_pow_le {y : ℝ≥0 → ℝ} (hy : ∀ t, 0 ≤ y t) {c z : ℝ} (hc : 0 < c) {j : ℕ} (hj : j ≠ 0)
    (h : ∀ t, c * y t ^ j ≤ z) : BddAbove (range y) ∧ c * (⨆ t, y t) ^ j ≤ z := by
  have hz : 0 ≤ z := le_trans (by have := hy 0; positivity) (h 0)
  have h1 : ∀ t, y t ≤ (z / c) ^ ((j : ℝ)⁻¹) := fun t => by
    rw [← Real.pow_rpow_inv_natCast (hy t) hj]
    refine Real.rpow_le_rpow (by have := hy t; positivity) ?_ (by positivity)
    rw [le_div_iff₀ hc]; linarith [h t]
  refine ⟨⟨_, by rintro _ ⟨t, rfl⟩; exact h1 t⟩, ?_⟩
  have h2 : (⨆ t, y t) ≤ (z / c) ^ ((j : ℝ)⁻¹) := ciSup_le h1
  have h3 := pow_le_pow_left₀ (Real.iSup_nonneg hy) h2 j
  rw [Real.rpow_inv_natCast_pow (by positivity) hj, le_div_iff₀ hc] at h3
  linarith

/-- The maximal functional. -/
def ZZ (W : ℝ → ℝ) (u v M η : ℝ) (j : ℕ) : ℝ≥0∞ := supr (fun t W => Zm W u v M j (j * η) t) W

/-- If the maximal functionals are finite they control the flow. -/
theorem exists_bnd (h : Alive W) {u v M η Λ : ℝ} (hu : 0 < u) (huv : u < v) (hη : 0 < η)
    (hΛ : ∀ t : ℝ, 0 ≤ t → M * L2 W u v t ≤ Λ) {J : ℕ} (hJ : J ≠ 0)
    (hf2 : ZZ W u v M η 2 ≠ ⊤) (hfJ : ZZ W u v M η J ≠ ⊤) :
    ∃ S, Bnd W u v S η ∧ Real.exp (-Λ) * ((v - u) * S) ^ 2 ≤ (ZZ W u v M η 2).toReal ∧
      Real.exp (-Λ) * ((v - u) * S) ^ J ≤ (ZZ W u v M η J).toReal := by
  have hd : 0 < v - u := by linarith
  let y : ℝ≥0 → ℝ := fun t => D W v t / X W u t * Real.exp (η * In W u t)
  have hy : ∀ t, 0 < y t := fun t =>
    mul_pos (div_pos D_pos (h.X_pos hu t.coe_nonneg)) (Real.exp_pos _)
  have key : ∀ j : ℕ, j ≠ 0 → ZZ W u v M η j ≠ ⊤ → BddAbove (range y) ∧
      Real.exp (-Λ) * ((v - u) * ⨆ t, y t) ^ j ≤ (ZZ W u v M η j).toReal := by
    intro j hj hf
    have h1 := iSup_pow_le (y := y) (fun t => (hy t).le) (c := Real.exp (-Λ) * (v - u) ^ j)
      (z := (ZZ W u v M η j).toReal) (by positivity) hj fun t => ?_
    · refine ⟨h1.1, le_trans (le_of_eq ?_) h1.2⟩
      rw [mul_pow]; ring
    · have h2 : ENNReal.ofReal (Zm W u v M j (j * η) t) ≤ ZZ W u v M η j :=
        le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (Zm W u v M j (j * η) t)) t
      have h3 := (ENNReal.ofReal_le_iff_le_toReal hf).1 h2
      refine le_trans ?_ h3
      rw [h.Zm_eq hu huv M η j t.coe_nonneg, mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (hΛ t t.coe_nonneg)))
        (pow_nonneg (mul_nonneg hd.le (hy t).le) _)
  obtain ⟨hb, h2⟩ := key 2 two_ne_zero hf2
  refine ⟨⨆ t, y t, ⟨hu, huv, (hy 0).trans_le (le_ciSup hb 0), hη, fun t ht => ?_⟩, h2, (key J hJ hfJ).2⟩
  have h3 := le_ciSup hb ⟨t, ht⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h3

/-- **Pathwise domination of the derivatives of `exp (-Λ)`.** -/
theorem exp_dom (h : Alive W) (hT : Tame W) {a b : ι} {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {η M : ℝ} (hη : 0 < η) (hM : M ≤ m a b) (p : ℕ) {J : ℕ}
    (hJ : 3 * p + 3 ≤ J) :
    ENNReal.ofReal ((x b - x a) ^ (p + 1)) *
        ‖iteratedFDeriv ℝ (p + 1) (fun y => Real.exp (-Lam W m y)) x‖ₑ ≤
      ENNReal.ofReal (cE m η p + 1) * (ZZ W (x a) (x b) M η 2 + ZZ W (x a) (x b) M η J) := by
  have hd : 0 < x b - x a := by linarith [hx.2.1]
  have hc := cE_nonneg m hη p
  have hc1 : ENNReal.ofReal (cE m η p + 1) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  by_cases h2 : ZZ W (x a) (x b) M η 2 = ⊤
  · rw [h2, top_add, ENNReal.mul_top hc1]; exact le_top
  by_cases h3 : ZZ W (x a) (x b) M η J = ⊤
  · rw [h3, add_top, ENNReal.mul_top hc1]; exact le_top
  obtain ⟨S, hb, b1, b2⟩ := exists_bnd h (Λ := Lam W m x) hx.1 hx.2.1 hη (fun t ht =>
    ((mul_le_mul_of_nonneg_right hM (by
      unfold L2; exact intervalIntegral.integral_nonneg ht fun _ _ => by positivity)).trans
      (L2_le_acc h hm hx ht)).trans (acc_le_Lam h hT hm hx ht)) (J := J) (by omega) h2 h3
  have h4 := hb.exp_bound h hT m hx p hJ
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal h2,
    ← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
  rw [mul_add (Real.exp _)]
  have h5 := add_le_add b1 b2
  have h6 : 0 ≤ (ZZ W (x a) (x b) M η 2).toReal + (ZZ W (x a) (x b) M η J).toReal := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 hc]

end IGBlueprint.Lib.ExtZhan
