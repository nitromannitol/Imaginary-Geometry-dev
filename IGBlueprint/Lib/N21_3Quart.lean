import IGBlueprint.Lib.N21_3CharMart

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Real

/-! # Node 21.3: fourth moments of increments from an exponential identity

IG.tex 9206-9208: "rational multiples of `f` give mean increments `dM`, sub-Gaussian with parameter
`C_f(t − s)`". The form used here: if `∫_A exp(iξD + ξ²Q/2) = μ(A)` for every real `ξ`, with `D`
bounded and `0 ≤ Q ≤ c` on `A`, then

  `∫_A D² = ∫_A Q`  and  `∫_A D⁴ = 6 ∫_A D²Q − 3 ∫_A Q² ≤ 6c² μ(A)`   (`setIntegral_quartic`).

Proof: the fourth-order Taylor polynomial of `exp(αξ + βξ²)` (`norm_exp_quartic_sub_le`) and the
vanishing of the coefficients of a polynomial that is `O(ξ⁵)` (`coef_eq_zero_of_le`).

Also: the mean and the variance read off conditional characters are measurable for the
conditioning σ-algebra (`aestronglyMeasurable_sub_of_charGaussian`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Sub

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}

/-- **Means and variances read off characters are measurable for the conditioning σ-algebra.** -/
theorem aestronglyMeasurable_sub_of_charGaussian {x v : Ω → ℝ}
    (hm : ∀ ξ : ℝ, AEStronglyMeasurable[m] (fun ω => charGaussian (ξ * x ω) (ξ ^ 2 * v ω)) μ) :
    AEStronglyMeasurable[m] x μ ∧ AEStronglyMeasurable[m] v μ := by
  letI := m
  choose g hg hge using hm
  constructor
  · set F : ℕ → Ω → ℝ := fun n ω => ((n : ℝ) + 1) * (g (1 / ((n : ℝ) + 1)) ω).im with hF
    have hFm : ∀ n, Measurable (F n) := fun n =>
      measurable_const.mul (Complex.measurable_im.comp (hg _).measurable)
    refine ⟨fun ω => limsup (fun n => F n ω) atTop,
      (Measurable.limsup hFm).stronglyMeasurable, ?_⟩
    have hall := ae_all_iff.2 fun n : ℕ => hge (1 / ((n : ℝ) + 1))
    filter_upwards [hall] with ω hω
    have h1 : HasDerivAt (fun ξ : ℝ => Real.exp (-(ξ ^ 2 * v ω) / 2)) 0 0 := by
      have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ω)).neg.div_const 2).exp
      simpa using this
    have h2 : HasDerivAt (fun ξ : ℝ => Real.sin (ξ * x ω)) (x ω) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (x ω)).sin
      simpa using this
    have hd : HasDerivAt (fun ξ : ℝ => Real.exp (-(ξ ^ 2 * v ω) / 2) * Real.sin (ξ * x ω))
        (x ω) 0 := (h1.mul h2).congr_deriv (by simp)
    have ht := hasDerivAt_iff_tendsto_slope_zero.1 hd
    have hn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => (show (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 by positivity)⟩
    have hlim : Tendsto (fun n => F n ω) atTop (𝓝 (x ω)) := by
      refine (ht.comp hn).congr fun n => ?_
      show _ = ((n : ℝ) + 1) * (g (1 / ((n : ℝ) + 1)) ω).im
      rw [← hω n, im_charGaussian]
      simp only [Function.comp_apply, zero_add, smul_eq_mul, zero_pow two_ne_zero, zero_mul,
        Real.sin_zero, mul_zero, sub_zero, one_div, inv_inv]
    exact hlim.limsup_eq.symm
  · refine ⟨fun ω => -2 * Real.log ‖g 1 ω‖,
      (measurable_const.mul (Real.measurable_log.comp (hg 1).measurable.norm)).stronglyMeasurable,
      ?_⟩
    filter_upwards [hge 1] with ω hω
    show v ω = -2 * Real.log ‖g 1 ω‖
    rw [← hω, norm_charGaussian_cm, Real.log_exp]; ring

/-- A continuous function of two sub-σ-measurable real functions is sub-σ-measurable. -/
theorem aestronglyMeasurable_comp_pair {x v : Ω → ℝ} (hx : AEStronglyMeasurable[m] x μ)
    (hv : AEStronglyMeasurable[m] v μ) {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable[m] (fun ω => F (x ω, v ω)) μ := by
  letI := m
  exact hF.comp_aestronglyMeasurable (hx.prodMk hv)

/-- The indicator of a sub-σ-measurable set keeps sub-σ-measurability. -/
theorem aestronglyMeasurable_indicator_sub {f : Ω → ℂ} (hf : AEStronglyMeasurable[m] f μ)
    {A : Set Ω} (hA : MeasurableSet[m] A) : AEStronglyMeasurable[m] (A.indicator f) μ := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨A.indicator g, hg.indicator hA, hfg.mono fun ω hω => ?_⟩
  by_cases h : ω ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, hω]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

end Sub

section Taylor

/-- The fourth-order Taylor polynomial of `exp(αξ + βξ²)` in `ξ`. -/
def hermQuartic (α β : ℂ) (ξ : ℝ) : ℂ :=
  1 + α * ξ + (β + α ^ 2 / 2) * ξ ^ 2 + (α * β + α ^ 3 / 6) * ξ ^ 3 +
    (β ^ 2 / 2 + α ^ 2 * β / 2 + α ^ 4 / 24) * ξ ^ 4

theorem norm_exp_quartic_sub_le {α β : ℂ} {L : ℝ} (hL : 1 ≤ L) (hα : ‖α‖ ≤ L) (hβ : ‖β‖ ≤ L)
    {ξ : ℝ} (hξ : |ξ| ≤ 1) (hξL : 2 * L * |ξ| ≤ 1) :
    ‖Complex.exp (α * ξ + β * ξ ^ 2) - hermQuartic α β ξ‖ ≤ 34 * L ^ 5 * |ξ| ^ 5 := by
  set z : ℂ := α * ξ + β * ξ ^ 2 with hz
  have hξ0 := abs_nonneg ξ
  have hξ2 : |ξ| ^ 2 ≤ |ξ| := by rw [sq]; exact mul_le_of_le_one_left hξ0 hξ
  have hnξ : ‖(ξ : ℂ)‖ = |ξ| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hnz : ‖z‖ ≤ 2 * L * |ξ| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hnξ]
    nlinarith [mul_le_mul hα le_rfl hξ0 (by linarith), mul_le_mul hβ hξ2 (by positivity)
      (by linarith)]
  have hb := Complex.exp_bound (x := z) (hnz.trans hξL) (n := 5) (by norm_num)
  have hc : ((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℕ))⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  have hb' : ‖Complex.exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)‖ ≤
      32 * L ^ 5 * |ξ| ^ 5 := by
    refine hb.trans ?_
    calc ‖z‖ ^ 5 * _ ≤ ‖z‖ ^ 5 * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ (2 * L * |ξ|) ^ 5 := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnz 5
      _ = 32 * L ^ 5 * |ξ| ^ 5 := by ring
  have hsum : ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ) - hermQuartic α β ξ =
      (ξ : ℂ) ^ 5 * (α * β ^ 2 / 2 + α ^ 3 * β / 6 + ξ * (β ^ 3 / 6 + α ^ 2 * β ^ 2 / 4) +
        ξ ^ 2 * (α * β ^ 3 / 6) + ξ ^ 3 * (β ^ 4 / 24)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, hz, hermQuartic]
    push_cast
    ring
  have hR : ‖(ξ : ℂ) ^ 5 * (α * β ^ 2 / 2 + α ^ 3 * β / 6 + ξ * (β ^ 3 / 6 + α ^ 2 * β ^ 2 / 4) +
      ξ ^ 2 * (α * β ^ 3 / 6) + ξ ^ 3 * (β ^ 4 / 24))‖ ≤ 2 * L ^ 5 * |ξ| ^ 5 := by
    rw [norm_mul, norm_pow, hnξ]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (show |ξ| ^ 5 * (2 * L ^ 5) = 2 * L ^ 5 * |ξ| ^ 5 by ring)
    have hξ3 : |ξ| ^ 3 ≤ 1 := pow_le_one₀ hξ0 hξ
    have hξ2' : |ξ| ^ 2 ≤ 1 := hξ2.trans hξ
    have hL3 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    have hL4 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    have n1 : ‖α * β ^ 2 / 2‖ ≤ L ^ 3 / 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_two]
      have := mul_le_mul hα (pow_le_pow_left₀ (norm_nonneg _) hβ 2) (by positivity) (by linarith)
      linarith [show L * L ^ 2 = L ^ 3 by ring]
    have n2 : ‖α ^ 3 * β / 6‖ ≤ L ^ 4 / 6 := by
      rw [norm_div, norm_mul, norm_pow]
      have := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα 3) hβ (norm_nonneg _) (by positivity)
      rw [show ‖(6 : ℂ)‖ = 6 by norm_num]
      linarith [show L ^ 3 * L = L ^ 4 by ring]
    have n3 : ‖(ξ : ℂ) * (β ^ 3 / 6 + α ^ 2 * β ^ 2 / 4)‖ ≤ L ^ 3 / 6 + L ^ 4 / 4 := by
      rw [norm_mul, hnξ]
      have h3 : ‖β ^ 3 / 6‖ ≤ L ^ 3 / 6 := by
        rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
        have := pow_le_pow_left₀ (norm_nonneg _) hβ 3
        linarith
      have h4 : ‖α ^ 2 * β ^ 2 / 4‖ ≤ L ^ 4 / 4 := by
        rw [norm_div, norm_mul, norm_pow, norm_pow, show ‖(4 : ℂ)‖ = 4 by norm_num]
        have := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα 2)
          (pow_le_pow_left₀ (norm_nonneg _) hβ 2) (by positivity) (by positivity)
        linarith [show L ^ 2 * L ^ 2 = L ^ 4 by ring]
      have := (norm_add_le _ _).trans (add_le_add h3 h4)
      calc |ξ| * _ ≤ 1 * (L ^ 3 / 6 + L ^ 4 / 4) :=
            mul_le_mul hξ this (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have n4 : ‖(ξ : ℂ) ^ 2 * (α * β ^ 3 / 6)‖ ≤ L ^ 4 / 6 := by
      rw [norm_mul, norm_pow, hnξ, norm_div, norm_mul, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
      have := mul_le_mul hα (pow_le_pow_left₀ (norm_nonneg _) hβ 3) (by positivity) (by linarith)
      have h' : ‖α‖ * ‖β‖ ^ 3 / 6 ≤ L ^ 4 / 6 := by linarith [show L * L ^ 3 = L ^ 4 by ring]
      calc |ξ| ^ 2 * _ ≤ 1 * (L ^ 4 / 6) := mul_le_mul hξ2' h' (by positivity) zero_le_one
        _ = _ := one_mul _
    have n5 : ‖(ξ : ℂ) ^ 3 * (β ^ 4 / 24)‖ ≤ L ^ 4 / 24 := by
      rw [norm_mul, norm_pow, hnξ, norm_div, norm_pow, show ‖(24 : ℂ)‖ = 24 by norm_num]
      have := pow_le_pow_left₀ (norm_nonneg _) hβ 4
      have h' : ‖β‖ ^ 4 / 24 ≤ L ^ 4 / 24 := by linarith
      calc |ξ| ^ 3 * _ ≤ 1 * (L ^ 4 / 24) := mul_le_mul hξ3 h' (by positivity) zero_le_one
        _ = _ := one_mul _
    have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)) n4))
      n5)
    have hL5 : 0 ≤ L ^ 5 := by positivity
    linarith
  calc ‖Complex.exp z - hermQuartic α β ξ‖ =
      ‖(Complex.exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)) +
        (∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ) - hermQuartic α β ξ)‖ := by ring_nf
    _ ≤ 32 * L ^ 5 * |ξ| ^ 5 + 2 * L ^ 5 * |ξ| ^ 5 :=
        (norm_add_le _ _).trans (add_le_add hb' (hsum ▸ hR))
    _ = 34 * L ^ 5 * |ξ| ^ 5 := by ring

/-- One coefficient of a polynomial that is `O(ξ⁵)` vanishes. -/
theorem coef_eq_zero_of_le {b : ℂ} {w : ℝ → ℂ} {n : ℕ} (hn : n + 1 ≤ 5) {B W ξ₀ : ℝ}
    (hξ₀ : 0 < ξ₀) (hξ₁ : ξ₀ ≤ 1) (hw : ∀ ξ, 0 < ξ → ξ ≤ ξ₀ → ‖w ξ‖ ≤ W)
    (h : ∀ ξ, 0 < ξ → ξ ≤ ξ₀ → ‖b * (ξ : ℂ) ^ n + (ξ : ℂ) ^ (n + 1) * w ξ‖ ≤ B * ξ ^ 5) :
    b = 0 := by
  refine eq_zero_of_norm_le hξ₀ (B := W + B) fun ξ hξ hξle => ?_
  have hξ1 : ξ ≤ 1 := hξle.trans hξ₁
  have hpn : (0 : ℝ) < ξ ^ n := pow_pos hξ _
  have h5 : ξ ^ 5 ≤ ξ ^ (n + 1) := pow_le_pow_of_le_one hξ.le hξ1 hn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hw ξ hξ hξle)
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (h ξ hξ hξle)
    exact nonneg_of_mul_nonneg_left this (pow_pos hξ 5)
  have hnξ : ‖(ξ : ℂ)‖ = ξ := by rw [Complex.norm_real, Real.norm_of_nonneg hξ.le]
  have key : ‖b‖ * ξ ^ n ≤ (W + B) * ξ ^ (n + 1) := by
    have e : b * (ξ : ℂ) ^ n = (b * (ξ : ℂ) ^ n + (ξ : ℂ) ^ (n + 1) * w ξ) -
        (ξ : ℂ) ^ (n + 1) * w ξ := by ring
    have h1 := norm_sub_le (b * (ξ : ℂ) ^ n + (ξ : ℂ) ^ (n + 1) * w ξ) ((ξ : ℂ) ^ (n + 1) * w ξ)
    rw [← e, norm_mul, norm_pow, hnξ] at h1
    rw [norm_mul, norm_pow, hnξ] at h1
    nlinarith [h ξ hξ hξle, hw ξ hξ hξle, pow_pos hξ (n + 1)]
  have : ‖b‖ * ξ ^ n ≤ ((W + B) * ξ) * ξ ^ n := by
    calc ‖b‖ * ξ ^ n ≤ (W + B) * ξ ^ (n + 1) := key
      _ = ((W + B) * ξ) * ξ ^ n := by ring
  exact le_of_mul_le_mul_right this hpn

end Taylor

section Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The second and fourth Hermite moments vanish.** If `∫_A exp(iξD + ξ²Q/2) = ∫_A 1` for all
real `ξ`, with `D`, `Q` bounded on `A`, then `∫_A (Q/2 − D²/2) = 0` and
`∫_A (D⁴/24 − D²Q/4 + Q²/8) = 0`. -/
theorem setIntegral_hermite [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {D Q : Ω → ℝ} (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ) {K : ℝ}
    (hK : 1 ≤ K) (hb : ∀ ω ∈ A, |D ω| ≤ K ∧ |Q ω| ≤ K)
    (h : ∀ ξ : ℝ, ∫ ω in A, Complex.exp (I * D ω * ξ + ((Q ω / 2 : ℝ) : ℂ) * ξ ^ 2) ∂μ =
      ∫ ω in A, (1 : ℂ) ∂μ) :
    ∫ ω in A, (Q ω / 2 - D ω ^ 2 / 2) ∂μ = 0 ∧
      ∫ ω in A, (D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8) ∂μ = 0 := by
  set α : Ω → ℂ := fun ω => I * D ω with hα
  set β : Ω → ℂ := fun ω => ((Q ω / 2 : ℝ) : ℂ) with hβ
  have hαm : AEStronglyMeasurable α μ :=
    aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hD)
  have hβm : AEStronglyMeasurable β μ :=
    (by fun_prop : Continuous fun x : ℝ => ((x / 2 : ℝ) : ℂ)).comp_aestronglyMeasurable hQ
  have hcm : ∀ F : ℂ × ℂ → ℂ, Continuous F →
      AEStronglyMeasurable (fun ω => F (α ω, β ω)) μ := fun F hF =>
    hF.comp_aestronglyMeasurable (hαm.prodMk hβm)
  have hαb : ∀ ω ∈ A, ‖α ω‖ ≤ K := fun ω hω => by
    rw [hα, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (hb ω hω).1
  have hβb : ∀ ω ∈ A, ‖β ω‖ ≤ K := fun ω hω => by
    rw [hβ, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have := (hb ω hω).2; linarith [abs_nonneg (Q ω)]
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hi : ∀ {f : Ω → ℂ}, AEStronglyMeasurable f μ → ∀ C : ℝ, (∀ ω ∈ A, ‖f ω‖ ≤ C) →
      IntegrableOn f A μ := fun hf C hC => integrableOn_of_bound hA hf C hC
  set c1 : Ω → ℂ := α
  set c2 : Ω → ℂ := fun ω => β ω + α ω ^ 2 / 2
  set c3 : Ω → ℂ := fun ω => α ω * β ω + α ω ^ 3 / 6
  set c4 : Ω → ℂ := fun ω => β ω ^ 2 / 2 + α ω ^ 2 * β ω / 2 + α ω ^ 4 / 24
  have hc1 : IntegrableOn c1 A μ := hi hαm K hαb
  have hc2 : IntegrableOn c2 A μ := hi (hcm (fun p => p.2 + p.1 ^ 2 / 2) (by fun_prop))
    (K + K ^ 2 / 2)
    fun ω hω => by
      refine (norm_add_le _ _).trans (add_le_add (hβb ω hω) ?_)
      rw [norm_div, norm_pow, Complex.norm_two]
      have := pow_le_pow_left₀ (norm_nonneg _) (hαb ω hω) 2; linarith
  have hc3 : IntegrableOn c3 A μ := hi (hcm (fun p => p.1 * p.2 + p.1 ^ 3 / 6) (by fun_prop))
    (K ^ 2 + K ^ 3 / 6) fun ω hω => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, sq]
        exact mul_le_mul (hαb ω hω) (hβb ω hω) (norm_nonneg _) hK0
      · rw [norm_div, norm_pow, show ‖(6 : ℂ)‖ = 6 by norm_num]
        have := pow_le_pow_left₀ (norm_nonneg _) (hαb ω hω) 3; linarith
  have hc4 : IntegrableOn c4 A μ :=
    hi (hcm (fun p => p.2 ^ 2 / 2 + p.1 ^ 2 * p.2 / 2 + p.1 ^ 4 / 24) (by fun_prop))
    (K ^ 2 / 2 + K ^ 3 / 2 + K ^ 4 / 24) fun ω hω => by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_div, norm_pow, Complex.norm_two]
        have := pow_le_pow_left₀ (norm_nonneg _) (hβb ω hω) 2; linarith
      · rw [norm_div, norm_mul, norm_pow, Complex.norm_two]
        have := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hαb ω hω) 2) (hβb ω hω)
          (norm_nonneg _) (by positivity)
        linarith [show K ^ 2 * K = K ^ 3 by ring]
      · rw [norm_div, norm_pow, show ‖(24 : ℂ)‖ = 24 by norm_num]
        have := pow_le_pow_left₀ (norm_nonneg _) (hαb ω hω) 4; linarith
  set b1 := ∫ ω in A, c1 ω ∂μ
  set b2 := ∫ ω in A, c2 ω ∂μ
  set b3 := ∫ ω in A, c3 ω ∂μ
  set b4 := ∫ ω in A, c4 ω ∂μ
  set ξ₀ : ℝ := 1 / (2 * K) with hξ₀
  have hξ₀p : 0 < ξ₀ := by positivity
  have hξ₀1 : ξ₀ ≤ 1 := by
    rw [hξ₀, div_le_one (by positivity)]; linarith
  set B : ℝ := 34 * K ^ 5 * μ.real A with hB
  have hpoly : ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ →
      ‖b1 * (ξ : ℂ) + b2 * (ξ : ℂ) ^ 2 + b3 * (ξ : ℂ) ^ 3 + b4 * (ξ : ℂ) ^ 4‖ ≤ B * ξ ^ 5 := by
    intro ξ hξ hξle
    have hξa : |ξ| = ξ := abs_of_pos hξ
    have hξ1 : |ξ| ≤ 1 := by rw [hξa]; exact hξle.trans hξ₀1
    have hξL : 2 * K * |ξ| ≤ 1 := by
      rw [hξa]
      calc 2 * K * ξ ≤ 2 * K * ξ₀ := mul_le_mul_of_nonneg_left hξle (by positivity)
        _ = 1 := by rw [hξ₀]; field_simp
    have hlin : ∫ ω in A, (hermQuartic (α ω) (β ω) ξ - 1) ∂μ =
        b1 * (ξ : ℂ) + b2 * (ξ : ℂ) ^ 2 + b3 * (ξ : ℂ) ^ 3 + b4 * (ξ : ℂ) ^ 4 := by
      have e : (fun ω => hermQuartic (α ω) (β ω) ξ - 1) = fun ω =>
          c1 ω * ξ + c2 ω * (ξ : ℂ) ^ 2 + c3 ω * (ξ : ℂ) ^ 3 + c4 ω * (ξ : ℂ) ^ 4 := by
        funext ω; simp only [hermQuartic, c1, c2, c3, c4]; ring
      have i1 : IntegrableOn (fun ω => c1 ω * (ξ : ℂ)) A μ := hc1.mul_const _
      have i2 : IntegrableOn (fun ω => c2 ω * (ξ : ℂ) ^ 2) A μ := hc2.mul_const _
      have i3 : IntegrableOn (fun ω => c3 ω * (ξ : ℂ) ^ 3) A μ := hc3.mul_const _
      have i4 : IntegrableOn (fun ω => c4 ω * (ξ : ℂ) ^ 4) A μ := hc4.mul_const _
      have i12 : IntegrableOn (fun ω => c1 ω * (ξ : ℂ) + c2 ω * (ξ : ℂ) ^ 2) A μ := i1.add i2
      have i123 : IntegrableOn (fun ω => c1 ω * (ξ : ℂ) + c2 ω * (ξ : ℂ) ^ 2 +
        c3 ω * (ξ : ℂ) ^ 3) A μ := i12.add i3
      rw [e, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
        integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
    have hexp : ∀ ω, Complex.exp (I * D ω * ξ + ((Q ω / 2 : ℝ) : ℂ) * ξ ^ 2) =
        Complex.exp (α ω * ξ + β ω * ξ ^ 2) := fun ω => rfl
    have hqi : IntegrableOn (fun ω => hermQuartic (α ω) (β ω) ξ) A μ := by
      have e : (fun ω => hermQuartic (α ω) (β ω) ξ) = fun ω =>
          1 + (c1 ω * ξ + c2 ω * (ξ : ℂ) ^ 2 + c3 ω * (ξ : ℂ) ^ 3 + c4 ω * (ξ : ℂ) ^ 4) := by
        funext ω; simp only [hermQuartic, c1, c2, c3, c4]; ring
      rw [e]
      exact (integrableOn_const (by finiteness)).add
        ((((hc1.mul_const _).add (hc2.mul_const _)).add (hc3.mul_const _)).add (hc4.mul_const _))
    have hei : IntegrableOn (fun ω => Complex.exp (α ω * ξ + β ω * ξ ^ 2)) A μ :=
      hi (Complex.continuous_exp.comp_aestronglyMeasurable
        ((hαm.mul_const _).add (hβm.mul_const _))) (Real.exp (2 * K)) fun ω hω => by
        refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (α ω), norm_mul (β ω), norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hξ2 : |ξ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hξ1
        nlinarith [mul_le_mul (hαb ω hω) hξ1 (abs_nonneg _) hK0,
          mul_le_mul (hβb ω hω) hξ2 (by positivity) hK0, norm_nonneg (α ω), norm_nonneg (β ω)]
    rw [← hlin, integral_sub hqi (integrableOn_const (by finiteness)), ← h ξ,
      ← integral_sub hqi hei]
    refine (norm_setIntegral_le_of_norm_le_const_ae (C := 34 * K ^ 5 * |ξ| ^ 5)
      (measure_lt_top μ A) (ae_restrict_of_forall_mem hA fun ω hω => ?_)).trans (le_of_eq ?_)
    · rw [norm_sub_rev]
      exact norm_exp_quartic_sub_le hK (hαb ω hω) (hβb ω hω) hξ1 hξL
    · rw [hB, hξa]; ring
  have hP : ∀ ξ : ℝ, (b1 * (ξ : ℂ) + b2 * (ξ : ℂ) ^ 2 + b3 * (ξ : ℂ) ^ 3 + b4 * (ξ : ℂ) ^ 4) =
      b1 * (ξ : ℂ) ^ 1 + (ξ : ℂ) ^ (1 + 1) * (b2 + b3 * ξ + b4 * ξ ^ 2) := fun ξ => by ring
  have hz1 : b1 = 0 := coef_eq_zero_of_le (n := 1) (by norm_num) hξ₀p hξ₀1
    (W := ‖b2‖ + ‖b3‖ + ‖b4‖) (w := fun ξ => b2 + b3 * ξ + b4 * (ξ : ℂ) ^ 2)
    (fun ξ hξ hξle => by
      have hξ1 : ξ ≤ 1 := hξle.trans hξ₀1
      have hn : ‖(ξ : ℂ)‖ = ξ := by rw [Complex.norm_real, Real.norm_of_nonneg hξ.le]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
      · rw [norm_mul, hn]; exact mul_le_of_le_one_right (norm_nonneg _) hξ1
      · rw [norm_mul, norm_pow, hn]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hξ.le hξ1))
    (fun ξ hξ hξle => by rw [← hP]; exact hpoly ξ hξ hξle)
  have hz2 : b2 = 0 := coef_eq_zero_of_le (n := 2) (by norm_num) hξ₀p hξ₀1
    (W := ‖b3‖ + ‖b4‖) (w := fun ξ => b3 + b4 * ξ) (fun ξ hξ hξle => by
      have hn : ‖(ξ : ℂ)‖ = ξ := by rw [Complex.norm_real, Real.norm_of_nonneg hξ.le]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, hn]; exact mul_le_of_le_one_right (norm_nonneg _) (hξle.trans hξ₀1))
    (fun ξ hξ hξle => by
      have := hpoly ξ hξ hξle
      rw [hz1] at this
      convert this using 2; ring)
  have hz3 : b3 = 0 := coef_eq_zero_of_le (n := 3) (by norm_num) hξ₀p hξ₀1
    (W := ‖b4‖) (w := fun _ => b4) (fun _ _ _ => le_rfl)
    (fun ξ hξ hξle => by
      have := hpoly ξ hξ hξle
      rw [hz1, hz2] at this
      convert this using 2; ring)
  have hz4 : b4 = 0 := coef_eq_zero_of_le (n := 4) (by norm_num) hξ₀p hξ₀1
    (W := 0) (w := fun _ => 0) (fun _ _ _ => by simp)
    (fun ξ hξ hξle => by
      have := hpoly ξ hξ hξle
      rw [hz1, hz2, hz3] at this
      convert this using 2; ring)
  have hI4 : I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have e2 : ∀ ω, c2 ω = ((Q ω / 2 - D ω ^ 2 / 2 : ℝ) : ℂ) := fun ω => by
    show ((Q ω / 2 : ℝ) : ℂ) + (I * (D ω : ℂ)) ^ 2 / 2 = _
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have e4 : ∀ ω, c4 ω = ((D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8 : ℝ) : ℂ) := fun ω => by
    show ((Q ω / 2 : ℝ) : ℂ) ^ 2 / 2 + (I * (D ω : ℂ)) ^ 2 * ((Q ω / 2 : ℝ) : ℂ) / 2 +
      (I * (D ω : ℂ)) ^ 4 / 24 = _
    rw [mul_pow, mul_pow, Complex.I_sq, hI4]; push_cast; ring
  constructor
  · have := hz2
    simp only [b2, e2, integral_ofReal] at this
    exact_mod_cast this
  · have := hz4
    simp only [b4, e4, integral_ofReal] at this
    exact_mod_cast this

/-- **The fourth moment of an increment** (IG.tex: sub-Gaussian increments): under the hypotheses
of `setIntegral_hermite`, if `0 ≤ Q ≤ c` on `A` then `∫_A D⁴ ≤ 6c² μ(A)`. -/
theorem setIntegral_fourth_le [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {D Q : Ω → ℝ} (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ) {K c : ℝ}
    (hK : 1 ≤ K) (hb : ∀ ω ∈ A, |D ω| ≤ K ∧ |Q ω| ≤ K) (hc : 0 ≤ c)
    (hQc : ∀ ω ∈ A, 0 ≤ Q ω ∧ Q ω ≤ c)
    (h : ∀ ξ : ℝ, ∫ ω in A, Complex.exp (I * D ω * ξ + ((Q ω / 2 : ℝ) : ℂ) * ξ ^ 2) ∂μ =
      ∫ ω in A, (1 : ℂ) ∂μ) :
    ∫ ω in A, D ω ^ 4 ∂μ ≤ 6 * c ^ 2 * μ.real A := by
  obtain ⟨hF, hE⟩ := setIntegral_hermite hA hD hQ hK hb h
  have hcm : ∀ F : ℝ × ℝ → ℝ, Continuous F → ∀ C : ℝ, (∀ ω ∈ A, ‖F (D ω, Q ω)‖ ≤ C) →
      IntegrableOn (fun ω => F (D ω, Q ω)) A μ := fun F hF C hC =>
    integrableOn_of_bound hA (hF.comp_aestronglyMeasurable (hD.prodMk hQ)) C hC
  have hbd : ∀ ω ∈ A, |D ω| ≤ K ∧ |Q ω| ≤ K := hb
  have bD : ∀ ω ∈ A, D ω ^ 2 ≤ K ^ 2 := fun ω hω => by
    have := (hbd ω hω).1; nlinarith [abs_nonneg (D ω), sq_abs (D ω)]
  have bQ : ∀ ω ∈ A, Q ω ^ 2 ≤ K ^ 2 := fun ω hω => by
    have := (hbd ω hω).2; nlinarith [abs_nonneg (Q ω), sq_abs (Q ω)]
  have iE : IntegrableOn (fun ω => D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8) A μ :=
    hcm (fun p => p.1 ^ 4 / 24 - p.1 ^ 2 * p.2 / 4 + p.2 ^ 2 / 8) (by fun_prop) (3 * K ^ 4)
      fun ω hω => by
      rw [Real.norm_eq_abs]
      have h1 := bD ω hω; have h2 := bQ ω hω; have h3 := (hbd ω hω).2
      have hK2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
      have hK3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
      have hD4 : D ω ^ 4 ≤ K ^ 4 := by
        calc D ω ^ 4 = (D ω ^ 2) ^ 2 := by ring
          _ ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ = K ^ 4 := by ring
      have a1 : |D ω ^ 4 / 24| ≤ K ^ 4 := by
        rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg (D ω ^ 2)]
      have a2 : |D ω ^ 2 * Q ω / 4| ≤ K ^ 4 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by norm_num : (0:ℝ) < 4)]
        have := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
        linarith [show K ^ 2 * K = K ^ 3 by ring, sq_nonneg (D ω), abs_nonneg (Q ω),
          mul_nonneg (sq_nonneg (D ω)) (abs_nonneg (Q ω))]
      have a3 : |Q ω ^ 2 / 8| ≤ K ^ 4 := by
        rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg (Q ω)]
      calc |D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8|
          ≤ |D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4| + |Q ω ^ 2 / 8| := abs_add_le _ _
        _ ≤ |D ω ^ 4 / 24| + |D ω ^ 2 * Q ω / 4| + |Q ω ^ 2 / 8| := by
          gcongr; exact abs_sub _ _
        _ ≤ 3 * K ^ 4 := by linarith
  have iF : IntegrableOn (fun ω => Q ω / 2 - D ω ^ 2 / 2) A μ :=
    hcm (fun p => p.2 / 2 - p.1 ^ 2 / 2) (by fun_prop) (K + K ^ 2) fun ω hω => by
      rw [Real.norm_eq_abs, abs_le]
      have h1 := bD ω hω; have h3 := abs_le.1 (hbd ω hω).2
      constructor <;> nlinarith [sq_nonneg (D ω)]
  have iD : IntegrableOn (fun ω => D ω ^ 4) A μ :=
    hcm (fun p => p.1 ^ 4) (by fun_prop) (K ^ 4) fun ω hω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := bD ω hω
      calc D ω ^ 4 = (D ω ^ 2) ^ 2 := by ring
        _ ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = K ^ 4 := by ring
  have iC : IntegrableOn (fun _ : Ω => 6 * c ^ 2) A μ := integrableOn_const (by finiteness)
  have iR : IntegrableOn (fun ω => 24 * (D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8) +
      6 * c ^ 2 - 12 * c * (Q ω / 2 - D ω ^ 2 / 2)) A μ :=
    ((iE.const_mul 24).add iC).sub (iF.const_mul (12 * c))
  refine (setIntegral_mono_on iD iR hA fun ω hω => ?_).trans (le_of_eq ?_)
  · obtain ⟨hq0, hqc⟩ := hQc ω hω
    nlinarith [mul_le_mul_of_nonneg_left hqc (sq_nonneg (D ω)), sq_nonneg (Q ω)]
  · have i1 : IntegrableOn (fun ω => 24 * (D ω ^ 4 / 24 - D ω ^ 2 * Q ω / 4 + Q ω ^ 2 / 8) +
        6 * c ^ 2) A μ := (iE.const_mul 24).add iC
    rw [integral_sub i1 (iF.const_mul (12 * c)), integral_add (iE.const_mul 24) iC,
      integral_const_mul (24 : ℝ), integral_const_mul (12 * c), hE, hF, setIntegral_const,
      smul_eq_mul]
    ring

end Moment

end IGBlueprint.Lib.N21_3
