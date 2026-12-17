import IGBlueprint.Lib.N21_3Drive

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped Real

/-! # Node 21.3: means and brackets from conditional characters (IG.tex (firstS))

IG.tex 9195-9203: the conditional characters at all real frequencies determine the conditional
mean and its bracket. If for every real `ξ`
`∫_A exp(iξ x₁ − ξ² v₁/2) = ∫_A exp(iξ x₂ − ξ² v₂/2)` on a set `A` where all four functions are
bounded, then `∫_A x₁ = ∫_A x₂` and `∫_A (x₁² + v₁) = ∫_A (x₂² + v₂)`
(`setIntegral_eq_of_charGaussian`): expand to second order at `ξ = 0`
(`norm_charGaussian_sub_le`). Measurability of `x` and `v` follows from that of the characters
(`aestronglyMeasurable_of_charGaussian`): `v = −2 log |Z₁|` and `x = lim n Im Z_{1/n}`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

theorem charGaussian_eq (m w : ℝ) :
    charGaussian m w = Complex.exp (I * (m : ℂ) - (w : ℂ) / 2) := rfl

theorem norm_charGaussian_cm (m w : ℝ) : ‖charGaussian m w‖ = Real.exp (-w / 2) := by
  rw [charGaussian_eq, Complex.norm_exp]
  congr 1
  simp [neg_div]

theorem im_charGaussian (m w : ℝ) :
    (charGaussian m w).im = Real.exp (-w / 2) * Real.sin m := by
  rw [charGaussian_eq, Complex.exp_im]
  congr 1
  · congr 1; simp [neg_div]
  · congr 1; simp

/-- **Second-order expansion of the Gaussian character.** -/
theorem norm_charGaussian_sub_le {ξ x v K : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ K) (hv : |v| ≤ K)
    (hξ1 : |ξ| ≤ 1) (hξK : 2 * K * |ξ| ≤ 1) :
    ‖charGaussian (ξ * x) (ξ ^ 2 * v) -
        (1 + I * ((ξ * x : ℝ) : ℂ) - ((ξ ^ 2 / 2 * (x ^ 2 + v) : ℝ) : ℂ))‖ ≤
      (8 * K ^ 3 + K ^ 2) * |ξ| ^ 3 := by
  set z : ℂ := I * ((ξ * x : ℝ) : ℂ) - ((ξ ^ 2 * v : ℝ) : ℂ) / 2 with hz
  have hcg : charGaussian (ξ * x) (ξ ^ 2 * v) = Complex.exp z := rfl
  have hξ0 := abs_nonneg ξ
  have hξ2 : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
  have h1 : ‖I * ((ξ * x : ℝ) : ℂ)‖ = |ξ| * |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h2 : ‖((ξ ^ 2 * v : ℝ) : ℂ) / 2‖ = |ξ| ^ 2 * |v| / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, Complex.norm_two]
  have hnz : ‖z‖ ≤ 2 * K * |ξ| := by
    calc ‖z‖ ≤ ‖I * ((ξ * x : ℝ) : ℂ)‖ + ‖((ξ ^ 2 * v : ℝ) : ℂ) / 2‖ := norm_sub_le _ _
      _ = |ξ| * |x| + |ξ| ^ 2 * |v| / 2 := by rw [h1, h2]
      _ ≤ 2 * K * |ξ| := by
          have a1 : |ξ| * |x| ≤ |ξ| * K := mul_le_mul_of_nonneg_left hx hξ0
          have a2 : |ξ| ^ 2 * |v| ≤ |ξ| ^ 2 * K := mul_le_mul_of_nonneg_left hv (by positivity)
          have a3 : |ξ| ^ 2 * K ≤ |ξ| * K :=
            mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left hξ0 hξ1) hK
          have a4 : 0 ≤ |ξ| * K := mul_nonneg hξ0 hK
          linarith
  have hb := Complex.exp_bound (x := z) (hnz.trans hξK) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hc : ((Nat.succ 3 : ℕ) : ℝ) * (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℕ))⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  rw [hsum] at hb
  have hb' : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 8 * K ^ 3 * |ξ| ^ 3 := by
    refine hb.trans ?_
    calc ‖z‖ ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * (((Nat.factorial 3 : ℕ) : ℝ) * (3 : ℕ))⁻¹)
        ≤ ‖z‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ (2 * K * |ξ|) ^ 3 := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnz 3
      _ = 8 * K ^ 3 * |ξ| ^ 3 := by ring
  have hpoly : 1 + z + z ^ 2 / 2 - (1 + I * ((ξ * x : ℝ) : ℂ) - ((ξ ^ 2 / 2 * (x ^ 2 + v) : ℝ) : ℂ))
      = -I * ((ξ ^ 3 * x * v / 2 : ℝ) : ℂ) + ((ξ ^ 4 * v ^ 2 / 8 : ℝ) : ℂ) := by
    rw [hz]; push_cast
    linear_combination ((ξ : ℂ) ^ 2 * (x : ℂ) ^ 2 / 2) * Complex.I_sq
  have hp : ‖-I * ((ξ ^ 3 * x * v / 2 : ℝ) : ℂ) + ((ξ ^ 4 * v ^ 2 / 8 : ℝ) : ℂ)‖ ≤
      K ^ 2 * |ξ| ^ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have e1 : |ξ ^ 3 * x * v / 2| = |ξ| ^ 3 * |x| * |v| / 2 := by
      rw [abs_div, abs_mul, abs_mul, abs_pow]; norm_num
    have e2 : |ξ ^ 4 * v ^ 2 / 8| = |ξ| ^ 4 * |v| ^ 2 / 8 := by
      rw [abs_div, abs_mul, abs_pow, abs_pow]; norm_num
    rw [e1, e2]
    have hxv : |x| * |v| ≤ K ^ 2 := by nlinarith [abs_nonneg x, abs_nonneg v]
    have hv2 : |v| ^ 2 ≤ K ^ 2 := by nlinarith [abs_nonneg v]
    have h4 : |ξ| ^ 4 ≤ |ξ| ^ 3 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hξ1
    have hξ3 : 0 ≤ |ξ| ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hxv hξ3, mul_le_mul h4 hv2 (by positivity) hξ3]
  rw [hcg]
  calc ‖Complex.exp z - (1 + I * ((ξ * x : ℝ) : ℂ) - ((ξ ^ 2 / 2 * (x ^ 2 + v) : ℝ) : ℂ))‖
      = ‖(Complex.exp z - (1 + z + z ^ 2 / 2)) + (1 + z + z ^ 2 / 2 -
          (1 + I * ((ξ * x : ℝ) : ℂ) - ((ξ ^ 2 / 2 * (x ^ 2 + v) : ℝ) : ℂ)))‖ := by ring_nf
    _ ≤ 8 * K ^ 3 * |ξ| ^ 3 + K ^ 2 * |ξ| ^ 3 := by
        refine (norm_add_le _ _).trans (add_le_add hb' ?_); rw [hpoly]; exact hp
    _ = (8 * K ^ 3 + K ^ 2) * |ξ| ^ 3 := by ring

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The mean and the variance are measurable** when the characters are. -/
theorem aestronglyMeasurable_of_charGaussian {x v : Ω → ℝ}
    (hm : ∀ ξ : ℝ, AEStronglyMeasurable (fun ω => charGaussian (ξ * x ω) (ξ ^ 2 * v ω)) μ) :
    AEStronglyMeasurable x μ ∧ AEStronglyMeasurable v μ := by
  constructor
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun (n : ℕ) ω => ((n : ℝ) + 1) *
        (charGaussian (1 / ((n : ℝ) + 1) * x ω) ((1 / ((n : ℝ) + 1)) ^ 2 * v ω)).im)
      (fun n => (continuous_const.mul Complex.continuous_im).comp_aestronglyMeasurable (hm _)) ?_
    refine Eventually.of_forall fun ω => ?_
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
    refine (ht.comp hn).congr fun n => ?_
    simp only [Function.comp_apply, zero_add, smul_eq_mul, im_charGaussian, zero_pow two_ne_zero,
      zero_mul, Real.sin_zero, mul_zero, sub_zero, one_div, inv_inv]
  · have h1 : AEStronglyMeasurable
        (fun ω => -2 * Real.log ‖charGaussian (1 * x ω) (1 ^ 2 * v ω)‖) μ :=
      (aemeasurable_const.mul (Real.measurable_log.comp_aemeasurable
        (hm 1).aemeasurable.norm)).aestronglyMeasurable
    refine h1.congr (Eventually.of_forall fun ω => ?_)
    simp only [norm_charGaussian_cm, Real.log_exp]; ring

theorem integrableOn_of_bound [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hC : ∀ ω ∈ A, ‖f ω‖ ≤ C) : IntegrableOn f A μ :=
  Integrable.of_bound hf.restrict C (ae_restrict_of_forall_mem hA hC)

theorem eq_zero_of_abs_le {D B ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) (h : ∀ ξ, 0 < ξ → ξ ≤ ξ₀ → |D| ≤ B * ξ) :
    D = 0 := by
  by_contra hD
  have hD0 : 0 < |D| := abs_pos.2 hD
  have hB : 0 ≤ B := by
    have := h ξ₀ hξ₀ le_rfl
    by_contra hB; nlinarith [not_le.1 hB]
  set ξ := min ξ₀ (|D| / (2 * (B + 1))) with hξ
  have hξ0 : 0 < ξ := lt_min hξ₀ (by positivity)
  have h1 := h ξ hξ0 (min_le_left _ _)
  have h2 : B * ξ ≤ B * (|D| / (2 * (B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
  have h3 : B * (|D| / (2 * (B + 1))) < |D| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- **Mean and bracket from the characters at all real frequencies** (IG.tex (firstS)). -/
theorem setIntegral_eq_of_charGaussian [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {x₁ v₁ x₂ v₂ : Ω → ℝ} {K : ℝ}
    (hb : ∀ ω ∈ A, |x₁ ω| ≤ K ∧ |v₁ ω| ≤ K ∧ |x₂ ω| ≤ K ∧ |v₂ ω| ≤ K)
    (hm₁ : ∀ ξ : ℝ, AEStronglyMeasurable (fun ω => charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω)) μ)
    (hm₂ : ∀ ξ : ℝ, AEStronglyMeasurable (fun ω => charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω)) μ)
    (heq : ∀ ξ : ℝ, ∫ ω in A, charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω) ∂μ =
      ∫ ω in A, charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω) ∂μ) :
    ∫ ω in A, x₁ ω ∂μ = ∫ ω in A, x₂ ω ∂μ ∧
      ∫ ω in A, (x₁ ω ^ 2 + v₁ ω) ∂μ = ∫ ω in A, (x₂ ω ^ 2 + v₂ ω) ∂μ := by
  set L := max K 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hb' : ∀ ω ∈ A, |x₁ ω| ≤ L ∧ |v₁ ω| ≤ L ∧ |x₂ ω| ≤ L ∧ |v₂ ω| ≤ L := fun ω hω =>
    let h := hb ω hω
    ⟨h.1.trans (le_max_left _ _), h.2.1.trans (le_max_left _ _),
      h.2.2.1.trans (le_max_left _ _), h.2.2.2.trans (le_max_left _ _)⟩
  obtain ⟨hx₁, hv₁⟩ := aestronglyMeasurable_of_charGaussian hm₁
  obtain ⟨hx₂, hv₂⟩ := aestronglyMeasurable_of_charGaussian hm₂
  have hix₁ := integrableOn_of_bound hA hx₁ L fun ω hω => (hb' ω hω).1
  have hix₂ := integrableOn_of_bound hA hx₂ L fun ω hω => (hb' ω hω).2.2.1
  have hq : ∀ ω ∈ A, ‖x₁ ω ^ 2 + v₁ ω‖ ≤ L ^ 2 + L ∧ ‖x₂ ω ^ 2 + v₂ ω‖ ≤ L ^ 2 + L := by
    intro ω hω
    obtain ⟨a1, a2, a3, a4⟩ := hb' ω hω
    refine ⟨(norm_add_le _ _).trans (add_le_add ?_ a2), (norm_add_le _ _).trans (add_le_add ?_ a4)⟩
    · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    · rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) a3 2
  have hiq₁ : IntegrableOn (fun ω => x₁ ω ^ 2 + v₁ ω) A μ :=
    integrableOn_of_bound hA ((hx₁.pow 2).add hv₁) _ fun ω hω => (hq ω hω).1
  have hiq₂ : IntegrableOn (fun ω => x₂ ω ^ 2 + v₂ ω) A μ :=
    integrableOn_of_bound hA ((hx₂.pow 2).add hv₂) _ fun ω hω => (hq ω hω).2
  set D₁ := ∫ ω in A, (x₁ ω - x₂ ω) ∂μ with hD₁
  set D₂ := ∫ ω in A, ((x₁ ω ^ 2 + v₁ ω) - (x₂ ω ^ 2 + v₂ ω)) ∂μ with hD₂
  set C := 8 * L ^ 3 + L ^ 2 with hC
  set ξ₀ := min 1 (1 / (2 * L + 1)) with hξ₀
  have hξ₀0 : 0 < ξ₀ := lt_min one_pos (by positivity)
  have hkey : ∀ ξ, 0 < ξ → ξ ≤ ξ₀ →
      ‖I * (ξ : ℂ) * (D₁ : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) * (D₂ : ℂ)‖ ≤ 2 * C * μ.real A * ξ ^ 3 := by
    intro ξ hξ hξle
    have hξ1 : |ξ| ≤ 1 := by rw [abs_of_pos hξ]; exact hξle.trans (min_le_left _ _)
    have hξK : 2 * L * |ξ| ≤ 1 := by
      rw [abs_of_pos hξ]
      have := hξle.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    let P : (Ω → ℝ) → (Ω → ℝ) → Ω → ℂ := fun x v ω =>
      1 + I * ((ξ * x ω : ℝ) : ℂ) - ((ξ ^ 2 / 2 * (x ω ^ 2 + v ω) : ℝ) : ℂ)
    have hE : ∀ ω ∈ A, ‖(charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω) - P x₂ v₂ ω) -
        (charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω) - P x₁ v₁ ω)‖ ≤ 2 * C * ξ ^ 3 := by
      intro ω hω
      obtain ⟨a1, a2, a3, a4⟩ := hb' ω hω
      have e1 := norm_charGaussian_sub_le hL0 a1 a2 hξ1 hξK
      have e2 := norm_charGaussian_sub_le hL0 a3 a4 hξ1 hξK
      rw [abs_of_pos hξ] at e1 e2
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ C * ξ ^ 3 + C * ξ ^ 3 := add_le_add e2 e1
        _ = 2 * C * ξ ^ 3 := by ring
    have hmP : ∀ x v : Ω → ℝ, AEStronglyMeasurable x μ → AEStronglyMeasurable v μ →
        AEStronglyMeasurable (P x v) μ := by
      intro x v hx hv
      exact (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.mul hx)))).sub
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.mul ((hx.pow 2).add hv)))
    have hgb : ∀ (x v : Ω → ℝ), (∀ ω ∈ A, |v ω| ≤ L) →
        ∀ ω ∈ A, ‖charGaussian (ξ * x ω) (ξ ^ 2 * v ω)‖ ≤ Real.exp (ξ ^ 2 * L / 2) := by
      intro x v hv ω hω
      rw [norm_charGaussian_cm, Real.exp_le_exp]
      have := (abs_le.1 (hv ω hω)).1
      nlinarith [sq_nonneg ξ]
    have hig₁ := integrableOn_of_bound hA (hm₁ ξ) _ (hgb x₁ v₁ fun ω hω => (hb' ω hω).2.1)
    have hig₂ := integrableOn_of_bound hA (hm₂ ξ) _ (hgb x₂ v₂ fun ω hω => (hb' ω hω).2.2.2)
    have hiP : ∀ x v : Ω → ℝ, IntegrableOn x A μ → IntegrableOn (fun ω => x ω ^ 2 + v ω) A μ →
        IntegrableOn (P x v) A μ := by
      intro x v hx hq
      have a1 : IntegrableOn (fun ω => I * ((ξ * x ω : ℝ) : ℂ)) A μ :=
        IntegrableOn.congr_fun (Integrable.const_mul hx.ofReal (I * (ξ : ℂ)))
          (fun ω _ => by simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring) hA
      have a2 : IntegrableOn (fun ω => ((ξ ^ 2 / 2 * (x ω ^ 2 + v ω) : ℝ) : ℂ)) A μ :=
        IntegrableOn.congr_fun (Integrable.const_mul hq.ofReal ((ξ ^ 2 / 2 : ℝ) : ℂ))
          (fun ω _ => by simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring) hA
      exact ((integrableOn_const (measure_lt_top μ A).ne).add a1).sub a2
    have hiP₁ := hiP x₁ v₁ hix₁ hiq₁
    have hiP₂ := hiP x₂ v₂ hix₂ hiq₂
    have hΦ : I * (ξ : ℂ) * (D₁ : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) * (D₂ : ℂ) =
        ∫ ω in A, ((charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω) - P x₂ v₂ ω) -
          (charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω) - P x₁ v₁ ω)) ∂μ := by
      have i1 : IntegrableOn (fun ω => charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω) - P x₂ v₂ ω) A μ :=
        hig₂.sub hiP₂
      have i2 : IntegrableOn (fun ω => charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω) - P x₁ v₁ ω) A μ :=
        hig₁.sub hiP₁
      have i3 : IntegrableOn (fun ω => charGaussian (ξ * x₂ ω) (ξ ^ 2 * v₂ ω)) A μ := hig₂
      have i4 : IntegrableOn (fun ω => charGaussian (ξ * x₁ ω) (ξ ^ 2 * v₁ ω)) A μ := hig₁
      rw [integral_sub i1 i2, integral_sub i3 hiP₂, integral_sub i4 hiP₁, heq ξ]
      have hP : ∫ ω in A, P x₁ v₁ ω ∂μ - ∫ ω in A, P x₂ v₂ ω ∂μ =
          ∫ ω in A, (I * (ξ : ℂ) * ((x₁ ω - x₂ ω : ℝ) : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) *
            (((x₁ ω ^ 2 + v₁ ω) - (x₂ ω ^ 2 + v₂ ω) : ℝ) : ℂ)) ∂μ := by
        rw [← integral_sub hiP₁ hiP₂]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [P]; push_cast; ring
      have hlin : ∫ ω in A, (I * (ξ : ℂ) * ((x₁ ω - x₂ ω : ℝ) : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) *
            (((x₁ ω ^ 2 + v₁ ω) - (x₂ ω ^ 2 + v₂ ω) : ℝ) : ℂ)) ∂μ =
          I * (ξ : ℂ) * (D₁ : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) * (D₂ : ℂ) := by
        rw [integral_sub ((hix₁.sub hix₂).ofReal.const_mul _) ((hiq₁.sub hiq₂).ofReal.const_mul _),
          integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
      rw [← hlin, ← hP]; ring
    rw [hΦ]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A) hE).trans (le_of_eq ?_)
    ring
  have hD1 : D₁ = 0 := by
    refine eq_zero_of_abs_le (B := 2 * C * μ.real A) hξ₀0 fun ξ hξ hξle => ?_
    have h := (Complex.abs_im_le_norm _).trans (hkey ξ hξ hξle)
    have him : (I * (ξ : ℂ) * (D₁ : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) * (D₂ : ℂ)).im = ξ * D₁ := by
      simp [sq]
    rw [him, abs_mul, abs_of_pos hξ] at h
    have hξ1 : ξ ≤ 1 := hξle.trans (min_le_left _ _)
    have hC0 : 0 ≤ 2 * C * μ.real A := by positivity
    have : ξ * |D₁| ≤ ξ * (2 * C * μ.real A * ξ) := by
      calc ξ * |D₁| ≤ 2 * C * μ.real A * ξ ^ 3 := h
        _ ≤ ξ * (2 * C * μ.real A * ξ) := by
          have : ξ ^ 3 ≤ ξ ^ 2 := by
            rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hξ1
          nlinarith
    exact le_of_mul_le_mul_left this hξ
  have hD2 : D₂ = 0 := by
    refine eq_zero_of_abs_le (B := 4 * C * μ.real A) hξ₀0 fun ξ hξ hξle => ?_
    have h := (Complex.abs_re_le_norm _).trans (hkey ξ hξ hξle)
    have hre : (I * (ξ : ℂ) * (D₁ : ℂ) - ((ξ ^ 2 / 2 : ℝ) : ℂ) * (D₂ : ℂ)).re =
        -(ξ ^ 2 / 2 * D₂) := by
      simp [sq]
    rw [hre, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ξ ^ 2 / 2)] at h
    have : ξ ^ 2 * |D₂| ≤ ξ ^ 2 * (4 * C * μ.real A * ξ) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  constructor
  · rw [← sub_eq_zero, ← integral_sub hix₁ hix₂]; exact hD1
  · rw [← sub_eq_zero, ← integral_sub hiq₁ hiq₂]; exact hD2

/-- First-order expansion of `exp(ξ(i x − c) − ξ² v/2)`. -/
theorem norm_exp_first_sub_le {ξ x v c K : ℝ} (hK : 0 ≤ K) (hx : |x| ≤ K) (hv : |v| ≤ K)
    (hc : |c| ≤ K) (hξ1 : |ξ| ≤ 1) (hξK : 3 * K * |ξ| ≤ 1) :
    ‖Complex.exp ((ξ : ℂ) * (I * x - c) - ((ξ ^ 2 * v / 2 : ℝ) : ℂ)) - (1 + (ξ : ℂ) * (I * x - c))‖
      ≤ (9 * K ^ 2 + K) * |ξ| ^ 2 := by
  set y : ℂ := (ξ : ℂ) * (I * x - c) with hy
  set z : ℂ := y - ((ξ ^ 2 * v / 2 : ℝ) : ℂ) with hz
  have hξ0 := abs_nonneg ξ
  have hny : ‖y‖ ≤ 2 * K * |ξ| := by
    rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖I * (x : ℂ) - (c : ℂ)‖ ≤ 2 * K := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    nlinarith
  have hnv : ‖((ξ ^ 2 * v / 2 : ℝ) : ℂ)‖ ≤ K * |ξ| ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow]
    have : |ξ| ^ 2 * |v| ≤ |ξ| ^ 2 * K := mul_le_mul_of_nonneg_left hv (by positivity)
    norm_num; nlinarith [sq_nonneg |ξ|]
  have hξ2 : |ξ| ^ 2 ≤ |ξ| := by rw [sq]; exact mul_le_of_le_one_left hξ0 hξ1
  have hnz : ‖z‖ ≤ 3 * K * |ξ| := by
    refine (norm_sub_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hξ2 hK]
  have hb := Complex.exp_bound (x := z) (hnz.trans hξK) (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ) = 1 + z := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hb' : ‖Complex.exp z - (1 + z)‖ ≤ 9 * K ^ 2 * |ξ| ^ 2 := by
    refine hb.trans ?_
    have hc' : ((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℕ))⁻¹ ≤ 1 := by
      norm_num [Nat.factorial]
    calc ‖z‖ ^ 2 * (((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℕ))⁻¹)
        ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hc' (by positivity)
      _ ≤ (3 * K * |ξ|) ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnz 2
      _ = 9 * K ^ 2 * |ξ| ^ 2 := by ring
  calc ‖Complex.exp z - (1 + y)‖ = ‖(Complex.exp z - (1 + z)) - ((ξ ^ 2 * v / 2 : ℝ) : ℂ)‖ := by
        rw [hz]; ring_nf
    _ ≤ 9 * K ^ 2 * |ξ| ^ 2 + K * |ξ| ^ 2 := (norm_sub_le _ _).trans (add_le_add hb' hnv)
    _ = (9 * K ^ 2 + K) * |ξ| ^ 2 := by ring

theorem eq_zero_of_norm_le {D : ℂ} {B ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    (h : ∀ ξ, 0 < ξ → ξ ≤ ξ₀ → ‖D‖ ≤ B * ξ) : D = 0 := by
  have : ‖D‖ = 0 := eq_zero_of_abs_le hξ₀ fun ξ hξ hξle => by
    rw [abs_of_nonneg (norm_nonneg D)]; exact h ξ hξ hξle
  exact norm_eq_zero.1 this

/-- **First-order extraction with a weight** (IG.tex: `d⟨Z_f, N⟩`): if for every real `ξ`
`∫_A w₁ exp(ξ(i x₁ − c₁) − ξ² v₁/2) = ∫_A w₂ exp(ξ(i x₂ − c₂) − ξ² v₂/2)` with all data bounded
on `A`, then `∫_A w₁ (i x₁ − c₁) = ∫_A w₂ (i x₂ − c₂)`. -/
theorem setIntegral_first_eq [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {w : Fin 2 → Ω → ℂ} {x v c : Fin 2 → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, ∀ ω ∈ A, ‖w i ω‖ ≤ K ∧ |x i ω| ≤ K ∧ |v i ω| ≤ K ∧ |c i ω| ≤ K)
    (hm : ∀ i, AEStronglyMeasurable (w i) μ ∧ AEStronglyMeasurable (x i) μ ∧
      AEStronglyMeasurable (v i) μ ∧ AEStronglyMeasurable (c i) μ)
    (heq : ∀ ξ : ℝ, ∫ ω in A, w 1 ω * Complex.exp ((ξ : ℂ) * (I * x 1 ω - c 1 ω) -
        ((ξ ^ 2 * v 1 ω / 2 : ℝ) : ℂ)) ∂μ =
      ∫ ω in A, w 0 ω * Complex.exp ((ξ : ℂ) * (I * x 0 ω - c 0 ω) -
        ((ξ ^ 2 * v 0 ω / 2 : ℝ) : ℂ)) ∂μ) :
    ∫ ω in A, w 1 ω * (I * x 1 ω - c 1 ω) ∂μ =
      ∫ ω in A, w 0 ω * (I * x 0 ω - c 0 ω) ∂μ := by
  have hmY : ∀ i, AEStronglyMeasurable (fun ω => I * (x i ω : ℂ) - (c i ω : ℂ)) μ := fun i =>
    (aestronglyMeasurable_const.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm i).2.1)).sub
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hm i).2.2.2)
  have hnY : ∀ i, ∀ ω ∈ A, ‖I * (x i ω : ℂ) - (c i ω : ℂ)‖ ≤ 2 * K := fun i ω hω => by
    obtain ⟨-, a2, -, a4⟩ := hb i ω hω
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  have hiw : ∀ i, IntegrableOn (w i) A μ := fun i =>
    integrableOn_of_bound hA (hm i).1 K fun ω hω => (hb i ω hω).1
  have hiwY : ∀ i, IntegrableOn (fun ω => w i ω * (I * (x i ω : ℂ) - (c i ω : ℂ))) A μ :=
    fun i => integrableOn_of_bound hA ((hm i).1.mul (hmY i)) (K * (2 * K)) fun ω hω => by
      rw [norm_mul]
      exact mul_le_mul (hb i ω hω).1 (hnY i ω hω) (norm_nonneg _) hK
  set E : ℝ → Fin 2 → Ω → ℂ := fun ξ i ω => w i ω * (Complex.exp ((ξ : ℂ) *
    (I * x i ω - c i ω) - ((ξ ^ 2 * v i ω / 2 : ℝ) : ℂ)) - (1 + (ξ : ℂ) * (I * x i ω - c i ω)))
    with hE
  have h0 := heq 0
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Complex.ofReal_zero, sub_zero, Complex.exp_zero,
    mul_one] at h0
  set ξ₀ := min 1 (1 / (3 * K + 1)) with hξ₀
  have hξ₀0 : 0 < ξ₀ := lt_min one_pos (by positivity)
  set D := ∫ ω in A, w 1 ω * (I * x 1 ω - c 1 ω) ∂μ -
    ∫ ω in A, w 0 ω * (I * x 0 ω - c 0 ω) ∂μ with hD
  refine sub_eq_zero.1 (eq_zero_of_norm_le (B := 2 * (K * (9 * K ^ 2 + K)) * μ.real A) hξ₀0
    fun ξ hξ hξle => ?_)
  have hξ1 : |ξ| ≤ 1 := by rw [abs_of_pos hξ]; exact hξle.trans (min_le_left _ _)
  have hξK : 3 * K * |ξ| ≤ 1 := by
    rw [abs_of_pos hξ]
    have := hξle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  have hEb : ∀ i, ∀ ω ∈ A, ‖E ξ i ω‖ ≤ K * (9 * K ^ 2 + K) * ξ ^ 2 := fun i ω hω => by
    obtain ⟨a1, a2, a3, a4⟩ := hb i ω hω
    have := norm_exp_first_sub_le hK a2 a3 a4 hξ1 hξK
    rw [sq_abs] at this
    simp only [hE, norm_mul]
    rw [mul_assoc]
    exact mul_le_mul a1 this (norm_nonneg _) hK
  have hmexp : ∀ i, AEStronglyMeasurable (fun ω => w i ω * Complex.exp ((ξ : ℂ) *
      (I * x i ω - c i ω) - ((ξ ^ 2 * v i ω / 2 : ℝ) : ℂ))) μ := fun i =>
    (hm i).1.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.mul (hmY i)).sub
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((continuous_id.div_const (2 : ℝ)).comp_aestronglyMeasurable
          ((hm i).2.2.1.const_mul (ξ ^ 2))))))
  have hiE : ∀ i, IntegrableOn (E ξ i) A μ := fun i =>
    integrableOn_of_bound hA (((hm i).1.mul ((Complex.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.mul (hmY i)).sub
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_id.div_const (2 : ℝ)).comp_aestronglyMeasurable
          ((hm i).2.2.1.const_mul (ξ ^ 2)))))).sub
      (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul (hmY i)))))) _ (hEb i)
  have hsplit : ∀ i, ∫ ω in A, w i ω * Complex.exp ((ξ : ℂ) * (I * x i ω - c i ω) -
      ((ξ ^ 2 * v i ω / 2 : ℝ) : ℂ)) ∂μ = ∫ ω in A, w i ω ∂μ +
        (ξ : ℂ) * ∫ ω in A, w i ω * (I * x i ω - c i ω) ∂μ + ∫ ω in A, E ξ i ω ∂μ := by
    intro i
    have hc : ∫ ω in A, w i ω * Complex.exp ((ξ : ℂ) * (I * x i ω - c i ω) -
        ((ξ ^ 2 * v i ω / 2 : ℝ) : ℂ)) ∂μ = ∫ ω in A, ((w i ω +
          (ξ : ℂ) * (w i ω * (I * x i ω - c i ω))) + E ξ i ω) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => by simp only [hE]; ring)
    have j1 : IntegrableOn (fun ω => (ξ : ℂ) * (w i ω * (I * x i ω - c i ω))) A μ :=
      (hiwY i).const_mul _
    have j2 : IntegrableOn (fun ω => w i ω + (ξ : ℂ) * (w i ω * (I * x i ω - c i ω))) A μ :=
      (hiw i).add j1
    rw [hc, integral_add j2 (hiE i), integral_add (hiw i) j1, integral_const_mul]
  have hkey : (ξ : ℂ) * D = ∫ ω in A, E ξ 0 ω ∂μ - ∫ ω in A, E ξ 1 ω ∂μ := by
    have h1 := heq ξ
    rw [hsplit, hsplit, h0] at h1
    rw [hD]; linear_combination h1
  have hn : ‖(ξ : ℂ) * D‖ ≤ 2 * (K * (9 * K ^ 2 + K) * ξ ^ 2) * μ.real A := by
    rw [hkey, ← integral_sub (hiE 0) (hiE 1)]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A) fun ω hω =>
      (norm_sub_le _ _).trans (add_le_add (hEb 0 ω hω) (hEb 1 ω hω))).trans (le_of_eq ?_)
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hξ] at hn
  have : ξ * ‖D‖ ≤ ξ * (2 * (K * (9 * K ^ 2 + K)) * μ.real A * ξ) := by nlinarith
  exact le_of_mul_le_mul_left this hξ

end Integral

end IGBlueprint.Lib.N21_3
