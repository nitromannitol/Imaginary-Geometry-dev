import IGBlueprint.Lib.N44_2FinKnw

/-!
# Node 48.3, `StageStep`: the fourth moment without an a priori bound

`fourth_free`: if `∫_E exp(ilD + Q l²/2) = P(E)` for every `l`, with `0 ≤ Q ≤ c`, then `∫_E D⁴ ≤ 8 c² P(E)`. No bound for `D` is assumed.
`Kn.fourth'`: the fourth moment of the difference of two conditional means.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_2Fin

/-- The two scalar inequalities behind the fourth moment. -/
theorem scalar_four (x u : ℝ) (hu : 0 ≤ u) :
    2 * (1 - Real.cos x) ^ 2 ≤ 4 * (1 - Real.cos x * Real.exp u) - (1 - Real.cos (2 * x) * Real.exp (4 * u)) + 2 * x ^ 2 * (Real.exp (4 * u) - 1) := by
  have h1 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have h2 : 1 ≤ Real.exp u := Real.one_le_exp hu
  have h3 : Real.exp (4 * u) = Real.exp u ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h5 : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have h6 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h7 : 1 - (2 * x) ^ 2 / 2 ≤ Real.cos (2 * x) := Real.one_sub_sq_div_two_le_cos
  set y := Real.exp u
  set k := Real.cos x
  rw [h3]
  have h8 : 0 ≤ y ^ 4 - 1 := by nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y - 1), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg y)]
  have h9 : 4 * (y - 1) ≤ y ^ 4 - 1 := by nlinarith [sq_nonneg (y ^ 2 - 1), sq_nonneg (y - 1)]
  have h10 : (1 - Real.cos (2 * x)) * (y ^ 4 - 1) ≤ 2 * x ^ 2 * (y ^ 4 - 1) := mul_le_mul_of_nonneg_right (by linarith) h8
  have h11 : 0 ≤ (1 - k) * (y - 1) := mul_nonneg (by linarith) (by linarith)
  rw [h1] at h10 ⊢
  nlinarith

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem fatou_lim [IsFiniteMeasure μ] {F : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℕ → ℝ} {B : ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) μ) (h0 : ∀ n ω, 0 ≤ F n ω)
    (hi : ∀ n, Integrable (F n) μ) (hb : ∀ n, ∫ ω, F n ω ∂μ ≤ b n) (hB : Tendsto b atTop (𝓝 B))
    (hl : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal B := by
  have h1 := lintegral_liminf_le' (μ := μ) (f := fun n ω => ENNReal.ofReal (F n ω)) (u := atTop) fun n => (hF n).aemeasurable.ennreal_ofReal
  have h2 : ∀ ω, liminf (fun n => ENNReal.ofReal (F n ω)) atTop = ENNReal.ofReal (f ω) := fun ω => (ENNReal.tendsto_ofReal (hl ω)).liminf_eq
  simp only [h2] at h1
  refine h1.trans ?_
  rw [← (ENNReal.tendsto_ofReal hB).liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
  exact ENNReal.ofReal_le_ofReal (hb n)

/-- The scales. -/
def sc (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem sc_pos (n : ℕ) : 0 < sc n := by unfold sc; positivity
theorem sc_lim : Tendsto sc atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (sc_pos n).ne'⟩

/-- The second order of the cosine at `0`. -/
theorem cos_lim (d : ℝ) : Tendsto (fun l : ℝ => (1 - Real.cos (l * d)) / l ^ 2) (𝓝[≠] 0) (𝓝 (d ^ 2 / 2)) := by
  have h1 : Tendsto (fun l : ℝ => (d / 2 * Real.sinc (l * (d / 2))) ^ 2 * 2) (𝓝[≠] 0) (𝓝 (d ^ 2 / 2)) := by
    have h2 : Continuous fun l : ℝ => (d / 2 * Real.sinc (l * (d / 2))) ^ 2 * 2 := by have := Real.continuous_sinc; fun_prop
    have h3 := h2.tendsto 0
    rw [zero_mul, Real.sinc_zero, show (d / 2 * 1) ^ 2 * 2 = d ^ 2 / 2 by ring] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl0 : l ≠ 0 := hl
  by_cases hd : d = 0
  · simp [hd]
  have h4 : l * (d / 2) ≠ 0 := mul_ne_zero hl0 (by simpa using hd)
  rw [Real.sinc_of_ne_zero h4, show l * d = 2 * (l * (d / 2)) by ring, Real.cos_two_mul, Real.cos_sq']
  field_simp
  ring

/-- `(e^{al²} - 1) / l² → a`. -/
theorem exp_lim (a : ℝ) : Tendsto (fun l : ℝ => (Real.exp (a * l ^ 2) - 1) / l ^ 2) (𝓝[≠] 0) (𝓝 a) := by
  have h1 : HasDerivAt (fun y => Real.exp (a * y)) a 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul a).exp
    simpa using this
  have h2 := h1.tendsto_slope
  have h3 : Tendsto (fun l : ℝ => l ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun l : ℝ => l ^ 2 := by fun_prop
      have h4 := this.tendsto 0
      rw [zero_pow two_ne_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l hl using pow_ne_zero 2 hl
  refine (h2.comp h3).congr fun l => ?_
  simp only [Function.comp, slope_def_field, sub_zero, mul_zero, Real.exp_zero]

section
variable [IsFiniteMeasure μ] {D Q : Ω → ℝ} {c : ℝ}

omit [IsFiniteMeasure μ] in
theorem cm (hD : AEStronglyMeasurable D μ) (l : ℝ) : AEStronglyMeasurable (fun ω => Real.cos (l * D ω)) μ :=
  Real.continuous_cos.comp_aestronglyMeasurable (hD.const_mul l)

omit [IsFiniteMeasure μ] in
theorem eb (hQc : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ c) (l : ℝ) : ∀ᵐ ω ∂μ, 1 ≤ Real.exp (Q ω / 2 * l ^ 2) ∧ Real.exp (Q ω / 2 * l ^ 2) ≤ Real.exp (c / 2 * l ^ 2) := hQc.mono fun ω h =>
    ⟨Real.one_le_exp (mul_nonneg (by linarith [h.1]) (sq_nonneg l)), Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith [h.2]) (sq_nonneg l))⟩

theorem i1 (hD : AEStronglyMeasurable D μ) (l : ℝ) : Integrable (fun ω => Real.cos (l * D ω)) μ :=
  Integrable.of_bound (cm hD l) 1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

theorem ice (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ) (hQc : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ c) (l : ℝ) :
    Integrable (fun ω => Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2)) μ := by
  have hem : AEStronglyMeasurable (fun ω => Real.exp (Q ω / 2 * l ^ 2)) μ := by
    have : Continuous fun x : ℝ => Real.exp (x / 2 * l ^ 2) := by fun_prop
    exact this.comp_aestronglyMeasurable hQ
  have hie : Integrable (fun ω => Real.exp (Q ω / 2 * l ^ 2)) μ :=
    Integrable.of_bound hem (Real.exp (c / 2 * l ^ 2)) ((eb hQc l).mono fun ω h => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact h.2)
  exact hie.bdd_mul (cm hD l) (c := 1) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- The real part of the identity. -/
theorem cos_id (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ) (hQc : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ c)
    (hid : ∀ l : ℝ, ∫ ω, Complex.exp (Complex.I * (D ω : ℂ) * l + ((Q ω / 2 : ℝ) : ℂ) * l ^ 2) ∂μ = μ.real univ) (l : ℝ) :
    ∫ ω, Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2) ∂μ = μ.real univ := by
  have hre : ∀ (l : ℝ) ω, (Complex.exp (Complex.I * (D ω : ℂ) * l + ((Q ω / 2 : ℝ) : ℂ) * l ^ 2)).re = Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2) := fun l ω => by
    rw [Complex.exp_re, mul_comm]
    congr 1
    · congr 1
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, ← Complex.ofReal_pow]
      ring
    · congr 1
      simp only [Complex.add_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, ← Complex.ofReal_pow]
      ring
  have hint : Integrable (fun ω => Complex.exp (Complex.I * (D ω : ℂ) * l + ((Q ω / 2 : ℝ) : ℂ) * l ^ 2)) μ := by
    have h1 : Continuous fun q : ℝ × ℝ => Complex.exp (Complex.I * (q.1 : ℂ) * l + ((q.2 / 2 : ℝ) : ℂ) * l ^ 2) := by fun_prop
    refine Integrable.of_bound (N21_3.aestronglyMeasurable_comp_pair hD hQ h1) (Real.exp (c / 2 * l ^ 2)) ((eb hQc l).mono fun ω h => ?_)
    rw [Complex.norm_exp]
    refine (Real.exp_le_exp.2 (le_of_eq ?_)).trans h.2
    simp only [Complex.add_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, ← Complex.ofReal_pow]
    ring
  have h2 := congrArg Complex.re (hid l)
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hint] at h2
  rw [← h2]
  exact integral_congr_ae (ae_of_all _ fun ω => (hre l ω).symm)

/-- The second moment. -/
theorem second_free (hc : 0 ≤ c) (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ) (hQc : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ c)
    (hcos : ∀ l : ℝ, ∫ ω, Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2) ∂μ = μ.real univ) :
    Integrable (fun ω => D ω ^ 2) μ ∧ ∫ ω, D ω ^ 2 ∂μ ≤ c * μ.real univ := by
  have hcm := cm hD
  have hi1 := i1 hD
  have hice := ice hD hQ hQc
  have heb := eb hQc
  set m := μ.real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hc1 : ∫ _ω : Ω, (1:ℝ) ∂μ = m := by simp [hm]
  -- the second moment
  have h2 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2 / 2) ∂μ ≤ ENNReal.ofReal (c / 2 * m) := by
    refine fatou_lim (F := fun n ω => (1 - Real.cos (sc n * D ω)) / sc n ^ 2) (b := fun n => (Real.exp (c / 2 * sc n ^ 2) - 1) / sc n ^ 2 * m)
      (fun n => ((aestronglyMeasurable_const.sub (hcm _)).aemeasurable.div_const _).aestronglyMeasurable) (fun n ω => div_nonneg (by linarith [Real.cos_le_one (sc n * D ω)]) (sq_nonneg _))
      (fun n => ((integrable_const _).sub (hi1 _)).div_const _) (fun n => ?_) (((exp_lim _).comp sc_lim).mul_const m) fun ω => (cos_lim _).comp sc_lim
    rw [integral_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h3 : ∫ ω, (1 - Real.cos (sc n * D ω)) ∂μ ≤ ∫ ω, (Real.exp (c / 2 * sc n ^ 2) - Real.cos (sc n * D ω) * Real.exp (Q ω / 2 * sc n ^ 2)) ∂μ := by
      refine integral_mono_ae ((integrable_const _).sub (hi1 _)) ((integrable_const _).sub (hice _)) ((heb (sc n)).mono fun ω h => ?_)
      have := Real.cos_le_one (sc n * D ω)
      show 1 - _ ≤ _ - _ * _
      nlinarith [h.1, h.2]
    refine h3.trans (le_of_eq ?_)
    rw [integral_sub (integrable_const _) (hice _), hcos, integral_const, smul_eq_mul]
    simp only [← hm]; ring
  have hD2 : Integrable (fun ω => D ω ^ 2) μ := by
    have h3 : Integrable (fun ω => D ω ^ 2 / 2) μ := by
      refine ⟨((hD.aemeasurable.pow_const 2).div_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => by positivity)]
      exact h2.trans_lt ENNReal.ofReal_lt_top
    simpa using h3.mul_const 2
  have hD2b : ∫ ω, D ω ^ 2 ∂μ ≤ c * m := by
    have h3 : ∫ ω, D ω ^ 2 / 2 ∂μ ≤ c / 2 * m := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hD2.div_const 2) (ae_of_all _ fun ω => by positivity)] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    rw [integral_div] at h3; linarith
  exact ⟨hD2, hD2b⟩

/-- **The fourth moment.** -/
theorem fourth_free (hc : 0 ≤ c) (hD : AEStronglyMeasurable D μ) (hQ : AEStronglyMeasurable Q μ)
    (hQc : ∀ᵐ ω ∂μ, 0 ≤ Q ω ∧ Q ω ≤ c)
    (hid : ∀ l : ℝ, ∫ ω, Complex.exp (Complex.I * (D ω : ℂ) * l + ((Q ω / 2 : ℝ) : ℂ) * l ^ 2) ∂μ = μ.real univ) :
    ∫⁻ ω, ENNReal.ofReal (D ω ^ 4) ∂μ ≤ ENNReal.ofReal (8 * c ^ 2 * μ.real univ) := by
  have hcos := cos_id hD hQ hQc hid
  have hcm := cm hD
  have hice := ice hD hQ hQc
  have heb := eb hQc
  obtain ⟨hD2, hD2b⟩ := second_free hc hD hQ hQc hcos
  set m := μ.real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hc1 : ∫ _ω : Ω, (1:ℝ) ∂μ = m := by simp [hm]
  -- the fourth moment
  have h4 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 4 / 2) ∂μ ≤ ENNReal.ofReal (2 * (2 * c) * (c * m)) := by
    refine fatou_lim (F := fun n ω => 2 * ((1 - Real.cos (sc n * D ω)) / sc n ^ 2) ^ 2)
      (b := fun n => 2 * ((Real.exp (2 * c * sc n ^ 2) - 1) / sc n ^ 2) * (c * m))
      (fun n => (((((aestronglyMeasurable_const.sub (hcm _)).aemeasurable.div_const _).pow_const 2).const_mul 2).aestronglyMeasurable)) (fun n ω => by positivity)
      (fun n => ?_) (fun n => ?_) ((((exp_lim _).comp sc_lim).const_mul 2).mul_const _) fun ω => ?_
    · refine Integrable.of_bound ((((((aestronglyMeasurable_const.sub (hcm _)).aemeasurable.div_const _).pow_const 2).const_mul 2).aestronglyMeasurable)) (2 * (2 / sc n ^ 2) ^ 2) (ae_of_all _ fun ω => ?_)
      have h5 := Real.cos_le_one (sc n * D ω)
      have h6 := Real.neg_one_le_cos (sc n * D ω)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by linarith) (sq_nonneg _)) (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) 2) zero_le_two
    · set l := sc n
      have hl : 0 < l := sc_pos n
      have h5 : ∀ᵐ ω ∂μ, 2 * (1 - Real.cos (l * D ω)) ^ 2 ≤ 4 * (1 - Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2)) -
          (1 - Real.cos (2 * l * D ω) * Real.exp (Q ω / 2 * (2 * l) ^ 2)) + 2 * l ^ 2 * (Real.exp (2 * c * l ^ 2) - 1) * D ω ^ 2 := by
        filter_upwards [heb (2 * l), hQc] with ω h6 h7
        have h8 := scalar_four (l * D ω) (Q ω / 2 * l ^ 2) (mul_nonneg (by linarith [h7.1]) (sq_nonneg l))
        have e1 : 4 * (Q ω / 2 * l ^ 2) = Q ω / 2 * (2 * l) ^ 2 := by ring
        have e2 : c / 2 * (2 * l) ^ 2 = 2 * c * l ^ 2 := by ring
        rw [e1, ← mul_assoc 2 l] at h8
        rw [e2] at h6
        have h9 : 2 * (l * D ω) ^ 2 * (Real.exp (Q ω / 2 * (2 * l) ^ 2) - 1) ≤ 2 * (l * D ω) ^ 2 * (Real.exp (2 * c * l ^ 2) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith [h6.2]) (by positivity)
        linarith [show 2 * (l * D ω) ^ 2 * (Real.exp (2 * c * l ^ 2) - 1) = 2 * l ^ 2 * (Real.exp (2 * c * l ^ 2) - 1) * D ω ^ 2 by ring]
      have i1 : Integrable (fun ω => 4 * (1 - Real.cos (l * D ω) * Real.exp (Q ω / 2 * l ^ 2))) μ := ((integrable_const (1:ℝ)).sub (hice l)).const_mul 4
      have i2 : Integrable (fun ω => 1 - Real.cos (2 * l * D ω) * Real.exp (Q ω / 2 * (2 * l) ^ 2)) μ := (integrable_const (1:ℝ)).sub (hice (2 * l))
      have i3 := hD2.const_mul (2 * l ^ 2 * (Real.exp (2 * c * l ^ 2) - 1))
      have h6 : ∫ ω, 2 * (1 - Real.cos (l * D ω)) ^ 2 ∂μ ≤ 2 * l ^ 2 * (Real.exp (2 * c * l ^ 2) - 1) * (c * m) := by
        refine (integral_mono_ae ?_ ((i1.sub i2).add i3) h5).trans ?_
        · refine Integrable.of_bound (((aestronglyMeasurable_const.sub (hcm _)).pow 2).const_mul 2) (2 * 2 ^ 2) (ae_of_all _ fun ω => ?_)
          have h5 := Real.cos_le_one (l * D ω)
          have h6 := Real.neg_one_le_cos (l * D ω)
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) zero_le_two
        · rw [integral_add' (i1.sub i2) i3, integral_sub' i1 i2, integral_const_mul, integral_sub (integrable_const _) (hice _),
            integral_sub (integrable_const _) (hice _), hcos, hcos, hc1, integral_const_mul, sub_self, mul_zero, sub_zero, zero_add]
          exact mul_le_mul_of_nonneg_left hD2b (mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp (by positivity))))
      have e : ∀ ω, 2 * ((1 - Real.cos (l * D ω)) / l ^ 2) ^ 2 = 2 * (1 - Real.cos (l * D ω)) ^ 2 / l ^ 4 := fun ω => by field_simp
      simp only [e]
      rw [integral_div, div_le_iff₀ (by positivity)]
      refine h6.trans (le_of_eq ?_)
      field_simp
    · have := (((cos_lim (D ω)).comp sc_lim).pow 2).const_mul 2
      rw [show 2 * (D ω ^ 2 / 2) ^ 2 = D ω ^ 4 / 2 by ring] at this
      exact this
  have e4 : ∀ ω, ENNReal.ofReal (D ω ^ 4) = 2 * ENNReal.ofReal (D ω ^ 4 / 2) := fun ω => by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  simp only [e4]
  rw [lintegral_const_mul' _ _ (by norm_num)]
  refine (mul_le_mul_right h4 2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

end

end IGBlueprint.Lib.N48_3Fin
