import IGBlueprint.Lib.N4_5L

/-!
# Node 42.1: conditional Gaussian characters

General facts on conditional characteristic functions used for the outward program:

* `condExp_down`: a conditional expectation that is a function known for a smaller σ-algebra is the
  conditional expectation given the smaller one.
* `mean_of_char`: if `E[cis (t X) | 𝒢] = charGaussian (t J) (t² v)` for every real `t`, then
  `J = E[X | 𝒢]`.
* `char_limit`: Gaussian conditional characters pass to `L²` limits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

variable {Ω : Type*} {𝒢 𝓗 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_cis : Measurable cis :=
  Complex.measurable_exp.comp (Complex.measurable_ofReal.mul_const _)

theorem continuous_cis : Continuous cis := by
  unfold cis; fun_prop

theorem integrable_cis [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    Integrable (fun ω => cis (X ω)) P :=
  Integrable.of_bound (continuous_cis.comp_aestronglyMeasurable hX) 1
    (Eventually.of_forall fun _ => norm_cis_le _)

theorem cis_eq (u : ℝ) : cis u = Complex.exp (Complex.I * (u : ℂ)) := by
  unfold cis; rw [mul_comm]

theorem cis_add (u v : ℝ) : cis (u + v) = cis u * cis v := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

theorem charGaussian_eq (m v : ℝ) :
    charGaussian m v = cis m * ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  unfold charGaussian cis
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Conditioning down to a σ-algebra that knows the answer.** -/
theorem condExp_down {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure P] (h1 : 𝒢 ≤ 𝓗) (h2 : 𝓗 ≤ mΩ) {f g : Ω → E} (hg : AEStronglyMeasurable[𝒢] g P) (h : P[f | 𝓗] =ᵐ[P] g) :
    P[f | 𝒢] =ᵐ[P] g := by
  have hgi : Integrable g P := integrable_condExp.congr h
  refine (condExp_condExp_of_le h1 h2).symm.trans ((condExp_congr_ae h).trans ?_)
  exact condExp_of_aestronglyMeasurable' (h1.trans h2) hg hgi

theorem norm_cis_sub_one_le (u : ℝ) : ‖cis u - 1‖ ≤ |u| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u)
  rw [cis_eq]
  simpa using h

/-- **The mean of a conditional Gaussian character.** -/
theorem mean_of_char [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {X J v : Ω → ℝ}
    (hX : Integrable X P)
    (h : ∀ t : ℝ, P[fun ω => cis (t * X ω) | 𝒢] =ᵐ[P]
      fun ω => charGaussian (t * J ω) (t ^ 2 * v ω)) :
    J =ᵐ[P] P[X | 𝒢] := by
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 < s n := fun n => Nat.one_div_pos_of_nat
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hst' : Tendsto s atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hst, Eventually.of_forall fun n => (hs0 n).ne'⟩
  -- the difference quotients
  set D : ℕ → Ω → ℂ := fun n ω => ((s n)⁻¹ : ℝ) • (cis (s n * X ω) - 1) with hD
  have hXm := hX.aestronglyMeasurable
  have hDm : ∀ n, AEStronglyMeasurable (D n) P := fun n => by
    have h1 := (continuous_cis.comp_aestronglyMeasurable (hXm.const_mul (s n))).sub
      (aestronglyMeasurable_const (b := (1 : ℂ)))
    exact h1.const_smul ((s n)⁻¹ : ℝ)
  have hder : ∀ a : ℝ, Tendsto (fun n => ((s n)⁻¹ : ℝ) • (cis (s n * a) - 1)) atTop
      (𝓝 ((a : ℂ) * Complex.I)) := by
    intro a
    have h1 : HasDerivAt (fun x : ℝ => cis (x * a)) ((a : ℂ) * Complex.I) 0 := by
      have h2 : HasDerivAt (fun x : ℝ => (((x * a : ℝ) : ℂ) * Complex.I)) ((a : ℂ) * Complex.I) 0 := by
        have h3 : HasDerivAt (fun x : ℝ => x * a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
        exact h3.ofReal_comp.mul_const _
      have h4 := h2.cexp
      simpa [cis] using h4
    have h5 := h1.tendsto_slope_zero.comp hst'
    refine h5.congr fun n => ?_
    simp [cis]
  have hlim : Tendsto (fun n => ∫ ω, ‖D n ω - (X ω : ℂ) * Complex.I‖ ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => ‖D n ω - (X ω : ℂ) * Complex.I‖) (f := fun _ => (0 : ℝ))
      (fun ω => |X ω| + |X ω|)
      (fun n => ((hDm n).sub ((Complex.continuous_ofReal.comp_aestronglyMeasurable hXm).mul_const _)).norm)
      (hX.abs.add hX.abs) (fun n => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · simpa using this
    · rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · simp only [hD, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hs0 n)]
        refine (mul_le_mul_of_nonneg_left (norm_cis_sub_one_le _) (inv_nonneg.2 (hs0 n).le)).trans ?_
        rw [abs_mul, abs_of_pos (hs0 n), ← mul_assoc, inv_mul_cancel₀ (hs0 n).ne', one_mul]
      · simp
    · have h1 := (hder (X ω)).sub_const ((X ω : ℂ) * Complex.I)
      rw [sub_self] at h1
      have h2 := h1.norm
      rw [norm_zero] at h2
      exact h2
  have hXI : Integrable (fun ω => (X ω : ℂ) * Complex.I) P := hX.ofReal.mul_const _
  have hDi : ∀ n, Integrable (D n) P := fun n => by
    have h1 := (integrable_cis (hXm.const_mul (s n))).sub (integrable_const (1 : ℂ))
    exact h1.smul ((s n)⁻¹ : ℝ)
  -- the conditional expectations of the quotients converge in `L¹`
  have hc1 : TendstoInMeasure P (fun n => P[D n | 𝒢]) atTop P[fun ω => (X ω : ℂ) * Complex.I | 𝒢] := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (stronglyMeasurable_condExp.mono h𝒢).aestronglyMeasurable)
      (stronglyMeasurable_condExp.mono h𝒢).aestronglyMeasurable ?_
    have hle : ∀ n, eLpNorm (P[D n | 𝒢] - P[fun ω => (X ω : ℂ) * Complex.I | 𝒢]) 1 P ≤
        ENNReal.ofReal (∫ ω, ‖D n ω - (X ω : ℂ) * Complex.I‖ ∂P) := fun n => by
      have e := condExp_sub (hDi n) hXI 𝒢
      rw [← eLpNorm_congr_ae e]
      refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
      have e2 := ofReal_integral_norm_eq_lintegral_enorm ((hDi n).sub hXI)
      rw [eLpNorm_one_eq_lintegral_enorm, ← e2]
      exact le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := (ENNReal.continuous_ofReal.tendsto _).comp hlim
    rw [ENNReal.ofReal_zero] at this
    exact this
  obtain ⟨ns, hns, hae⟩ := hc1.exists_seq_tendsto_ae
  -- the conditional expectations of the quotients from the characters
  have hval : ∀ n, P[D n | 𝒢] =ᵐ[P] fun ω => ((s n)⁻¹ : ℝ) •
      (charGaussian (s n * J ω) ((s n) ^ 2 * v ω) - 1) := fun n => by
    have h1 : P[D n | 𝒢] =ᵐ[P] ((s n)⁻¹ : ℝ) • P[fun ω => cis (s n * X ω) - 1 | 𝒢] :=
      condExp_smul ((s n)⁻¹ : ℝ) (fun ω => cis (s n * X ω) - 1) 𝒢
    have h2 := condExp_sub (m := 𝒢) (integrable_cis (hXm.const_mul (s n)))
      (integrable_const (1 : ℂ))
    have h3 : P[fun _ : Ω => (1 : ℂ) | 𝒢] = fun _ => 1 := condExp_const h𝒢 1
    filter_upwards [h1, h2, h (s n)] with ω a1 a2 a3
    rw [a1, Pi.smul_apply]
    have a4 : P[fun ω => cis (s n * X ω) - 1 | 𝒢] ω = _ := a2
    rw [a4, Pi.sub_apply, a3, h3]
  have hre : P[fun ω => (X ω : ℂ) * Complex.I | 𝒢] =ᵐ[P] fun ω => ((P[X | 𝒢] ω : ℝ) : ℂ) * Complex.I := by
    have h1 := ContinuousLinearMap.comp_condExp_comm (m := 𝒢) hX
      ((Complex.ofRealCLM).smulRight Complex.I : ℝ →L[ℝ] ℂ)
    exact h1.symm
  filter_upwards [hae, ae_all_iff.2 hval, hre] with ω h1 h2 h3
  have hR : Tendsto (fun n => ((s n)⁻¹ : ℝ) • (charGaussian (s n * J ω) ((s n) ^ 2 * v ω) - 1)) atTop
      (𝓝 ((J ω : ℂ) * Complex.I)) := by
    have h4 : HasDerivAt (fun x : ℝ => charGaussian (x * J ω) (x ^ 2 * v ω)) ((J ω : ℂ) * Complex.I) 0 := by
      have h5 : HasDerivAt (fun x : ℝ => Complex.I * ((x * J ω : ℝ) : ℂ) - ((x ^ 2 * v ω : ℝ) : ℂ) / 2)
          (Complex.I * (J ω : ℂ) - ((0 : ℝ) : ℂ) / 2) 0 := by
        have h6 : HasDerivAt (fun x : ℝ => x * J ω) (J ω) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (J ω)
        have h7 : HasDerivAt (fun x : ℝ => x ^ 2 * v ω) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ω)
        exact (h6.ofReal_comp.const_mul _).sub (h7.ofReal_comp.div_const 2)
      have h8 := h5.cexp
      simpa [charGaussian, mul_comm] using h8
    have h9 := h4.tendsto_slope_zero.comp hst'
    refine h9.congr fun n => ?_
    simp [charGaussian]
  have h10 := tendsto_nhds_unique (h1.congr fun n => h2 (ns n)) (hR.comp hns.tendsto_atTop)
  rw [h3] at h10
  have h11 := mul_right_cancel₀ Complex.I_ne_zero h10
  exact_mod_cast h11.symm

/-- **Gaussian conditional characters pass to `L²` limits.** -/
theorem char_limit [IsFiniteMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {X : ℕ → Ω → ℝ}
    {X' : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P) (hX' : MemLp X' 2 P)
    (hL : Tendsto (fun n => eLpNorm (X n - X') 2 P) atTop (𝓝 0)) {v : ℕ → Ω → ℝ} {v' : Ω → ℝ}
    (hv : ∀ᵐ ω ∂P, Tendsto (fun n => v n ω) atTop (𝓝 (v' ω)))
    (h : ∀ n, P[fun ω => cis (X n ω) | 𝒢] =ᵐ[P] fun ω => charGaussian (P[X n | 𝒢] ω) (v n ω)) :
    P[fun ω => cis (X' ω) | 𝒢] =ᵐ[P] fun ω => charGaussian (P[X' | 𝒢] ω) (v' ω) := by
  have hXi : ∀ n, Integrable (X n) P := fun n => (hX n).integrable one_le_two
  have hXi' : Integrable X' P := hX'.integrable one_le_two
  have hmeas : ∀ {f : Ω → ℝ}, AEStronglyMeasurable (P[f | 𝒢]) P := fun {f} =>
    (stronglyMeasurable_condExp.mono h𝒢).aestronglyMeasurable
  have hmeas' : ∀ {f : Ω → ℂ}, AEStronglyMeasurable (P[f | 𝒢]) P := fun {f} =>
    (stronglyMeasurable_condExp.mono h𝒢).aestronglyMeasurable
  have h1L : Tendsto (fun n => eLpNorm (X n - X') 1 P) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (X n - X') 1 P ≤
        eLpNorm (X n - X') 2 P * P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := fun n =>
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((hX n).aestronglyMeasurable.sub hX'.aestronglyMeasurable)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := ENNReal.Tendsto.mul_const (b := P univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
      hL (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)))
    simpa using this
  -- the means converge in measure
  have hm : TendstoInMeasure P (fun n => P[X n | 𝒢]) atTop P[X' | 𝒢] := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => hmeas) hmeas ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1L (fun _ => zero_le)
      fun n => ?_
    show eLpNorm (P[X n | 𝒢] - P[X' | 𝒢]) 1 P ≤ _
    rw [← eLpNorm_congr_ae (condExp_sub (hXi n) hXi' 𝒢)]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  -- the characters converge in measure
  have hc : TendstoInMeasure P (fun n => P[fun ω => cis (X n ω) | 𝒢]) atTop
      P[fun ω => cis (X' ω) | 𝒢] := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => hmeas') hmeas' ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1L (fun _ => zero_le)
      fun n => ?_
    show eLpNorm (P[fun ω => cis (X n ω) | 𝒢] - P[fun ω => cis (X' ω) | 𝒢]) 1 P ≤ _
    rw [← eLpNorm_congr_ae (condExp_sub (integrable_cis (hX n).aestronglyMeasurable)
      (integrable_cis hX'.aestronglyMeasurable) 𝒢)]
    refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (eLpNorm_mono fun ω => ?_)
    have e : cis (X n ω) - cis (X' ω) = cis (X' ω) * (cis (X n ω - X' ω) - 1) := by
      rw [mul_sub, ← cis_add, mul_one]; congr 2; ring
    simp only [Pi.sub_apply]
    rw [e, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_cis_le _)).trans ?_
    exact norm_cis_sub_one_le _
  obtain ⟨n1, hn1, h1⟩ := hm.exists_seq_tendsto_ae
  obtain ⟨n2, hn2, h2⟩ := (hc.comp hn1.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h1, h2, hv, ae_all_iff.2 h] with ω a1 a2 a3 a4
  have t1 : Tendsto (fun j => (P[X (n1 (n2 j)) | 𝒢] ω, v (n1 (n2 j)) ω)) atTop
      (𝓝 (P[X' | 𝒢] ω, v' ω)) :=
    (a1.comp hn2.tendsto_atTop).prodMk_nhds (a3.comp (hn1.comp hn2).tendsto_atTop)
  have t2 := (continuous_charGaussian.tendsto (P[X' | 𝒢] ω, v' ω)).comp t1
  exact tendsto_nhds_unique (a2.congr fun j => a4 _) t2

end IGBlueprint.Lib.N42_1Fin
