import MoT.S03A5A

/-!
# 4.C3o, part F: a Gaussian tilt on powers of an integral

For a Gaussian process `Y` with joint measurability and `F = ∫ :e^{Y i}: dm(i)`: `E :e^{Y k}: F^p ≤ e^{p L} E F^p` when `Cov (Y i, Y k) ≤ L` for `m`-almost
every `i` (`LF.tilt`). The integral is not a function of finitely many coordinates. For a bounded integrand all entire moments of the integral
are integrals of means of finite products, hence they agree for two processes with the same finite distributions, and polynomials are dense (`same_law`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S04C3

open MoT.S03A5

variable {Ω Ω' I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace I]

section bounded
variable {P : Measure Ω} [IsProbabilityMeasure P] {m : Measure I} [IsFiniteMeasure m] {U : Ω × I → ℝ} {N : ℝ}

theorem int_mem (hU : Measurable U) (h0 : ∀ x, 0 ≤ U x) (hN : ∀ x, U x ≤ N) (ω : Ω) : ∫ i, U (ω, i) ∂m ∈ Icc 0 (N * m.real univ) := by
  refine ⟨integral_nonneg fun i => h0 _, ?_⟩
  have h := integral_mono (μ := m) (f := fun i => U (ω, i)) (g := fun _ => N)
    (Integrable.of_bound (hU.comp measurable_prodMk_left).aestronglyMeasurable N (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hN _)) (integrable_const _) fun i => hN _
  rwa [integral_const, smul_eq_mul, mul_comm] at h

theorem int_meas (hU : Measurable U) : Measurable fun ω => ∫ i, U (ω, i) ∂m := (hU.stronglyMeasurable.integral_prod_right' (ν := m)).measurable

/-- The entire moments. -/
theorem int_pow (hU : Measurable U) (h0 : ∀ x, 0 ≤ U x) (hN : ∀ x, U x ≤ N) (n : ℕ) :
    ∫ ω, (∫ i, U (ω, i) ∂m) ^ n ∂P = ∫ x : Fin n → I, ∫ ω, ∏ j, U (ω, x j) ∂P ∂(Measure.pi fun _ => m) := by
  have e : ∀ ω, (∫ i, U (ω, i) ∂m) ^ n = ∫ x : Fin n → I, ∏ j, U (ω, x j) ∂(Measure.pi fun _ => m) := fun ω => by
    have := integral_fintype_prod_eq_pow (ι := Fin n) (μ := m) fun i => U (ω, i)
    rw [Fintype.card_fin] at this
    exact this.symm
  simp only [e]
  refine integral_integral_swap (f := fun ω (x : Fin n → I) => ∏ j, U (ω, x j)) (Integrable.of_bound (C := |N| ^ n) ?_ (ae_of_all _ fun z => ?_))
  · refine (Finset.measurable_prod _ fun j _ => ?_).aestronglyMeasurable
    exact hU.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  · show ‖∏ j, U (z.1, z.2 j)‖ ≤ _
    rw [norm_prod]
    have h1 : ∀ j, ‖U (z.1, z.2 j)‖ ≤ |N| := fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact (hN _).trans (le_abs_self N)
    calc ∏ j, ‖U (z.1, z.2 j)‖ ≤ ∏ _j : Fin n, |N| := by gcongr with j _; exact h1 j
      _ = _ := by simp

end bounded

/-- **Two bounded processes with the same finite moments have integrals with the same law.** -/
theorem same_law {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {m : Measure I} [IsFiniteMeasure m]
    {U : Ω × I → ℝ} {U' : Ω' × I → ℝ} {N : ℝ} (hU : Measurable U) (hU' : Measurable U') (h0 : ∀ x, 0 ≤ U x) (h0' : ∀ x, 0 ≤ U' x)
    (hN : ∀ x, U x ≤ N) (hN' : ∀ x, U' x ≤ N) (h : ∀ (n : ℕ) (x : Fin n → I), ∫ ω, ∏ j, U (ω, x j) ∂P = ∫ ω, ∏ j, U' (ω, x j) ∂P')
    {f : ℝ → ℝ} (hf : Continuous f) : ∫ ω, f (∫ i, U (ω, i) ∂m) ∂P = ∫ ω, f (∫ i, U' (ω, i) ∂m) ∂P' := by
  set X := fun ω => ∫ i, U (ω, i) ∂m with hX
  set X' := fun ω => ∫ i, U' (ω, i) ∂m with hX'
  set T := N * m.real univ with hT
  have b := int_mem (m := m) hU h0 hN
  have b' := int_mem (m := m) hU' h0' hN'
  have int : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X → (∀ ω, X ω ∈ Icc 0 T) →
      ∀ g : ℝ → ℝ, Continuous g → Integrable (fun ω => g (X ω)) P := fun {_ _ _ _ X} hm hb g hg => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hg.continuousOn
    exact Integrable.of_bound (hg.measurable.comp hm).aestronglyMeasurable C (ae_of_all _ fun ω => hC _ (hb ω))
  have pw : ∀ n : ℕ, ∫ ω, X ω ^ n ∂P = ∫ ω, X' ω ^ n ∂P' := fun n => by
    rw [int_pow hU h0 hN, int_pow hU' h0' hN']; simp only [h]
  have pol : ∀ p : Polynomial ℝ, ∫ ω, p.eval (X ω) ∂P = ∫ ω, p.eval (X' ω) ∂P' := fun p => by
    simp only [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum _ fun n _ => int (int_meas hU) b (fun x => p.coeff n * x ^ n) (by fun_prop),
      integral_finsetSum _ fun n _ => int (int_meas hU') b' (fun x => p.coeff n * x ^ n) (by fun_prop)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_const_mul, pw]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T f hf.continuousOn (ε / 2) (half_pos hε)
  have near : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}, Measurable X → (∀ ω, X ω ∈ Icc 0 T) →
      |∫ ω, p.eval (X ω) ∂P - ∫ ω, f (X ω) ∂P| ≤ ε / 2 := fun {_ _ P _ X} hm hb => by
    rw [← integral_sub (int hm hb _ p.continuous) (int hm hb _ hf)]
    refine (norm_integral_le_of_norm_le_const (f := fun ω => p.eval (X ω) - f (X ω)) (C := ε / 2) (ae_of_all _ fun ω => (hp _ (hb ω)).le)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  have n1 := near (P := P) (int_meas hU) b
  have n2 := near (P := P') (int_meas hU') b'
  rw [pol] at n1
  rw [Real.dist_eq]
  have := abs_sub_le (∫ ω, f (X ω) ∂P) (∫ ω, p.eval (X' ω) ∂P') (∫ ω, f (X' ω) ∂P')
  rw [abs_sub_comm] at n1
  linarith

/-! ## The tilt -/

/-- A monotone limit of truncated integrands. -/
theorem trunc_lim {f : I → ℝ} (hf : Measurable f) (h0 : ∀ i, 0 ≤ f i) {m : Measure I} [IsFiniteMeasure m] {p : ℝ} (hp : 0 < p) :
    ⨆ N : ℕ, ENNReal.ofReal ((∫ i, min (f i) N ∂m) ^ p) = (∫⁻ i, ENNReal.ofReal (f i) ∂m) ^ p := by
  have hb : ∀ (N : ℕ) i, 0 ≤ min (f i) N := fun N i => le_min (h0 i) (Nat.cast_nonneg N)
  have e : ∀ N : ℕ, ENNReal.ofReal ((∫ i, min (f i) N ∂m) ^ p) = (∫⁻ i, ENNReal.ofReal (min (f i) N) ∂m) ^ p := fun N => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hb N)) hp.le, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ (hb N))]
    exact Integrable.of_bound (hf.min measurable_const).aestronglyMeasurable N (ae_of_all _ fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb N i)]; exact min_le_right _ _)
  simp only [e]
  have hmono : Monotone fun (N : ℕ) i => ENNReal.ofReal (min (f i) N) := fun N N' h i =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 h))
  have h1 : ∫⁻ i, ENNReal.ofReal (f i) ∂m = ⨆ N : ℕ, ∫⁻ i, ENNReal.ofReal (min (f i) N) ∂m := by
    rw [← lintegral_iSup (fun N => (hf.min measurable_const).ennreal_ofReal) hmono]
    refine lintegral_congr fun i => le_antisymm ?_ (iSup_le fun N => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨N, hN⟩ := exists_nat_ge (f i)
    exact le_iSup_of_le N (by rw [min_eq_left hN])
  rw [h1]
  exact ((ENNReal.orderIsoRpow p hp).map_iSup _).symm

variable {P : Measure Ω} {Y : I → Ω → ℝ}

theorem cov_meas (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (hm : Measurable fun p : Ω × I => Y p.2 p.1) (k : I) :
    Measurable fun i => covK Y P i k := by
  have := hY.isProbabilityMeasure
  have h1 : Measurable fun p : I × Ω => Y p.1 p.2 * Y k p.2 :=
    (hm.comp measurable_swap).mul ((hm.comp measurable_prodMk_right).comp measurable_snd)
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  convert h2 using 2 with i
  unfold covK
  rw [covariance_eq_sub ((hY.hasGaussianLaw_eval i).memLp_two) ((hY.hasGaussianLaw_eval k).memLp_two), h0, zero_mul, sub_zero]
  rfl

theorem var_meas (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (hm : Measurable fun p : Ω × I => Y p.2 p.1) :
    Measurable fun i => covK Y P i i := by
  have := hY.isProbabilityMeasure
  have h1 : Measurable fun p : I × Ω => Y p.1 p.2 * Y p.1 p.2 := (hm.comp measurable_swap).mul (hm.comp measurable_swap)
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  convert h2 using 2 with i
  unfold covK
  rw [covariance_eq_sub ((hY.hasGaussianLaw_eval i).memLp_two) ((hY.hasGaussianLaw_eval i).memLp_two), h0, zero_mul, sub_zero]
  rfl

/-- **The tilt.** -/
theorem tilt_eq (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (hm : Measurable fun p : Ω × I => Y p.2 p.1) (k : I)
    (m : Measure I) [IsFiniteMeasure m] {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, wk Y P k ω * (∫⁻ i, wk Y P i ω ∂m) ^ p ∂P = ∫⁻ ω, (∫⁻ i, wk Y P i ω * ex (covK Y P i k) ∂m) ^ p ∂P := by
  have hP := hY.isProbabilityMeasure
  have mt : ∀ i, Measurable (Y i) := fun i => hm.comp measurable_prodMk_right
  set σ : I →₀ ℝ := Finsupp.single k 1 with hσ
  have es : σ.support = {k} := Finsupp.support_single k one_ne_zero
  have e1 : ∀ i, covShift Y P σ i = covK Y P i k := fun i => by
    unfold covShift; rw [es, Finset.sum_singleton, hσ, Finsupp.single_eq_same, one_mul]
  have e2 : ∀ ω, tiltDensity Y P σ ω = Real.exp (Y k ω - covK Y P k k / 2) := fun ω => by
    unfold tiltDensity comb covNorm
    rw [es, Finset.sum_singleton, Finset.sum_singleton, e1, hσ, Finsupp.single_eq_same, one_mul, one_mul]
  have hQ := isProbabilityMeasure_tiltMeasure hY mt h0 σ
  set Pw := tiltMeasure Y P σ with hPw
  have eR : ∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ ω, f ω ∂Pw = ∫⁻ ω, wk Y P k ω * f ω ∂P := fun f hf => by
    rw [hPw, tiltMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_tiltDensity hY mt σ).real_toNNReal.coe_nnreal_ennreal hf]
    refine lintegral_congr fun ω => ?_
    show ENNReal.ofReal (tiltDensity Y P σ ω) * _ = _
    rw [e2]; rfl
  have mv := var_meas hY h0 hm
  have mc := cov_meas hY h0 hm k
  let u : Ω × I → ℝ := fun z => Real.exp (Y z.2 z.1 - covK Y P z.2 z.2 / 2)
  let u' : Ω × I → ℝ := fun z => Real.exp (Y z.2 z.1 + covK Y P z.2 k - covK Y P z.2 z.2 / 2)
  have mu : Measurable u := (hm.sub ((mv.comp measurable_snd).div_const 2)).exp
  have mu' : Measurable u' := ((hm.add (mc.comp measurable_snd)).sub ((mv.comp measurable_snd).div_const 2)).exp
  have key : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((∫ i, min (u (ω, i)) N ∂m) ^ p) ∂Pw = ∫⁻ ω, ENNReal.ofReal ((∫ i, min (u' (ω, i)) N ∂m) ^ p) ∂P := by
    intro N
    have a1 : Measurable fun z => min (u z) (N : ℝ) := mu.min measurable_const
    have a2 : Measurable fun z => min (u' z) (N : ℝ) := mu'.min measurable_const
    have b1 : ∀ z, 0 ≤ min (u z) (N : ℝ) := fun z => le_min (Real.exp_pos _).le (Nat.cast_nonneg N)
    have b2 : ∀ z, 0 ≤ min (u' z) (N : ℝ) := fun z => le_min (Real.exp_pos _).le (Nat.cast_nonneg N)
    have hc : Continuous fun x : ℝ => x ^ p := Real.continuous_rpow_const hp.le
    have h := same_law (P := Pw) (P' := P) (m := m) a1 a2 b1 b2 (fun z => min_le_right _ _) (fun z => min_le_right _ _) (fun n x => by
      have hΦ : Measurable fun y : I → ℝ => ∏ j, min (Real.exp (y (x j) - covK Y P (x j) (x j) / 2)) (N : ℝ) :=
        Finset.measurable_prod _ fun j _ => ((measurable_pi_apply _).sub_const _).exp.min measurable_const
      have h := integral_mul_tiltDensity hY mt h0 σ _ hΦ
      rw [hPw, integral_tiltMeasure hY mt σ]
      simp only [e1] at h
      simp only [mul_comm (tiltDensity Y P σ _)]
      exact h) hc
    have fin : ∀ {κ : Measure Ω} [IsProbabilityMeasure κ] {v : Ω × I → ℝ}, Measurable v → (∀ z, 0 ≤ v z) → (∀ z, v z ≤ N) →
        ENNReal.ofReal (∫ ω, (∫ i, v (ω, i) ∂m) ^ p ∂κ) = ∫⁻ ω, ENNReal.ofReal ((∫ i, v (ω, i) ∂m) ^ p) ∂κ := fun {κ _ v} mv v0 vN => by
      have hb := int_mem (m := m) mv v0 vN
      refine ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound ((int_meas mv).pow_const p).aestronglyMeasurable
        ((N * m.real univ) ^ p) (ae_of_all _ fun ω => ?_)) (ae_of_all _ fun ω => Real.rpow_nonneg (hb ω).1 _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hb ω).1 _)]
      exact Real.rpow_le_rpow (hb ω).1 (hb ω).2 hp.le
    rw [← fin a1 b1 fun z => min_le_right _ _, ← fin a2 b2 fun z => min_le_right _ _]
    exact congrArg ENNReal.ofReal h
  have lim : ∀ {κ : Measure Ω} [IsProbabilityMeasure κ] {v : Ω × I → ℝ}, Measurable v → (∀ z, 0 ≤ v z) →
      ∫⁻ ω, (∫⁻ i, ENNReal.ofReal (v (ω, i)) ∂m) ^ p ∂κ = ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal ((∫ i, min (v (ω, i)) N ∂m) ^ p) ∂κ := fun {κ _ v} mv v0 => by
    have b0 : ∀ (N : ℕ) z, 0 ≤ min (v z) (N : ℝ) := fun N z => le_min (v0 z) (Nat.cast_nonneg N)
    rw [← lintegral_iSup (fun N => ((int_meas (mv.min measurable_const)).pow_const p).ennreal_ofReal) fun N N' h ω => ?_]
    · exact lintegral_congr fun ω => (trunc_lim (mv.comp measurable_prodMk_left) (fun i => v0 _) hp).symm
    · refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun i => b0 N _) (integral_mono ?_ ?_ fun i =>
        min_le_min_left _ (Nat.cast_le.2 h)) hp.le)
      all_goals
        exact Integrable.of_bound ((mv.min measurable_const).comp measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ fun i => by
          rw [Real.norm_eq_abs, abs_of_nonneg (b0 _ _)]; exact min_le_right _ _)
  have mF : Measurable fun ω => (∫⁻ i, wk Y P i ω ∂m) ^ p := (mu.ennreal_ofReal.lintegral_prod_right' (ν := m)).pow_const p
  rw [← eR _ mF]
  have e3 : ∀ ω i, wk Y P i ω * ex (covK Y P i k) = ENNReal.ofReal (u' (ω, i)) := fun ω i => by
    unfold wk; rw [← ex_add]; unfold ex; congr 2; ring
  simp only [e3]
  refine (lim (κ := Pw) mu fun z => (Real.exp_pos _).le).trans (Eq.trans (iSup_congr key) (lim (κ := P) mu' fun z => (Real.exp_pos _).le).symm)

/-- **The tilt**, with a bound of the covariance. -/
theorem tilt_le (hY : IsGaussianProcess Y P) (h0 : ∀ i, P[Y i] = 0) (hm : Measurable fun p : Ω × I => Y p.2 p.1) (k : I)
    (m : Measure I) [IsFiniteMeasure m] {p L : ℝ} (hp : 0 < p) (hL : ∀ᵐ i ∂m, covK Y P i k ≤ L) :
    ∫⁻ ω, wk Y P k ω * (∫⁻ i, wk Y P i ω ∂m) ^ p ∂P ≤ ex (L * p) * ∫⁻ ω, (∫⁻ i, wk Y P i ω ∂m) ^ p ∂P := by
  rw [tilt_eq hY h0 hm k m hp, ← lintegral_const_mul' _ _ (ex_ne_top _)]
  refine lintegral_mono fun ω => ?_
  rw [← ex_rpow, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
  refine lintegral_mono_ae (hL.mono fun i hi => ?_)
  rw [mul_comm]; exact mul_le_mul' (ex_mono hi) le_rfl

end MoT.S04C3
