import IGBlueprint.Lib.N21_3Quart
import IGBlueprint.Lib.N21_3ModeMart
import IGBlueprint.Lib.N21_3Bil
import IGBlueprint.Lib.N21_3HadPlane
import IGBlueprint.Lib.N21_3Drive
import IGBlueprint.Lib.N21_3Chart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real NNReal

/-! # Node 21.3: fourth moments of the mode increments (continuity of `J`, IG.tex 9206-9208)

For a mass-zero plane test `φ` whose conditional characters are `charGaussian(ξ m_u, ξ² V_u)`,
the martingale property and the pull-out of the `𝓡_s`-measurable factor
`exp(−iξ m_s + ξ² V_s/2)` give, on every record set `A ∈ 𝓡_s`,

  `∫_A exp(iξ(m_t − m_s) + ξ²(V_s − V_t)/2) = J(A)`   (`setIntegral_exp_increment_of_char`).

With `setIntegral_fourth_le` this gives `∫_A (m_t − m_s)⁴ ≤ 6c² J(A)` whenever
`0 ≤ V_s − V_t ≤ c` on `A` (`setIntegral_fourth_increment_le`). For the cosine and sine modes
the variance drops at most at rate `(e^T ∫ b|z|²)²` (`modeVar_sub_le_re`/`_im`), so the mode
means satisfy the Kolmogorov bound `E_A |m_t − m_s|⁴ ≤ C (t − s)²`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

section Plane

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)

include hJ in
/-- **The exponential identity of an increment** from conditional Gaussian characters. -/
theorem setIntegral_exp_increment_of_char {φ : PlaneTest} (hφ : mass φ = 0) {T : ℝ}
    {m V : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ} (hb : ∀ x ∈ A, |V s x| ≤ K) (ξ : ℝ) :
    ∫ x in A, Complex.exp (I * ((m t x - m s x : ℝ) : ℂ) * ξ +
        (((V s x - V t x) / 2 : ℝ) : ℂ) * ξ ^ 2) ∂J = ∫ x in A, (1 : ℂ) ∂J := by
  have : IsProbabilityMeasure J := hJ.1
  obtain ⟨_, _, hmart⟩ := exists_charMart J hJ
  have hle := (recFilt J p.ρ).le s
  have hA' : MeasurableSet A := hle A hA
  set Z : ℝ → PlanePair p → ℂ := fun u =>
    J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] with hZ
  have hts : J[Z t | recFilt J p.ρ s] =ᵐ[J] Z s :=
    (hmart _ (resonant_smul_of_mass_zero hφ ξ)).1.condExp_ae_eq hst
  have hsub := aestronglyMeasurable_sub_of_charGaussian (m := recFilt J p.ρ s) (μ := J)
    (x := m s) (v := V s)
    (fun ζ => ⟨_, stronglyMeasurable_condExp, (hchar ζ s (hst.trans htT)).symm⟩)
  set h : PlanePair p → ℂ := fun x =>
    Complex.exp (-(I * (m s x : ℂ) * ξ) + ((V s x / 2 : ℝ) : ℂ) * ξ ^ 2) with hh
  have hF : Continuous fun q : ℝ × ℝ =>
      Complex.exp (-(I * (q.1 : ℂ) * ξ) + ((q.2 / 2 : ℝ) : ℂ) * ξ ^ 2) := by fun_prop
  have hhm : AEStronglyMeasurable[recFilt J p.ρ s] h J :=
    aestronglyMeasurable_comp_pair hsub.1 hsub.2 hF
  have hgm : AEStronglyMeasurable[recFilt J p.ρ s] (A.indicator h) J :=
    aestronglyMeasurable_indicator_sub hhm hA
  have hgb : ∀ x, ‖A.indicator h x‖ ≤ Real.exp (K * ξ ^ 2 / 2) := fun x => by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, hh, Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
        mul_zero, neg_zero, zero_add, Complex.mul_im]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h1 := (abs_le.1 (hb x hx)).2
      nlinarith [sq_nonneg ξ, mul_le_mul_of_nonneg_right h1 (sq_nonneg ξ)]
    · rw [indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le
  have hZt : Integrable (Z t) J := integrable_condExp
  have hgZ : Integrable (fun x => A.indicator h x * Z t x) J :=
    hZt.bdd_mul (hgm.mono hle) (Eventually.of_forall hgb)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgm
    hgZ hZt
  have key : ∫ x, A.indicator h x * Z t x ∂J = ∫ x, A.indicator h x * Z s x ∂J := by
    rw [← integral_condExp hle (f := fun x => A.indicator h x * Z t x)]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hts] with x h1 h2
    simp only [ContinuousLinearMap.mul_apply'] at h1
    rw [h1, h2]
  have hind : ∀ F : PlanePair p → ℂ, ∫ x, A.indicator h x * F x ∂J = ∫ x in A, h x * F x ∂J :=
    fun F => by
      rw [← integral_indicator hA']
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx]
  rw [hind, hind] at key
  have ht' : ∫ x in A, h x * Z t x ∂J = ∫ x in A, Complex.exp (I * ((m t x - m s x : ℝ) : ℂ) * ξ +
      (((V s x - V t x) / 2 : ℝ) : ℂ) * ξ ^ 2) ∂J := by
    refine setIntegral_congr_ae hA' ((hchar ξ t htT).mono fun x hx _ => ?_)
    rw [show Z t x = _ from hx, hh]
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hs' : ∫ x in A, h x * Z s x ∂J = ∫ x in A, (1 : ℂ) ∂J := by
    refine setIntegral_congr_ae hA' ((hchar ξ s (hst.trans htT)).mono fun x hx _ => ?_)
    rw [show Z s x = _ from hx, hh]
    unfold charGaussian
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  rw [← ht', key, hs']

include hJ in
/-- **The fourth moment of a mode increment** on a record set. -/
theorem setIntegral_fourth_increment_le {φ : PlaneTest} (hφ : mass φ = 0) {T : ℝ}
    {m V : ℝ → PlanePair p → ℝ}
    (hchar : ∀ (ξ u : ℝ), u ≤ T →
      J[fun x : PlanePair p => x.2.character (ξ • φ) | recFilt J p.ρ u] =ᵐ[J]
        fun x => charGaussian (ξ * m u x) (ξ ^ 2 * V u x))
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) {A : Set (PlanePair p)}
    (hA : MeasurableSet[recFilt J p.ρ s] A) {K c : ℝ} (hK : 1 ≤ K) (hc : 0 ≤ c) (hcK : c ≤ K)
    (hb : ∀ x ∈ A, |m t x - m s x| ≤ K ∧ |V s x| ≤ K)
    (hVc : ∀ x ∈ A, 0 ≤ V s x - V t x ∧ V s x - V t x ≤ c) :
    ∫ x in A, (m t x - m s x) ^ 4 ∂J ≤ 6 * c ^ 2 * J.real A := by
  have : IsProbabilityMeasure J := hJ.1
  have hle := (recFilt J p.ρ).le s
  have hA' : MeasurableSet A := hle A hA
  have hmeas : ∀ u, u ≤ T → AEStronglyMeasurable (m u) J ∧ AEStronglyMeasurable (V u) J :=
    fun u hu => aestronglyMeasurable_of_charGaussian fun ξ =>
      (stronglyMeasurable_condExp.aestronglyMeasurable.mono ((recFilt J p.ρ).le u)).congr
        (hchar ξ u hu)
  obtain ⟨hmt, hVt⟩ := hmeas t htT
  obtain ⟨hms, hVs⟩ := hmeas s (hst.trans htT)
  have h := setIntegral_fourth_le (μ := J) hA' (hmt.sub hms) (hVs.sub hVt) (K := K)
    hK (fun x hx => by
      obtain ⟨h1, h2⟩ := hVc x hx
      exact ⟨(hb x hx).1, abs_le.2 ⟨by simp only [Pi.sub_apply]; linarith,
        by simp only [Pi.sub_apply]; linarith⟩⟩)
    hc hVc (fun ξ => by
      have := setIntegral_exp_increment_of_char hJ hφ hchar hst htT hA
        (fun x hx => (hb x hx).2) ξ
      simpa only [Pi.sub_apply] using this)
  exact h

include hJ in
/-- A record set shrinks to the part where an almost sure property holds. -/
theorem exists_recSet_ae {P : PlanePair p → Prop} (hP : ∀ᵐ x ∂J, P x) {s : ℝ}
    {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A) :
    ∃ A' ⊆ A, MeasurableSet[recFilt J p.ρ s] A' ∧ A' =ᵐ[J] A ∧ ∀ x ∈ A', P x := by
  set S := (toMeasurable J {x | ¬P x})ᶜ with hSdef
  have hS : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hS0 : ∀ᵐ x ∂J, x ∈ S := by
    have h0 : J (toMeasurable J {x | ¬P x}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 hP
    rw [ae_iff]
    simpa [hSdef] using h0
  have hSr : MeasurableSet[recFilt J p.ρ s] S :=
    measurableSet_readSigma_of_ae J (fun x : PlanePair p => x.1.record p.ρ s) hS hS0
  refine ⟨A ∩ S, inter_subset_left, hA.inter hSr, ?_, fun x hx => ?_⟩
  · filter_upwards [hS0] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  · by_contra h
    exact hx.2 (subset_toMeasurable _ _ h)

end Plane

section Rate

/-- **The cosine-mode variance drops at most at rate `(e^{T'} ∫ b|z|²)²`.** -/
theorem modeVar_sub_le_re {e : PlaneRay} (he : e.admissible) {s t T' δ : ℝ} (hst : s ≤ t)
    (htT : t ≤ T') (hδ0 : 0 ≤ δ)
    (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.re) :
    0 ≤ planeVar e s f - planeVar e t f ∧
      planeVar e s f - planeVar e t f ≤
        (Real.exp T' * |∫ z, b z * ‖z‖ ^ 2|) ^ 2 * (t - s) := by
  set τ : ℝ≥0 := (t - s).toNNReal with hτ
  have hτt : s + (τ : ℝ) = t := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hg : e.geometricTo T' := (he.2 T').1
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo hg (s := s) (t := τ) (by rw [hτt]; exact htT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact htT)
  have h := greenCov_mode_sub_re hs hgen hW (isClosed_trace_of_admissible he s)
    (isClosed_trace_of_admissible he (s + τ)) hδ0 hB hbc hsupp hrad f hf
  unfold planeVar
  rw [← hτt, h]
  set C := (Real.exp T' * |∫ z, b z * ‖z‖ ^ 2|) ^ 2
  constructor
  · exact intervalIntegral.integral_nonneg τ.coe_nonneg fun u _ => sq_nonneg _
  · have hbd : ∀ u ∈ Icc (0 : ℝ) τ, (Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 ≤ C := fun u hu => by
      rw [← sq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc Real.exp (s + u) * |Real.cos _| ≤ Real.exp (s + u) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp T' := by
            rw [mul_one]; exact Real.exp_le_exp.2 (by linarith [hu.2])
    have hint := intervalIntegral.integral_mono_on τ.coe_nonneg
      (((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_cos.comp_continuousOn hW)).mul continuousOn_const |>.pow 2
        |>.intervalIntegrable_of_Icc τ.coe_nonneg) (intervalIntegrable_const (μ := volume)) hbd
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    rw [show s + (τ : ℝ) - s = τ by ring, mul_comm C]
    exact hint

/-- **The sine-mode variance drops at most at rate `(e^{T'} ∫ b|z|²)²`.** -/
theorem modeVar_sub_le_im {e : PlaneRay} (he : e.admissible) {s t T' δ : ℝ} (hst : s ≤ t)
    (htT : t ≤ T') (hδ0 : 0 ≤ δ)
    (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T')) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (f : LQGMetric.TestOn puncPlane)
    (hf : ∀ z, f z = b z * z.im) :
    0 ≤ planeVar e s f - planeVar e t f ∧
      planeVar e s f - planeVar e t f ≤
        (Real.exp T' * |∫ z, b z * ‖z‖ ^ 2|) ^ 2 * (t - s) := by
  set τ : ℝ≥0 := (t - s).toNNReal with hτ
  have hτt : s + (τ : ℝ) = t := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  have hg : e.geometricTo T' := (he.2 T').1
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo hg (s := s) (t := τ) (by rw [hτt]; exact htT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 :=
    closedBall_subset_of_le he hδ (by rw [hτt]; exact htT)
  have h := greenCov_mode_sub_im hs hgen hW (isClosed_trace_of_admissible he s)
    (isClosed_trace_of_admissible he (s + τ)) hδ0 hB hbc hsupp hrad f hf
  unfold planeVar
  rw [← hτt, h]
  set C := (Real.exp T' * |∫ z, b z * ‖z‖ ^ 2|) ^ 2
  constructor
  · exact intervalIntegral.integral_nonneg τ.coe_nonneg fun u _ => sq_nonneg _
  · have hbd : ∀ u ∈ Icc (0 : ℝ) τ, (Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 ≤ C := fun u hu => by
      rw [← sq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc Real.exp (s + u) * |Real.sin _| ≤ Real.exp (s + u) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
        _ ≤ Real.exp T' := by
            rw [mul_one]; exact Real.exp_le_exp.2 (by linarith [hu.2])
    have hint := intervalIntegral.integral_mono_on τ.coe_nonneg
      (((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
        (Real.continuous_sin.comp_continuousOn hW)).mul continuousOn_const |>.pow 2
        |>.intervalIntegrable_of_Icc τ.coe_nonneg) (intervalIntegrable_const (μ := volume)) hbd
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    rw [show s + (τ : ℝ) - s = τ by ring, mul_comm C]
    exact hint

end Rate

section Increment

/-- **The increments of `J` are bounded** on `[0, T]`, from `first_eq` and the drive of `k`. -/
theorem norm_first_sub_le {e : PlaneRay} (he : e.admissible) (p : Seed) {s t T : ℝ}
    (hst : s ≤ t) (htT : t ≤ T) :
    ‖deriv (firstH e p t) 0 * deriv (cInv e t) 0 - deriv (firstH e p s) 0 * deriv (cInv e s) 0‖ ≤
      4 * Real.exp T * (|1 / Real.sqrt p.q| + |p.ρ / (2 * Real.sqrt p.q)|) +
        2 * Real.exp T * ‖(p.A : ℂ) + I * p.b‖ := by
  have ht := first_eq (reciprocalDisk_inv he t) p
  have hs := first_eq (reciprocalDisk_inv he s) p
  have hk := norm_kCoef_sub_le (he.2 T).1 hst htT
  set c0 := |1 / Real.sqrt p.q| + |p.ρ / (2 * Real.sqrt p.q)|
  have hP : ∀ u, ‖2 * (Real.exp u : ℂ) * (((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (e.U u) +
      ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) * cis (e.V u))‖ ≤ 2 * Real.exp u * c0 := fun u => by
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos u)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, Lib.norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [show ‖deriv (firstH e p t) 0 * deriv (cInv e t) 0 -
      deriv (firstH e p s) 0 * deriv (cInv e s) 0‖ =
      ‖I * (deriv (firstH e p t) 0 * deriv (cInv e t) 0) -
        I * (deriv (firstH e p s) 0 * deriv (cInv e s) 0)‖ by
    rw [← mul_sub, norm_mul, Complex.norm_I, one_mul], ht, hs]
  have hc0 : 0 ≤ c0 := by positivity
  have h1 := Real.exp_le_exp.2 htT
  have h2 := Real.exp_le_exp.2 (hst.trans htT)
  have h3 : 0 < Real.exp s := Real.exp_pos s
  calc _ = ‖(2 * (Real.exp t : ℂ) * (((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (e.U t) +
          ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) * cis (e.V t)) -
        2 * (Real.exp s : ℂ) * (((1 / Real.sqrt p.q : ℝ) : ℂ) * cis (e.U s) +
          ((p.ρ / (2 * Real.sqrt p.q) : ℝ) : ℂ) * cis (e.V s))) +
        ((p.A : ℂ) + I * p.b) * (kCoef e t - kCoef e s)‖ := by ring_nf
    _ ≤ 2 * Real.exp t * c0 + 2 * Real.exp s * c0 +
        ‖(p.A : ℂ) + I * p.b‖ * (2 * (Real.exp t - Real.exp s)) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hP t) (hP s))) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ ≤ _ := by
      have := norm_nonneg ((p.A : ℂ) + I * p.b)
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left h2 hc0,
        mul_le_mul_of_nonneg_left (show Real.exp t - Real.exp s ≤ Real.exp T by linarith) this]

/-- The bound of `norm_first_sub_le`. -/
def firstIncr (p : Seed) (T : ℝ) : ℝ :=
  4 * Real.exp T * (|1 / Real.sqrt p.q| + |p.ρ / (2 * Real.sqrt p.q)|) +
    2 * Real.exp T * ‖(p.A : ℂ) + I * p.b‖

theorem firstIncr_nonneg (p : Seed) (T : ℝ) : 0 ≤ firstIncr p T := by
  unfold firstIncr; positivity

theorem abs_modeRe_sub_le {p : Seed} {x : PlanePair p} (he : x.1.admissible) (a : ℂ → ℝ)
    {s t T : ℝ} (hst : s ≤ t) (htT : t ≤ T) :
    |modeRe p a t x - modeRe p a s x| ≤ firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| := by
  have e : modeRe p a t x - modeRe p a s x = (deriv (firstH x.1 p t) 0 * deriv (cInv x.1 t) 0 -
      deriv (firstH x.1 p s) 0 * deriv (cInv x.1 s) 0).re / 2 * ∫ z, a z * ‖z‖ ^ 2 := by
    unfold modeRe; rw [Complex.sub_re]; ring
  rw [e, abs_mul, abs_div, abs_two]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := (Complex.abs_re_le_norm _).trans (norm_first_sub_le he p hst htT)
  have := abs_nonneg (deriv (firstH x.1 p t) 0 * deriv (cInv x.1 t) 0 -
      deriv (firstH x.1 p s) 0 * deriv (cInv x.1 s) 0).re
  unfold firstIncr; linarith

theorem abs_modeIm_sub_le {p : Seed} {x : PlanePair p} (he : x.1.admissible) (a : ℂ → ℝ)
    {s t T : ℝ} (hst : s ≤ t) (htT : t ≤ T) :
    |modeIm p a t x - modeIm p a s x| ≤ firstIncr p T * |∫ z, a z * ‖z‖ ^ 2| := by
  have e : modeIm p a t x - modeIm p a s x = -((deriv (firstH x.1 p t) 0 * deriv (cInv x.1 t) 0 -
      deriv (firstH x.1 p s) 0 * deriv (cInv x.1 s) 0).im / 2) * ∫ z, a z * ‖z‖ ^ 2 := by
    unfold modeIm; rw [Complex.sub_im]; ring
  rw [e, abs_mul, abs_neg, abs_div, abs_two]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have := (Complex.abs_im_le_norm _).trans (norm_first_sub_le he p hst htT)
  have := abs_nonneg (deriv (firstH x.1 p t) 0 * deriv (cInv x.1 t) 0 -
      deriv (firstH x.1 p s) 0 * deriv (cInv x.1 s) 0).im
  unfold firstIncr; linarith

end Increment

section Mode

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
  {δ T : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

/-- The mode variance rate `(e^T ∫ a|z|²)²`. -/
def modeRate (a : ℂ → ℝ) (T : ℝ) : ℝ := (Real.exp T * |∫ z, a z * ‖z‖ ^ 2|) ^ 2

include hJ hδ0 hδ hac hsupp hrad in
/-- **Kolmogorov's bound for the cosine mode** on a record set where the variance is bounded:
`∫_A (m_t − m_s)⁴ ≤ 6 (κ (t − s))² J(A)`, with `κ` the variance rate. -/
theorem setIntegral_fourth_mode_re (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.re) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ}
    (hK : ∀ x ∈ A, |modeVar p (planeTest bP) s x| ≤ K) :
    ∫ x in A, (modeRe p a t x - modeRe p a s x) ^ 4 ∂J ≤
      6 * (modeRate a T * (t - s)) ^ 2 * J.real A := by
  obtain ⟨A', hA's, hA'm, hA'e, hA'P⟩ := exists_recSet_ae hJ (P := fun x => x.1.admissible)
    hJ.2.2.1 hA
  have hc : 0 ≤ modeRate a T * (t - s) :=
    mul_nonneg (by unfold modeRate; positivity) (sub_nonneg.2 hst)
  set L := max (max K (firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|)) (max (modeRate a T * (t - s)) 1)
  have h := setIntegral_fourth_increment_le hJ (mass_planeTest_re hrad bP hb) (T := T)
    (m := modeRe p a) (V := modeVar p (planeTest bP)) (fun ξ u hu => by
      filter_upwards [condExp_char_mode_re hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
        greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
      rw [hx, hv]; rfl) hst htT hA'm (K := L) (c := modeRate a T * (t - s))
    (le_max_of_le_right (le_max_right _ _)) hc (le_max_of_le_right (le_max_left _ _))
    (fun x hx => ⟨(abs_modeRe_sub_le (hA'P x hx) a hst htT).trans
        (le_max_of_le_left (le_max_right _ _)),
      (hK x (hA's hx)).trans (le_max_of_le_left (le_max_left _ _))⟩)
    (fun x hx => modeVar_sub_le_re (hA'P x hx) hst htT hδ0 hδ hac hsupp hrad bP hb)
  rwa [setIntegral_congr_set hA'e, measureReal_congr hA'e] at h


include hJ hδ0 hδ hac hsupp hrad in
/-- **Kolmogorov's bound for the sine mode** on a record set where the variance is bounded:
`∫_A (m_t − m_s)⁴ ≤ 6 (κ (t − s))² J(A)`, with `κ` the variance rate. -/
theorem setIntegral_fourth_mode_im (bP : LQGMetric.TestOn puncPlane)
    (hb : ∀ z, bP z = a z * z.im) {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T)
    {A : Set (PlanePair p)} (hA : MeasurableSet[recFilt J p.ρ s] A) {K : ℝ}
    (hK : ∀ x ∈ A, |modeVar p (planeTest bP) s x| ≤ K) :
    ∫ x in A, (modeIm p a t x - modeIm p a s x) ^ 4 ∂J ≤
      6 * (modeRate a T * (t - s)) ^ 2 * J.real A := by
  obtain ⟨A', hA's, hA'm, hA'e, hA'P⟩ := exists_recSet_ae hJ (P := fun x => x.1.admissible)
    hJ.2.2.1 hA
  have hc : 0 ≤ modeRate a T * (t - s) :=
    mul_nonneg (by unfold modeRate; positivity) (sub_nonneg.2 hst)
  set L := max (max K (firstIncr p T * |∫ z, a z * ‖z‖ ^ 2|)) (max (modeRate a T * (t - s)) 1)
  have h := setIntegral_fourth_increment_le hJ (mass_planeTest_im hrad bP hb) (T := T)
    (m := modeIm p a) (V := modeVar p (planeTest bP)) (fun ξ u hu => by
      filter_upwards [condExp_char_mode_im hJ hδ0 hδ hac hsupp hrad bP hb ξ hu,
        greenCov_mode_smul hJ hδ hsupp bP hb ξ hu] with x hx hv
      rw [hx, hv]; rfl) hst htT hA'm (K := L) (c := modeRate a T * (t - s))
    (le_max_of_le_right (le_max_right _ _)) hc (le_max_of_le_right (le_max_left _ _))
    (fun x hx => ⟨(abs_modeIm_sub_le (hA'P x hx) a hst htT).trans
        (le_max_of_le_left (le_max_right _ _)),
      (hK x (hA's hx)).trans (le_max_of_le_left (le_max_left _ _))⟩)
    (fun x hx => modeVar_sub_le_im (hA'P x hx) hst htT hδ0 hδ hac hsupp hrad bP hb)
  rwa [setIntegral_congr_set hA'e, measureReal_congr hA'e] at h

end Mode

end IGBlueprint.Lib.N21_3
