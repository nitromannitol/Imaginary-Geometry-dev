import IGBlueprint.Lib.N42_1FinTower
import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N7_1Field
import InteractingSLE.GFF.LocalSets.GermMedian

/-!
# Node 42.1: the law of a field in the fibers

* `exists_seq_gen`: every test is the limit of a sequence of generating tests.
* `gauss_closed`: a pointwise limit of Gaussian variables with convergent variances is Gaussian, with
  mean its expectation.
* `fib_gauss`: if for every test the conditional character of `h` given `c` is the Gaussian one with
  the Green variance of `A`, then for almost every `ω₀` this holds in the fiber for all tests at once.
* `fib_field`: the same for a field with the characters of a word field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand InteractingSLE LQGMetric

/-- Every test is a limit of generating tests. -/
theorem exists_seq_gen (φ : HTest) :
    ∃ j : ℕ → ℕ × ℕ, Tendsto (fun i => distGen hWin (j i)) atTop (𝓝 φ) := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset hWin φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ, rfl⟩ : ∃ ψ, iotaK hWin n ψ = φ := ⟨mkT hWin φ hn, by ext; rfl⟩
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeqK hWin n ψ)
  choose j hj using hs
  refine ⟨fun i => (n, j i), ?_⟩
  have h1 := ((iotaK hWin n).continuous.tendsto ψ).comp hlim
  refine h1.congr fun i => ?_
  rw [Function.comp_apply, ← hj i]
  rfl

theorem tendsto_cov_gen {φ : HTest} {ψ : ℕ → HTest} (h : Tendsto ψ atTop (𝓝 φ)) {V : Set ℂ}
    (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) :
    Tendsto (fun j => gc V (φ - ψ j) (φ - ψ j)) atTop (𝓝 0) := by
  have hG := N25_2.gff_gffLaw N7_1F.hWin_adm (m := fun _ => 0)
    ((locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _)
  have hP := hG.1
  have h0 : IsZeroBoundaryGFF upperHalfPlaneOpens (id : HField → HField) (gffLaw hWin fun _ => 0) :=
    ⟨measurable_id, by simpa using hG.2.2⟩
  have h1 : Tendsto (fun j => φ - ψ j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := φ)).sub h
  have h2 := LocalSets.tendsto_zeroGFFTestCov_of_tendsto h0 h1
  exact squeeze_zero (fun _ => cov_nonneg hV hVH _)
    (fun _ => cov_mono hV QuantumZipper.isOpen_H hVH subset_rfl _) h2

/-- Reals whose characters converge to a continuous function are bounded. -/
theorem bounded_of_cis {ψ : ℝ → ℂ} (hψc : Continuous ψ) (hψ0 : ψ 0 = 1) {m : ℕ → ℝ}
    (hm : ∀ t : ℝ, Tendsto (fun n => cis (t * m n)) atTop (𝓝 (ψ t))) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |m n| ≤ M := by
  obtain ⟨T, hT, hT'⟩ : ∃ T : ℝ, 0 < T ∧ ∀ t, |t| ≤ T → ‖ψ t - 1‖ ≤ 1 / 2 := by
    have h1 := Metric.continuousAt_iff.1 (hψc.continuousAt (x := 0)) (1 / 2) (by norm_num)
    obtain ⟨δ, hδ, h2⟩ := h1
    refine ⟨δ / 2, by positivity, fun t ht => ?_⟩
    have := h2 (x := t) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [hψ0, dist_eq_norm] at this
    exact this.le
  have hI : Tendsto (fun n => ∫ t in (0 : ℝ)..T, cis (t * m n)) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ψ t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n =>
        Eventually.of_forall fun t _ => ?_) (by simp) (Eventually.of_forall fun t _ => hm t)
    · exact (continuous_cis.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  have hIn : T / 2 ≤ ‖∫ t in (0 : ℝ)..T, ψ t‖ := by
    have h1 : ‖(∫ t in (0 : ℝ)..T, ψ t) - (T : ℂ)‖ ≤ T / 2 := by
      have h2 : (∫ t in (0 : ℝ)..T, ψ t) - (T : ℂ) = ∫ t in (0 : ℝ)..T, (ψ t - 1) := by
        rw [intervalIntegral.integral_sub (hψc.intervalIntegrable _ _) (by simp)]
        simp
      rw [h2]
      have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (f := fun t => ψ t - 1)
        (C := 1 / 2) fun t ht => hT' t (by
          rw [uIoc_of_le hT.le] at ht
          rw [abs_of_pos ht.1]; exact ht.2)
      rw [sub_zero, abs_of_pos hT] at h3
      linarith
    have h4 := norm_sub_norm_le (T : ℂ) (∫ t in (0 : ℝ)..T, ψ t)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT] at h4
    linarith
  refine ⟨8 / T, ?_⟩
  have h1 : ∀ᶠ n in atTop, T / 4 < ‖∫ t in (0 : ℝ)..T, cis (t * m n)‖ :=
    hI.norm.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h1] with n hn
  by_cases h0 : m n = 0
  · rw [h0, abs_zero]; positivity
  have hne : ((m n : ℝ) : ℂ) * Complex.I ≠ 0 := by simp [h0]
  have h2 : ∫ t in (0 : ℝ)..T, cis (t * m n) =
      (Complex.exp ((m n : ℂ) * Complex.I * T) - Complex.exp ((m n : ℂ) * Complex.I * (0 : ℝ))) /
        ((m n : ℂ) * Complex.I) := by
    rw [← integral_exp_mul_complex hne]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [cis]
    congr 1
    push_cast
    ring
  rw [h2, norm_div] at hn
  have h3 : ‖Complex.exp ((m n : ℂ) * Complex.I * T) -
      Complex.exp ((m n : ℂ) * Complex.I * (0 : ℝ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have e1 : (m n : ℂ) * Complex.I * T = ((m n * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : (m n : ℂ) * Complex.I * (0 : ℝ) = ((0 : ℝ) : ℂ) * Complex.I := by simp
    rw [e1, e2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h4 : ‖(m n : ℂ) * Complex.I‖ = |m n| := by simp
  rw [h4] at hn
  have h5 : 0 < |m n| := abs_pos.2 h0
  rw [lt_div_iff₀ h5] at hn
  rw [le_div_iff₀ hT]
  nlinarith

theorem cis_limit {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) κ)
    (hlim : ∀ᵐ ω ∂κ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) (t : ℝ) :
    Tendsto (fun n => ∫ ω, cis (t * X n ω) ∂κ) atTop (𝓝 (∫ ω, cis (t * Z ω) ∂κ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) ?_
  · exact (measurable_cis.comp_aemeasurable ((hX n).const_mul t)).aestronglyMeasurable
  · unfold cis; rw [Complex.norm_exp_ofReal_mul_I]
  · filter_upwards [hlim] with ω hω
    exact (continuous_cis.tendsto _).comp (hω.const_mul t)

theorem continuous_char {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {Z : Ω → ℝ} (hZ : AEMeasurable Z κ) : Continuous fun t : ℝ => ∫ ω, cis (t * Z ω) ∂κ :=
  continuous_of_dominated (bound := fun _ => 1)
    (fun t => (measurable_cis.comp_aemeasurable (hZ.const_mul t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun ω => by unfold cis; rw [Complex.norm_exp_ofReal_mul_I])
    (integrable_const _)
    (Eventually.of_forall fun ω => continuous_cis.comp (continuous_id.mul continuous_const))

/-- The means of Gaussian characters which converge are bounded. -/
theorem bounded_means {χ : ℝ → ℂ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {m v : ℕ → ℝ} {v' : ℝ}
    (hv : Tendsto v atTop (𝓝 v'))
    (h : ∀ t : ℝ, Tendsto (fun n => charGaussian (t * m n) (t ^ 2 * v n)) atTop (𝓝 (χ t))) :
    ∃ M : ℝ, ∀ᶠ n in atTop, |m n| ≤ M := by
  refine bounded_of_cis (ψ := fun t => χ t * (Real.exp (t ^ 2 * v' / 2) : ℝ)) (by fun_prop)
    (by simp [hχ0]) fun t => ?_
  have h1 : Tendsto (fun n => ((Real.exp (t ^ 2 * v n / 2) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (t ^ 2 * v' / 2) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp
      ((hv.const_mul (t ^ 2)).div_const 2))
  refine ((h t).mul h1).congr fun n => ?_
  rw [charGaussian_eq, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show -(t ^ 2 * v n) / 2 + t ^ 2 * v n / 2 = 0 by ring]
  simp

theorem gauss_limit {χ : ℝ → ℂ} (hχ : Continuous χ) (hχ0 : χ 0 = 1) {m v : ℕ → ℝ} {v' : ℝ}
    (hv : Tendsto v atTop (𝓝 v'))
    (h : ∀ t : ℝ, Tendsto (fun n => charGaussian (t * m n) (t ^ 2 * v n)) atTop (𝓝 (χ t))) :
    ∃ a : ℝ, ∀ t, χ t = charGaussian (t * a) (t ^ 2 * v') := by
  obtain ⟨M, hbd⟩ := bounded_means hχ hχ0 hv h
  obtain ⟨a, -, ns, hns, ha⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := M)) (x := m)
    (hbd.frequently.mono fun n hn => by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hn)
  have hcc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  have hv2 : Tendsto (fun n => v (ns n)) atTop (𝓝 v') := hv.comp hns.tendsto_atTop
  have ha' : Tendsto (fun n => m (ns n)) atTop (𝓝 a) := ha
  clear hbd ha
  refine ⟨a, fun t => ?_⟩
  have h1 : Tendsto (fun n => charGaussian (t * m (ns n)) (t ^ 2 * v (ns n))) atTop
      (𝓝 (χ t)) := by
    have h4 := (h t).comp hns.tendsto_atTop
    simpa only [Function.comp_def] using h4
  have h2 : Tendsto (fun n => (t * m (ns n), t ^ 2 * v (ns n))) atTop (𝓝 (t * a, t ^ 2 * v')) :=
    (ha'.const_mul t).prodMk_nhds (hv2.const_mul (t ^ 2))
  have h3 := (hcc.tendsto (t * a, t ^ 2 * v')).comp h2
  simp only [Function.comp_def] at h3
  exact tendsto_nhds_unique h1 h3

theorem gauss_closed {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) κ) (hZ : AEMeasurable Z κ)
    (hlim : ∀ᵐ ω ∂κ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) {m v : ℕ → ℝ} {v' : ℝ}
    (hv' : 0 ≤ v') (hv : Tendsto v atTop (𝓝 v'))
    (h : ∀ n (t : ℝ), ∫ ω, cis (t * X n ω) ∂κ = charGaussian (t * m n) (t ^ 2 * v n)) :
    ∫ ω, cis (Z ω) ∂κ = charGaussian (∫ ω, Z ω ∂κ) v' := by
  have hc := cis_limit hX hlim
  simp_rw [h] at hc
  obtain ⟨a, ha⟩ := gauss_limit (continuous_char hZ) (by simp [cis]) hv hc
  have h1 := ha 1
  simp only [one_mul, one_pow] at h1
  rw [h1, mean_of_char' hZ hv' ha]

section Fibers

variable {Ω C : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
  {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → C} {h : Ω → HField}

theorem integral_fib (hc : Measurable c) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} (hf : Integrable f P) :
    ∀ᵐ ω₀ ∂P, P[f | observed c] ω₀ = ∫ ω, f ω ∂fib P c ω₀ :=
  condExp_ae_eq_integral_condExpKernel hc.comap_le hf

/-- **Gaussian characters in the fibers.** -/
theorem fib_gauss (hc : Measurable c) (hh : Measurable h) {A : Ω → Set ℂ}
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ IGBlueprint.H) (hi : ∀ φ : HTest, Integrable (fun ω => h ω φ) P)
    (hG : ∀ φ : HTest, P[fun ω => cis (h ω φ) | observed c] =ᵐ[P]
      fun ω => charGaussian (P[fun ω => h ω φ | observed c] ω) (gc (A ω) φ φ)) :
    ∀ᵐ ω₀ ∂P, GaussOn (fib P c ω₀) (A ω₀) h := by
  have hm : ∀ φ : HTest, Measurable fun ω => h ω φ := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp hh
  have h1 : ∀ᵐ ω₀ ∂P, ∀ (j : ℕ × ℕ) (t : ℚ),
      ∫ ω, cis ((t : ℝ) * h ω (distGen hWin j)) ∂fib P c ω₀ =
        charGaussian ((t : ℝ) * ∫ ω, h ω (distGen hWin j) ∂fib P c ω₀)
          ((t : ℝ) ^ 2 * gc (A ω₀) (distGen hWin j) (distGen hWin j)) := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro t
    have e1 : (fun ω => cis (h ω ((t : ℝ) • distGen hWin j))) =
        fun ω => cis ((t : ℝ) * h ω (distGen hWin j)) := funext fun ω => by
      rw [map_smul, smul_eq_mul]
    have a1 := hG ((t : ℝ) • distGen hWin j)
    have a2 := integral_fib hc (integrable_cis (P := P) (hm ((t : ℝ) • distGen hWin j)).aestronglyMeasurable)
    have a3 := integral_fib hc (hi ((t : ℝ) • distGen hWin j))
    filter_upwards [a1, a2, a3, hA] with ω₀ b1 b2 b3 b4
    rw [b2, b3] at b1
    rw [e1] at b1
    rw [b1, GaussOn.gc_smul b4.1 b4.2]
    congr 1
    simp_rw [map_smul, smul_eq_mul]
    rw [integral_const_mul]
  filter_upwards [h1, hA] with ω₀ a1 a2 φ
  have : IsProbabilityMeasure (fib P c ω₀) := inferInstance
  have h2 : ∀ (j : ℕ × ℕ) (t : ℝ), ∫ ω, cis (t * h ω (distGen hWin j)) ∂fib P c ω₀ =
      charGaussian (t * ∫ ω, h ω (distGen hWin j) ∂fib P c ω₀)
        (t ^ 2 * gc (A ω₀) (distGen hWin j) (distGen hWin j)) := fun j t => by
    have c1 := continuous_char (κ := fib P c ω₀) (hm (distGen hWin j)).aemeasurable
    have c2 : Continuous fun t : ℝ => charGaussian (t * ∫ ω, h ω (distGen hWin j) ∂fib P c ω₀)
        (t ^ 2 * gc (A ω₀) (distGen hWin j) (distGen hWin j)) := by unfold charGaussian; fun_prop
    exact congrFun (Rat.denseRange_cast.equalizer c1 c2 (funext fun q => a1 j q)) t
  obtain ⟨j, hj⟩ := exists_seq_gen φ
  exact gauss_closed (fun n => (hm _).aemeasurable) (hm φ).aemeasurable
    (Eventually.of_forall fun ω => ((h ω).continuous.tendsto φ).comp hj) (cov_nonneg a2.1 a2.2 φ)
    (cov_tendsto a2.1 a2.2 (tendsto_cov_gen hj a2.1 a2.2) φ).1 fun n t => h2 (j n) t

/-- **A word field in the fibers.** -/
theorem fib_field (hc : Measurable c) (hh : Measurable h) {E : Set Ω} {k : ℝ} {w : Ω → Word}
    (hG : ∀ φ : HTest, ∀ᵐ ω ∂P, ω ∈ E → P[fun ω => cis (h ω φ) | observed c] ω =
      charGaussian (∫ z, (w ω).mean k z * φ z) (greenCov QuantumZipper.H φ φ)) :
    ∀ᵐ ω₀ ∂P, ω₀ ∈ E → (fib P c ω₀).map h = (w ω₀).field k := by
  have hm : ∀ φ : HTest, Measurable fun ω => h ω φ := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp hh
  have h1 : ∀ᵐ ω₀ ∂P, ∀ p : RatIdx, ω₀ ∈ E → ∫ ω, cis (h ω (ratTest p)) ∂fib P c ω₀ =
      charGaussian (∫ z, (w ω₀).mean k z * ratTest p z)
        (greenCov QuantumZipper.H (ratTest p) (ratTest p)) := by
    rw [ae_all_iff]; intro p
    filter_upwards [hG (ratTest p),
      integral_fib hc (integrable_cis (P := P) (hm (ratTest p)).aestronglyMeasurable)] with ω₀ b1 b2 b3
    rw [← b2, b1 b3]
  filter_upwards [h1] with ω₀ a1 a2
  have : IsProbabilityMeasure (fib P c ω₀) := inferInstance
  have : IsProbabilityMeasure ((fib P c ω₀).map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  have := N7_1F.isProb_word k (w ω₀)
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s q => ?_
  have h3 := a1 ⟨s, q⟩ a2
  have hs : Measurable fun g : HField =>
      Complex.exp (Complex.I * (g (∑ i : s, (q i : ℝ) • distGen hWin i) : ℂ)) :=
    measurable_cexpI measurable_id _
  rw [integral_map hh.aemeasurable hs.aestronglyMeasurable, Word.field,
    N37_3.integral_exp_gffLaw (N37_3.locInt_mean k (w ω₀))]
  simp only [ratTest, cis_eq] at h3
  rw [h3, charGaussian]
  congr 1
  push_cast
  congr 1
  rw [show (hWin : Set ℂ) = QuantumZipper.H from rfl]
  ring

end Fibers

end IGBlueprint.Lib.N42_1Fin
