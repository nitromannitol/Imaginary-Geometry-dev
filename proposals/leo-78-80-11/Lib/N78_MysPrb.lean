import IGBlueprint.Lib.N78_MysDir
import IGBlueprint.Lib.N78_MliRec
import IGBlueprint.Lib.CondKernelAe

/-!
# Node 78.1, `RepStep`, second part: the conditional mean is not a fixed distribution

`mean_ne`: let the field be Gaussian given the record `L`, with mean `M` and the variance of an open set `A`. If almost surely the complement of `A` meets
all small circles around one fixed point `p`, then `M` is a given distribution `T` with probability 0. For on the event `M = T` the bumps at `p` have
variances bounded by a constant about the values of `T`, while without the record the probability that they are near given values tends to 0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal Real NNReal
open QuantumZipper (isOpen_H)
open IGBlueprint.Lib.N42_1Fin (gc cov_nonneg GaussOn fib fib_gauss integral_fib)
open IGBlueprint.Lib.N78_Mli (bt)

namespace IGBlueprint.Lib.N78_Mys

open IGBlueprint IGBlueprint.E3

/-- A Gaussian with a large variance is seldom near a given value. -/
theorem gauss_near (m c : ℝ) {v s : ℝ} (hv : 0 < v) (_hs : 0 ≤ s) :
    gaussianReal m v.toNNReal {x | |x - c| < s} ≤ ENNReal.ofReal (2 * s / √(2 * π * v)) := by
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have e : {x : ℝ | |x - c| < s} = ball c s := by ext x; rw [mem_ball, Real.dist_eq]; rfl
  rw [gaussianReal_apply _ hv', e]
  have h1 : ∀ x, gaussianPDF m v.toNNReal x ≤ ENNReal.ofReal (√(2 * π * v))⁻¹ := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- A Gaussian is near its mean. -/
theorem gauss_mean (m : ℝ) {v C s : ℝ} (hv : 0 ≤ v) (hvC : v ≤ C) (hs : 0 < s) (hsC : 2 * C ≤ s ^ 2) :
    (2 : ℝ≥0∞)⁻¹ ≤ gaussianReal m v.toNNReal {x | |x - m| < s} := by
  have h1 := meas_ge_le_variance_div_sq (μ := gaussianReal m v.toNNReal) (memLp_id_gaussianReal 2) hs
  simp only [id, integral_id_gaussianReal, variance_id_gaussianReal] at h1
  rw [Real.coe_toNNReal _ hv] at h1
  have h2 : ENNReal.ofReal (v / s ^ 2) ≤ 2⁻¹ := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  have hm : MeasurableSet {x : ℝ | |x - m| < s} := measurableSet_lt (by fun_prop) measurable_const
  have h3 := prob_add_prob_compl (μ := gaussianReal m v.toNNReal) hm
  have e : {x : ℝ | |x - m| < s}ᶜ = {x | s ≤ |x - m|} := by ext x; simp
  rw [e] at h3
  have h4 := h1.trans h2
  by_contra h5
  push Not at h5
  have h6 : gaussianReal m v.toNNReal {x | |x - m| < s} + gaussianReal m v.toNNReal {x | s ≤ |x - m|} < 2⁻¹ + 2⁻¹ :=
    ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) h5 h4
  rw [h3, ENNReal.inv_two_add_inv_two] at h6
  exact lt_irrefl _ h6

/-- The law of one test in a Gaussian fibre. -/
theorem fibre_law {Ω : Type} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {h : Ω → HField}
    (hh : Measurable h) (hG : GaussOn κ V h) (φ : HTest) :
    κ.map (fun ω => h ω φ) = gaussianReal (∫ ω, h ω φ ∂κ) (gc V φ φ).toNNReal := by
  refine N42_1Fin.law_of_char ((LQGMetric.measurable_distOn_apply φ).comp hh).aemeasurable (cov_nonneg hV hVH φ) fun t => ?_
  have h1 := hG (t • φ)
  rw [GaussOn.gc_smul hV hVH] at h1
  simp_rw [map_smul, smul_eq_mul] at h1
  rw [integral_const_mul] at h1
  exact h1

variable {m : ℂ → ℝ}

/-- **The conditional mean is almost surely different from a given distribution.** -/
theorem mean_ne (hm : Harmonic H m) {K : Type} [MeasurableSpace K] {L : HField → K} (hL : Measurable L) {M : HField → HField} {A : HField → Set ℂ}
    (hA : ∀ᵐ h ∂gffLaw hWin m, IsOpen (A h) ∧ A h ⊆ H)
    (hM : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => h φ | observed L] =ᵐ[gffLaw hWin m] fun h => M h φ)
    (hG : ∀ φ : HTest, (gffLaw hWin m)[fun h : HField => cis (h φ) | observed L] =ᵐ[gffLaw hWin m]
      fun h => charGaussian (M h φ) (gc (A h) φ φ))
    {p : ℂ} (hp : p ∈ H) (hK : ∀ᵐ h ∂gffLaw hWin m, ∃ r > 0, ∀ ρ ∈ Ioo 0 r, ∃ y ∉ A h, ‖y - p‖ = ρ) (T : HField) :
    ∀ᵐ h ∂gffLaw hWin m, M h ≠ T := by
  have hP := N78_Mli.gff_prob hm
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set P := gffLaw hWin m with hPd
  have hp0 : 0 < p.im := hp
  set R : ℝ := p.im / 2 with hR
  have hR0 : 0 < R := by positivity
  have hball : closedBall p R ⊆ H := fun z hz => by
    have h1 : |(z - p).im| ≤ ‖z - p‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im] at h1
    have h2 : ‖z - p‖ ≤ R := by rw [← dist_eq_norm]; exact hz
    have h3 := neg_abs_le (z.im - p.im)
    show 0 < z.im
    linarith
  -- the radii and the tests
  set e : ℕ → ℝ := fun n => R / 2 * Real.exp (-((n : ℝ) + 1)) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, 2 * e n < R := fun n => by
    have : Real.exp (-((n : ℝ) + 1)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [he]; nlinarith
  have hb : ∀ n, closedBall p (e n) ⊆ H := fun n => (closedBall_subset_closedBall (by linarith [he0 n, he1 n])).trans hball
  let φ : ℕ → HTest := fun n => bt (e n) p (he0 n) (hb n)
  obtain ⟨C, hC, hup⟩ := gc_upper
  set c₀ := QuantumZipper.K3.logCutoffConst ^ 2 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; unfold QuantumZipper.K3.logCutoffConst; norm_num
  have hlow : ∀ n : ℕ, ((n : ℝ) + 1) / c₀ ≤ gc H (φ n) (φ n) := fun n => by
    have h1 := gc_lower (he0 n) (he1 n) hball (hb n)
    have h2 : R / (2 * e n) = Real.exp ((n : ℝ) + 1) := by
      simp only [he]; rw [Real.exp_neg]; field_simp
    rwa [h2, Real.log_exp] at h1
  set s := √(2 * C) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : 2 * C ≤ s ^ 2 := (Real.sq_sqrt (by positivity)).ge
  -- the events near the values of `T`
  let I : ℕ → Set HField := fun n => {h | |h (φ n) - T (φ n)| < s}
  have hIm : ∀ n, MeasurableSet (I n) := fun n =>
    measurableSet_lt (((LQGMetric.measurable_distOn_apply (φ n)).sub_const _).abs) measurable_const
  have hIlim : Tendsto (fun n => P (I n)) atTop (𝓝 0) := by
    have h1 : ∀ n, P (I n) ≤ ENNReal.ofReal (2 * s / √(2 * π * (((n : ℝ) + 1) / c₀))) := fun n => by
      have hv : 0 < ((n : ℝ) + 1) / c₀ := by positivity
      have h2 : P (I n) = gaussianReal (∫ z, m z * φ n z) (gc H (φ n) (φ n)).toNNReal {x | |x - T (φ n)| < s} := by
        rw [← N78_Mli.gff_gauss hm, Measure.map_apply (LQGMetric.measurable_distOn_apply (φ n))
          (measurableSet_lt (by fun_prop) measurable_const)]; rfl
      rw [h2]
      refine (gauss_near _ _ (hv.trans_le (hlow n)) hs0.le).trans (ENNReal.ofReal_le_ofReal ?_)
      have := hlow n
      gcongr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) h1
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    refine Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp ?_)
    refine Tendsto.const_mul_atTop (by positivity) (Tendsto.atTop_div_const hc₀0 ?_)
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  -- the fibres
  have hint := N78_Mli.gff_int hm
  have hfib := fib_gauss (P := P) hL measurable_id hA hint fun ψ => by
    filter_upwards [hG ψ, hM ψ] with h a b
    show _ = charGaussian ((P[fun h : HField => h ψ | observed L]) h) _
    rw [b]; exact a
  have hmean : ∀ᵐ h ∂P, ∀ n, ∫ u, u (φ n) ∂fib P L h = M h (φ n) := ae_all_iff.2 fun n => by
    filter_upwards [integral_fib (P := P) hL (hint (φ n)), hM (φ n)] with h a b
    rw [← a, b]
  have hgood : ∀ᵐ h ∂P, M h = T → ∀ᶠ n in atTop, (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n) := by
    filter_upwards [hfib, hmean, hA, hK] with h a b c ⟨r, hr, d⟩ hT
    have hel : Tendsto e atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h2 := h1.const_mul (R / 2)
      rwa [mul_zero] at h2
    filter_upwards [hel.eventually (gt_mem_nhds hr)] with n hn
    have h1 := hup c.1 c.2 (he0 n) (hb n) fun ρ hρ => d ρ ⟨hρ.1, hρ.2.trans hn⟩
    have h2 := fibre_law c.1 c.2 measurable_id a (φ n)
    have h3 := gauss_mean (T (φ n)) (cov_nonneg c.1 c.2 (φ n)) h1 hs0 hs2
    have h4 : fib P L h (I n) = (fib P L h).map (fun u : HField => u (φ n)) {x | |x - T (φ n)| < s} := by
      rw [Measure.map_apply (LQGMetric.measurable_distOn_apply (φ n)) (measurableSet_lt (by fun_prop) measurable_const)]; rfl
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    rw [show (fun u : HField => u (φ n)) = fun u : HField => (id u) (φ n) from rfl, h2]
    congr 2
    exact ((b n).trans (by rw [hT])).symm
  -- the event has probability at most `2 P (I n)`
  have hbound : ∀ n, P {h | (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n)} ≤ 2 * P (I n) := fun n => by
    have hme : Measurable fun h => fib P L h (I n) :=
      (measurable_condExpKernel (hIm n)).mono hL.comap_le le_rfl
    have h1 := mul_meas_ge_le_lintegral (μ := P) hme 2⁻¹
    have h2 : ∫⁻ h, fib P L h (I n) ∂P = P (I n) := CondKernelAe.lintegral_condExpKernel (P := P) (hIm n)
    rw [h2] at h1
    calc P {h | (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n)} = 2 * (2⁻¹ * P {h | (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n)}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ _ := mul_le_mul_right h1 _
  -- Fatou for sets
  have hset : ∀ N : ℕ, P {h | ∀ n ≥ N, (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n)} = 0 := fun N => by
    have h0 : Tendsto (fun n => 2 * P (I n)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 2) hIlim (Or.inr (by norm_num))
      rwa [mul_zero] at this
    refine le_antisymm (ge_of_tendsto h0 ?_) bot_le
    · filter_upwards [eventually_ge_atTop N] with n hn
      refine le_trans (measure_mono ?_) (hbound n)
      intro h hh
      exact hh n hn
  have hall : ∀ᵐ h ∂P, ∀ N : ℕ, ¬ ∀ n ≥ N, (2 : ℝ≥0∞)⁻¹ ≤ fib P L h (I n) := ae_all_iff.2 fun N => by
    rw [ae_iff]; simpa using hset N
  filter_upwards [hgood, hall] with h a b hT
  obtain ⟨N, hN⟩ := eventually_atTop.1 (a hT)
  exact b N hN

end IGBlueprint.Lib.N78_Mys
