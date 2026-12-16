import IGBlueprint.Lib.MathlibAll
import MathFin.Probability.Brownian.QuadraticVariationL2

/-!
# Node 1.1, step 6: the quadratic variation of the driver

"`QuadraticVariation ν q` follows from `[M]_t = σ² t`" (card 025, step 6). If `W = σ B + ∫ g` with
`B` a Brownian motion and `g` locally integrable on each path, then along any partitions of
`[0, T]` with mesh going to zero, `∑ (ΔW)² → σ² T` in probability (`qv_of_decomp`).

The Brownian part is Leo's mean-square bound `MathFin.QuadraticVariationL2.sum_increment_sq_sub_sq_le`
and Chebyshev; the rest is pathwise: the cross terms are at most
`(2|σ| max|ΔB| + max|Δ∫g|) ∫₀ᵀ |g|`, which tends to zero by uniform continuity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

/-- Partitions of `[0, T]` whose mesh tends to zero (the hypotheses of `QuadraticVariation`). -/
def Fine (T : ℝ≥0) (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0) : Prop :=
  (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (m n) = T) ∧
  (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < m n, u n (i+1) - u n i ≤ ε)

theorem small_steps {f : ℝ≥0 → ℝ} {T : ℝ≥0} (hf : ContinuousOn f (Icc 0 T)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s t, s ≤ t → t ≤ T → t - s ≤ δ → |f t - f s| ≤ ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨(δ / 2).toNNReal, by simpa using half_pos hδ, fun s t hst htT hd => ?_⟩
  have hs : s ∈ Icc 0 T := ⟨bot_le, hst.trans htT⟩
  have ht : t ∈ Icc 0 T := ⟨bot_le, htT⟩
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hd' : (t : ℝ) - s ≤ δ / 2 := by
    have := NNReal.coe_le_coe.2 hd
    rwa [NNReal.coe_sub hst, Real.coe_toNNReal _ (by linarith)] at this
  have hdist : dist t s < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 hst')]
    linarith
  have := h t ht s hs hdist
  rw [Real.dist_eq] at this
  exact this.le

theorem eventually_small {f : ℝ≥0 → ℝ} {T : ℝ≥0} {m : ℕ → ℕ} {u : ℕ → ℕ → ℝ≥0}
    (hF : Fine T m u) (hf : ContinuousOn f (Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < m n, |f (u n (i+1)) - f (u n i)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := small_steps hf hε
  filter_upwards [hF.2 δ hδ] with n hn i hi
  obtain ⟨hmono, -, hT⟩ := hF.1 n
  exact h _ _ (hmono (Nat.le_succ i)) ((hmono (Nat.succ_le_of_lt hi)).trans hT.le) (hn i hi)

/-- The pathwise remainder: `∑ (Δ(σ b + a))² - σ² ∑ (Δb)² → 0` when `b` is continuous and the
increments of `a` are dominated by those of a continuous `F`. -/
theorem remainder_tendsto {σ : ℝ} {b a F : ℝ≥0 → ℝ} {T : ℝ≥0} {m : ℕ → ℕ}
    {u : ℕ → ℕ → ℝ≥0} (hF : Fine T m u) (hb : ContinuousOn b (Icc 0 T))
    (hFc : ContinuousOn F (Icc 0 T)) (ha : ∀ s t, s ≤ t → t ≤ T → |a t - a s| ≤ F t - F s) :
    Tendsto (fun n => ∑ i ∈ range (m n),
        ((σ * b (u n (i+1)) + a (u n (i+1))) - (σ * b (u n i) + a (u n i))) ^ 2
      - σ ^ 2 * ∑ i ∈ range (m n), (b (u n (i+1)) - b (u n i)) ^ 2) atTop (𝓝 0) := by
  have hK : 0 ≤ F T - F 0 := (abs_nonneg _).trans (ha 0 T bot_le le_rfl)
  rw [Metric.tendsto_nhds]
  intro η hη
  have hc0 : 0 < 2 * |σ| + 1 := by positivity
  have hε0 : 0 < η / ((2 * |σ| + 1) * (F T - F 0 + 1)) := by positivity
  filter_upwards [eventually_small hF hb hε0, eventually_small hF hFc hε0] with n hbn hFn
  obtain ⟨hmono, h0, hT⟩ := hF.1 n
  set ε := η / ((2 * |σ| + 1) * (F T - F 0 + 1)) with hε
  have hterm : ∀ i ∈ range (m n),
      |((σ * b (u n (i+1)) + a (u n (i+1))) - (σ * b (u n i) + a (u n i))) ^ 2
        - σ ^ 2 * (b (u n (i+1)) - b (u n i)) ^ 2|
        ≤ (2 * |σ| + 1) * ε * (F (u n (i+1)) - F (u n i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := hbn i hi
    have h2 := ha _ _ (hmono (Nat.le_succ i)) ((hmono (Nat.succ_le_of_lt hi)).trans hT.le)
    have h3 : F (u n (i+1)) - F (u n i) ≤ ε := (le_abs_self _).trans (hFn i hi)
    have e : ((σ * b (u n (i+1)) + a (u n (i+1))) - (σ * b (u n i) + a (u n i))) ^ 2
        - σ ^ 2 * (b (u n (i+1)) - b (u n i)) ^ 2 =
        (2 * σ * (b (u n (i+1)) - b (u n i)) + (a (u n (i+1)) - a (u n i))) *
          (a (u n (i+1)) - a (u n i)) := by ring
    rw [e, abs_mul]
    generalize b (u n (i+1)) - b (u n i) = db at h1 ⊢
    generalize a (u n (i+1)) - a (u n i) = da at h2 ⊢
    generalize F (u n (i+1)) - F (u n i) = dF at h2 h3 ⊢
    have h4 : |2 * σ * db + da| ≤ (2 * |σ| + 1) * ε := by
      calc |2 * σ * db + da| ≤ |2 * σ * db| + |da| := abs_add_le _ _
        _ = 2 * |σ| * |db| + |da| := by rw [abs_mul, abs_mul, abs_two]
        _ ≤ 2 * |σ| * ε + ε := by gcongr; exact h2.trans h3
        _ = (2 * |σ| + 1) * ε := by ring
    exact mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
  have hsum : ∑ i ∈ range (m n), (F (u n (i+1)) - F (u n i)) = F T - F 0 := by
    rw [Finset.sum_range_sub (fun i => F (u n i)), hT, h0]
  have hlast : (2 * |σ| + 1) * ε * (F T - F 0 + 1) = η := by
    rw [hε]
    field_simp
  rw [Real.dist_eq, sub_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range (m n), |((σ * b (u n (i+1)) + a (u n (i+1))) -
          (σ * b (u n i) + a (u n i))) ^ 2 - σ ^ 2 * (b (u n (i+1)) - b (u n i)) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (m n), (2 * |σ| + 1) * ε * (F (u n (i+1)) - F (u n i)) :=
        Finset.sum_le_sum hterm
    _ = (2 * |σ| + 1) * ε * (F T - F 0) := by rw [← Finset.mul_sum, hsum]
    _ < η := by nlinarith [mul_pos hc0 hε0]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Brownian motion has quadratic variation `T` along any fine partitions. -/
theorem bm_qv {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    {T : ℝ≥0} {m : ℕ → ℕ} {u : ℕ → ℕ → ℝ≥0} (hF : Fine T m u) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ range (m n), (B (u n (i+1)) ω - B (u n i) ω) ^ 2)
      atTop (fun _ => (T : ℝ)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  have hδ0 : 0 < η * ε ^ 2 / (2 * (T + 1)) := by positivity
  filter_upwards [hF.2 _ (Real.toNNReal_pos.2 hδ0)] with n hn
  obtain ⟨hmono, h0, hT⟩ := hF.1 n
  set S : Ω → ℝ := fun ω => ∑ i ∈ range (m n), (B (u n (i+1)) ω - B (u n i) ω) ^ 2 with hS
  have hgap : ∀ k ∈ range (m n), ((u n (k + 1) : ℝ) - u n k) ≤ η * ε ^ 2 / (2 * (T + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have := NNReal.coe_le_coe.2 (hn k hk)
    rwa [NNReal.coe_sub (hmono (Nat.le_succ k)), Real.coe_toNNReal _ hδ0.le] at this
  have hbound := MathFin.QuadraticVariationL2.sum_increment_sq_sub_sq_le hB hBm hmono h0 (m n)
    hgap
  rw [hT] at hbound
  have hmem : MemLp (fun ω => S ω - (T : ℝ)) 2 P := by
    have hsum : MemLp S 2 P := by
      apply memLp_finsetSum
      intro k _
      simpa using MathFin.QuadraticVariationL2.memLp_increment_sq_centered_two hB
        (u n k) (u n (k + 1)) 0
    exact hsum.sub (memLp_const (T : ℝ))
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => sq_nonneg (S ω - (T : ℝ))) hmem.integrable_sq (ε ^ 2)
  have hset : {x | ε ≤ dist (S x) (T : ℝ)} = {x | ε ^ 2 ≤ (S x - (T : ℝ)) ^ 2} := by
    ext x
    simp only [mem_setOf_eq, Real.dist_eq]
    rw [sq_le_sq, abs_of_pos hε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  show P.real {x | ε ≤ dist (S x) (T : ℝ)} < η
  rw [hset]
  have hT0 : (0 : ℝ) ≤ T := T.2
  have h2 : 2 * (η * ε ^ 2 / (2 * (T + 1))) * T < η * ε ^ 2 := by
    rw [show 2 * (η * ε ^ 2 / (2 * (T + 1))) * T = η * ε ^ 2 * (T / (T + 1)) by
      field_simp]
    have : (T : ℝ) / (T + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hp : 0 < η * ε ^ 2 := by positivity
    nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  by_contra hc
  push_neg at hc
  have : ε ^ 2 * η ≤ ε ^ 2 * P.real {x | ε ^ 2 ≤ (S x - (T : ℝ)) ^ 2} :=
    mul_le_mul_of_nonneg_left hc hε2.le
  have hI : ∫ x, (S x - (T : ℝ)) ^ 2 ∂P ≤ 2 * (η * ε ^ 2 / (2 * (T + 1))) * T := hbound
  nlinarith

/-- Convergence in measure plus a.e. convergence to zero. -/
theorem tendstoInMeasure_add_ae [IsFiniteMeasure P] {f g : ℕ → Ω → ℝ} {a : ℝ}
    (hf : TendstoInMeasure P f atTop (fun _ => a)) (hgm : ∀ n, Measurable (g n))
    (hg : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun _ => a) := by
  have hg' : TendstoInMeasure P g atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hgm n).aestronglyMeasurable) hg
  rw [tendstoInMeasure_iff_dist] at hf hg' ⊢
  intro ε hε
  have h1 := hf (ε / 2) (half_pos hε)
  have h2 := hg' (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ => bot_le) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_setOf_eq, mem_union, Real.dist_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  have : |f n ω + g n ω - a| ≤ |f n ω - a| + |g n ω| := by
    calc |f n ω + g n ω - a| = |(f n ω - a) + g n ω| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith [hc.1, hc.2]

/-- **Quadratic variation of `σ B + ∫ g`.** -/
theorem qv_of_decomp [IsProbabilityMeasure P] {W B : ℝ≥0 → Ω → ℝ} {σ : ℝ}
    (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (hWm : ∀ t, Measurable (W t))
    (hdec : ∀ᵐ ω ∂P, Continuous (fun t => B t ω) ∧ ∃ g : ℝ → ℝ,
      (∀ T : ℝ≥0, IntervalIntegrable g volume 0 T) ∧
      ∀ t : ℝ≥0, W t ω = σ * B t ω + ∫ s in (0 : ℝ)..t, g s)
    {T : ℝ≥0} {m : ℕ → ℕ} {u : ℕ → ℕ → ℝ≥0} (hF : Fine T m u) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ range (m n), (W (u n (i+1)) ω - W (u n i) ω) ^ 2)
      atTop (fun _ => σ ^ 2 * T) := by
  set SB : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ range (m n), (B (u n (i+1)) ω - B (u n i) ω) ^ 2
  set SW : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ range (m n), (W (u n (i+1)) ω - W (u n i) ω) ^ 2
  have hB1 := bm_qv hB hBm hF
  have hf : TendstoInMeasure P (fun n ω => σ ^ 2 * SB n ω) atTop (fun _ => σ ^ 2 * T) := by
    rw [tendstoInMeasure_iff_dist] at hB1 ⊢
    intro ε hε
    have hσ1 : 0 < σ ^ 2 + 1 := by positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hB1 (ε / (σ ^ 2 + 1)) (div_pos hε hσ1)) (fun _ => bot_le) (fun n => measure_mono ?_)
    intro ω hω
    simp only [mem_setOf_eq, Real.dist_eq] at hω ⊢
    rw [div_le_iff₀ hσ1]
    have e : σ ^ 2 * SB n ω - σ ^ 2 * T = σ ^ 2 * (SB n ω - T) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg σ)] at hω
    nlinarith [abs_nonneg (SB n ω - T)]
  have hgm : ∀ n, Measurable (fun ω => SW n ω - σ ^ 2 * SB n ω) := fun n =>
    (Finset.measurable_sum _ fun i _ => ((hWm _).sub (hWm _)).pow_const 2).sub
      (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
        ((hBm _).sub (hBm _)).pow_const 2))
  have hg : ∀ᵐ ω ∂P, Tendsto (fun n => SW n ω - σ ^ 2 * SB n ω) atTop (𝓝 0) := by
    filter_upwards [hdec] with ω ⟨hBc, g, hgi, hWeq⟩
    have hgT := hgi T
    have hprim : ContinuousOn (fun x : ℝ => ∫ s in (0 : ℝ)..x, |g s|) (uIcc 0 T) :=
      intervalIntegral.continuousOn_primitive_interval' hgT.abs left_mem_uIcc
    have hFc : ContinuousOn (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ), |g s|) (Icc 0 T) := by
      refine hprim.comp NNReal.continuous_coe.continuousOn fun t ht => ?_
      exact Set.mem_uIcc_of_le t.2 (NNReal.coe_le_coe.2 ht.2)
    have ha : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
        |(∫ x in (0 : ℝ)..(t : ℝ), g x) - ∫ x in (0 : ℝ)..(s : ℝ), g x| ≤
          (∫ x in (0 : ℝ)..(t : ℝ), |g x|) - ∫ x in (0 : ℝ)..(s : ℝ), |g x| := by
      intro s t hst _
      rw [intervalIntegral.integral_interval_sub_left (hgi t) (hgi s),
        intervalIntegral.integral_interval_sub_left (hgi t).abs (hgi s).abs]
      exact intervalIntegral.abs_integral_le_integral_abs (NNReal.coe_le_coe.2 hst)
    have := remainder_tendsto (σ := σ) (a := fun t : ℝ≥0 => ∫ x in (0 : ℝ)..(t : ℝ), g x)
      hF (hBc.continuousOn) hFc ha
    refine this.congr fun n => ?_
    simp only [SW, SB, hWeq]
  have := tendstoInMeasure_add_ae hf hgm hg
  have e : (fun n ω => σ ^ 2 * SB n ω + (SW n ω - σ ^ 2 * SB n ω)) = SW := by
    funext n ω
    ring
  rw [e] at this
  exact this

end IGBlueprint.Lib.N1_1
