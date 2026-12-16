import IGBlueprint.Lib.SemimartStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-! # Product of a semimartingale and a finite-variation process

`ProdData P 𝓕 u M μ Q q K V`: `u = M + ∫ μ` (in increments) with `M` a bounded martingale and
`∫ |μ| ≤ V` on every interval of `[0, ∞)`, and `Q = ∫ q` (in increments) with `∫ |q| ≤ V`
on every interval of `[0, ∞)`; all of `u, Q` continuous, adapted and bounded by `K`.

* `ProdData.setIntegral_eq`: for `s ≤ t` and `H ∈ 𝓕 s`,
  `∫_H (u_t Q_t - u_s Q_s) = ∫_H ∫_s^t (Q μ + u q)`, and the inner integral is integrable.
  There is no bracket term since `Q` has finite variation.
* `ProdData.supermartingale_of_drift`: if moreover `Q₁ = ∫ q₁` and
  `q₁ + Q μ + u q ≤ 0` pathwise, then `Q₁ + u Q` is a supermartingale.
* `tendsto_riemann_right`: right-endpoint Riemann sums against an integrable density. -/

namespace IGBlueprint.Lib.Semimart

section Riemann

variable {s t : ℝ≥0}

/-- **Tagged Riemann sums against an integrable density.** -/
theorem tendsto_riemann_tag {c β : ℝ → ℝ} (hst : s ≤ t)
    (hc : ContinuousOn c (Icc (s : ℝ) t)) (hβ : ∀ a b : ℝ, IntervalIntegrable β volume a b)
    (τ : ℕ → ℕ → ℝ)
    (hτ : ∀ n k, k < n → τ n k ∈ Icc (grid s t n k : ℝ) (grid s t n (k + 1))) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      c (τ n k) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) atTop
      (𝓝 (∫ u in (s : ℝ)..t, c u * β u)) := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  set V := ∫ u in (s : ℝ)..t, |β u| with hVd
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg hst' (fun u _ => abs_nonneg _)
  have hcβi : ∀ a b : ℝ, Icc a b ⊆ Icc (s : ℝ) t → a ≤ b →
      IntervalIntegrable (fun u => c u * β u) volume a b := by
    intro a b hab hle
    exact (hβ a b).continuousOn_mul (by rw [uIcc_of_le hle]; exact hc.mono hab)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := (isCompact_Icc (a := (s : ℝ)) (b := t)).uniformContinuousOn_of_continuous hc
  set η := ε / (2 * (V + 1)) with hηd
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_mesh (s := s) (t := t))) δ hδ
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := le_of_max_le_right hn; omega
  have hmesh : ((t : ℝ) - s) / n < δ := by
    have := hN n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.2 hst')
      n.cast_nonneg)] at this
  have hcell (k : ℕ) (hk : k < n) : Icc (grid s t n k : ℝ) (grid s t n (k + 1)) ⊆ Icc (s : ℝ) t :=
    Icc_subset_Icc (grid_mem hst hk.le).1 (grid_mem hst hk).2
  have hle (k : ℕ) : (grid s t n k : ℝ) ≤ grid s t n (k + 1) :=
    NNReal.coe_le_coe.2 (grid_mono n k.le_succ)
  have hsplit : ∫ u in (s : ℝ)..t, c u * β u =
      ∑ k ∈ Finset.range n, ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), c u * β u := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (grid s t n k : ℝ))
      (fun k hk => hcβi _ _ (hcell k hk) (hle k)), grid_zero, grid_self hst hn0]
  have hsplitV : V = ∑ k ∈ Finset.range n,
      ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), |β u| := by
    rw [hVd, intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (grid s t n k : ℝ))
      (fun k _ => (hβ _ _).abs), grid_zero, grid_self hst hn0]
  have hdiff : (∑ k ∈ Finset.range n,
      c (τ n k) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) -
      (∫ u in (s : ℝ)..t, c u * β u) = ∑ k ∈ Finset.range n,
        ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), (c (τ n k) - c u) * β u := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hβ _ _).const_mul _) (hcβi _ _ (hcell k hk') (hle k))]
    congr 1; funext u; ring
  have hbound (k : ℕ) (hk : k < n) :
      ‖∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), (c (τ n k) - c u) * β u‖ ≤
        ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), η * |β u| := by
    refine intervalIntegral.norm_integral_le_of_norm_le (hle k) (.of_forall fun u hu => ?_)
      ((hβ _ _).abs.const_mul η)
    have hu' : u ∈ Icc (grid s t n k : ℝ) (grid s t n (k + 1)) := Ioc_subset_Icc_self hu
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hτk := hτ n k hk
    have hgk : τ n k ∈ Icc (s : ℝ) t := hcell k hk hτk
    have hd : dist (τ n k) u < δ := by
      rw [Real.dist_eq, abs_lt]
      have := grid_sub hst n k
      constructor <;> linarith [hu'.1, hu'.2, hτk.1, hτk.2]
    have := hδc _ hgk _ (hcell k hk hu') hd
    rw [Real.dist_eq] at this; exact this.le
  rw [Real.dist_eq, hdiff]
  calc |∑ k ∈ Finset.range n, ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)),
          (c (τ n k) - c u) * β u|
      ≤ ∑ k ∈ Finset.range n, ∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), η * |β u| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have := hbound k (Finset.mem_range.1 hk); rwa [Real.norm_eq_abs] at this
    _ = η * V := by
        rw [hsplitV, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact intervalIntegral.integral_const_mul _ _
    _ < ε := by
        have h1 : η * V < η * (2 * (V + 1)) := by
          apply mul_lt_mul_of_pos_left _ hη; linarith
        have h2 : η * (2 * (V + 1)) = ε := by
          have hne : (2 * (V + 1)) ≠ 0 := by positivity
          rw [hηd]; field_simp
        linarith

theorem grid_le_succ' (n k : ℕ) : (grid s t n k : ℝ) ≤ grid s t n (k + 1) :=
  NNReal.coe_le_coe.2 (grid_mono n k.le_succ)

/-- Right endpoints. -/
theorem tendsto_riemann_right {c β : ℝ → ℝ} (hst : s ≤ t)
    (hc : ContinuousOn c (Icc (s : ℝ) t)) (hβ : ∀ a b : ℝ, IntervalIntegrable β volume a b) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      c (grid s t n (k + 1)) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) atTop
      (𝓝 (∫ u in (s : ℝ)..t, c u * β u)) :=
  tendsto_riemann_tag hst hc hβ (fun n k => grid s t n (k + 1))
    fun n k _ => ⟨grid_le_succ' n k, le_rfl⟩

/-- Left endpoints. -/
theorem tendsto_riemann_left {c β : ℝ → ℝ} (hst : s ≤ t)
    (hc : ContinuousOn c (Icc (s : ℝ) t)) (hβ : ∀ a b : ℝ, IntervalIntegrable β volume a b) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      c (grid s t n k) * (∫ u in (grid s t n k : ℝ)..(grid s t n (k + 1)), β u)) atTop
      (𝓝 (∫ u in (s : ℝ)..t, c u * β u)) :=
  tendsto_riemann_tag hst hc hβ (fun n k => grid s t n k)
    fun n k _ => ⟨le_rfl, grid_le_succ' n k⟩

end Riemann

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- Data for the product rule. -/
structure ProdData (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (u M : ℝ≥0 → Ω → ℝ)
    (μ : ℝ → Ω → ℝ) (Q : ℝ≥0 → Ω → ℝ) (q : ℝ → Ω → ℝ) (K V : ℝ) : Prop where
  K_nn : 0 ≤ K
  mart : Martingale M 𝓕 P
  M_bdd : ∀ t ω, |M t ω| ≤ K
  u_bdd : ∀ t ω, |u t ω| ≤ K
  Q_bdd : ∀ t ω, |Q t ω| ≤ K
  u_adapted : StronglyAdapted 𝓕 u
  Q_adapted : StronglyAdapted 𝓕 Q
  u_cont : ∀ ω, Continuous fun t => u t ω
  Q_cont : ∀ ω, Continuous fun t => Q t ω
  μ_int : ∀ ω (a b : ℝ), IntervalIntegrable (fun v => μ v ω) volume a b
  μ_var : ∀ ω (a b : ℝ), 0 ≤ a → a ≤ b → ∫ v in a..b, |μ v ω| ≤ V
  q_int : ∀ ω (a b : ℝ), IntervalIntegrable (fun v => q v ω) volume a b
  q_var : ∀ ω (a b : ℝ), 0 ≤ a → a ≤ b → ∫ v in a..b, |q v ω| ≤ V
  u_eq : ∀ (p r : ℝ≥0) ω, u r ω - u p ω = (M r ω - M p ω) + ∫ v in (p : ℝ)..r, μ v ω
  Q_eq : ∀ (p r : ℝ≥0) ω, Q r ω - Q p ω = ∫ v in (p : ℝ)..r, q v ω

/-- The `u dQ` sum. -/
def sumA (u Q : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, u (grid s t n (k + 1)) ω * (Q (grid s t n (k + 1)) ω - Q (grid s t n k) ω)

/-- The `Q μ dt` sum. -/
def sumB (u M Q : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, Q (grid s t n k) ω *
    ((u (grid s t n (k + 1)) ω - u (grid s t n k) ω) - (M (grid s t n (k + 1)) ω - M (grid s t n k) ω))

/-- The `Q dM` sum. -/
def sumC (M Q : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, Q (grid s t n k) ω * (M (grid s t n (k + 1)) ω - M (grid s t n k) ω)

theorem prod_telescope (u M Q : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) {n : ℕ} (hn : n ≠ 0)
    (ω : Ω) : u t ω * Q t ω - u s ω * Q s ω =
      sumA u Q s t n ω + sumB u M Q s t n ω + sumC M Q s t n ω := by
  have h := Finset.sum_range_sub (fun k => u (grid s t n k) ω * Q (grid s t n k) ω) n
  rw [grid_zero, grid_self hst hn] at h
  rw [← h]
  unfold sumA sumB sumC
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

namespace ProdData

variable {u M : ℝ≥0 → Ω → ℝ} {μ : ℝ → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ} {q : ℝ → Ω → ℝ} {K V : ℝ}
  (h : ProdData P 𝓕 u M μ Q q K V)
include h

theorem K_nonneg : 0 ≤ K := h.K_nn

theorem measurable_u (t : ℝ≥0) : Measurable (u t) :=
  ((h.u_adapted t).mono (𝓕.le t)).measurable

theorem measurable_Q (t : ℝ≥0) : Measurable (Q t) :=
  ((h.Q_adapted t).mono (𝓕.le t)).measurable

theorem measurable_M (t : ℝ≥0) : Measurable (M t) :=
  ((h.mart.stronglyAdapted t).mono (𝓕.le t)).measurable

theorem measurable_sumA (s t : ℝ≥0) (n : ℕ) : Measurable (sumA u Q s t n) := by
  unfold sumA
  exact Finset.measurable_sum _ fun k _ =>
    (h.measurable_u _).mul ((h.measurable_Q _).sub (h.measurable_Q _))

theorem measurable_sumB (s t : ℝ≥0) (n : ℕ) : Measurable (sumB u M Q s t n) := by
  unfold sumB
  exact Finset.measurable_sum _ fun k _ => (h.measurable_Q _).mul
    (((h.measurable_u _).sub (h.measurable_u _)).sub ((h.measurable_M _).sub (h.measurable_M _)))

theorem continuous_u_real (ω : Ω) : Continuous fun v : ℝ => u v.toNNReal ω :=
  (h.u_cont ω).comp continuous_real_toNNReal

theorem continuous_Q_real (ω : Ω) : Continuous fun v : ℝ => Q v.toNNReal ω :=
  (h.Q_cont ω).comp continuous_real_toNNReal

/-- The drift integrand. -/
def drift (u : ℝ≥0 → Ω → ℝ) (μ : ℝ → Ω → ℝ) (Q : ℝ≥0 → Ω → ℝ) (q : ℝ → Ω → ℝ) (v : ℝ)
    (ω : Ω) : ℝ :=
  Q v.toNNReal ω * μ v ω + u v.toNNReal ω * q v ω

theorem intervalIntegrable_Qμ (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun v => Q v.toNNReal ω * μ v ω) volume a b :=
  (h.μ_int ω a b).continuousOn_mul (h.continuous_Q_real ω).continuousOn

theorem intervalIntegrable_uq (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun v => u v.toNNReal ω * q v ω) volume a b :=
  (h.q_int ω a b).continuousOn_mul (h.continuous_u_real ω).continuousOn

theorem tendsto_sumA {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => sumA u Q s t n ω) atTop
      (𝓝 (∫ v in (s : ℝ)..t, u v.toNNReal ω * q v ω)) := by
  have := tendsto_riemann_right hst (h.continuous_u_real ω).continuousOn (h.q_int ω)
  refine this.congr fun n => ?_
  unfold sumA
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.toNNReal_coe, h.Q_eq]

theorem tendsto_sumB {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => sumB u M Q s t n ω) atTop
      (𝓝 (∫ v in (s : ℝ)..t, Q v.toNNReal ω * μ v ω)) := by
  have := tendsto_riemann_left hst (h.continuous_Q_real ω).continuousOn (h.μ_int ω)
  refine this.congr fun n => ?_
  unfold sumB
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.toNNReal_coe, h.u_eq]
  ring

theorem abs_sumA_le {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    |sumA u Q s t n ω| ≤ K * V := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [sumA, Finset.range_zero, Finset.sum_empty, abs_zero]
    have hV : ∫ v in (0 : ℝ)..0, |q v ω| ≤ V := h.q_var ω 0 0 le_rfl le_rfl
    rw [intervalIntegral.integral_same] at hV
    exact mul_nonneg h.K_nonneg hV
  have hle (k : ℕ) : (grid s t n k : ℝ) ≤ grid s t n (k + 1) :=
    NNReal.coe_le_coe.2 (grid_mono n k.le_succ)
  have hsplitV : ∫ v in (s : ℝ)..t, |q v ω| = ∑ k ∈ Finset.range n,
      ∫ v in (grid s t n k : ℝ)..(grid s t n (k + 1)), |q v ω| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (grid s t n k : ℝ))
      (fun k _ => (h.q_int ω _ _).abs), grid_zero, grid_self hst hn.ne']
  calc |sumA u Q s t n ω|
      ≤ ∑ k ∈ Finset.range n, K * ∫ v in (grid s t n k : ℝ)..(grid s t n (k + 1)), |q v ω| := by
        unfold sumA
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, h.Q_eq]
        refine mul_le_mul (h.u_bdd _ ω) ?_ (abs_nonneg _) h.K_nonneg
        exact intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun v => q v ω)
          (hle k)
    _ = K * ∫ v in (s : ℝ)..t, |q v ω| := by rw [hsplitV, Finset.mul_sum]
    _ ≤ K * V := mul_le_mul_of_nonneg_left (h.q_var ω s t s.2 hst') h.K_nonneg

theorem abs_sumB_le {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    |sumB u M Q s t n ω| ≤ K * V := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [sumB, Finset.range_zero, Finset.sum_empty, abs_zero]
    have hV : ∫ v in (0 : ℝ)..0, |μ v ω| ≤ V := h.μ_var ω 0 0 le_rfl le_rfl
    rw [intervalIntegral.integral_same] at hV
    exact mul_nonneg h.K_nonneg hV
  have hle (k : ℕ) : (grid s t n k : ℝ) ≤ grid s t n (k + 1) :=
    NNReal.coe_le_coe.2 (grid_mono n k.le_succ)
  have hsplitV : ∫ v in (s : ℝ)..t, |μ v ω| = ∑ k ∈ Finset.range n,
      ∫ v in (grid s t n k : ℝ)..(grid s t n (k + 1)), |μ v ω| := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (grid s t n k : ℝ))
      (fun k _ => (h.μ_int ω _ _).abs), grid_zero, grid_self hst hn.ne']
  calc |sumB u M Q s t n ω|
      ≤ ∑ k ∈ Finset.range n, K * ∫ v in (grid s t n k : ℝ)..(grid s t n (k + 1)), |μ v ω| := by
        unfold sumB
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have e : (u (grid s t n (k + 1)) ω - u (grid s t n k) ω) -
            (M (grid s t n (k + 1)) ω - M (grid s t n k) ω) =
            ∫ v in (grid s t n k : ℝ)..(grid s t n (k + 1)), μ v ω := by rw [h.u_eq]; ring
        rw [abs_mul, e]
        refine mul_le_mul (h.Q_bdd _ ω) ?_ (abs_nonneg _) h.K_nonneg
        exact intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun v => μ v ω)
          (hle k)
    _ = K * ∫ v in (s : ℝ)..t, |μ v ω| := by rw [hsplitV, Finset.mul_sum]
    _ ≤ K * V := mul_le_mul_of_nonneg_left (h.μ_var ω s t s.2 hst') h.K_nonneg

theorem integral_mul_sumC {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) {ξ : Ω → ℝ}
    (hξ : StronglyMeasurable[𝓕 s] ξ) (hξb : ∀ ω, |ξ ω| ≤ 1) :
    ∫ ω, ξ ω * sumC M Q s t n ω ∂P = 0 := by
  unfold sumC
  simp_rw [Finset.mul_sum]
  have hV (k : ℕ) : StronglyMeasurable[𝓕 (grid s t n k)] fun ω => ξ ω * Q (grid s t n k) ω :=
    (hξ.mono (𝓕.mono (le_grid n k))).mul (h.Q_adapted _)
  have hVb (k : ℕ) (ω : Ω) : |ξ ω * Q (grid s t n k) ω| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul (hξb ω) (h.Q_bdd _ ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul K)
  have hint (k : ℕ) : Integrable (fun ω => ξ ω * (Q (grid s t n k) ω *
      (M (grid s t n (k + 1)) ω - M (grid s t n k) ω))) P := by
    have := ((h.mart.integrable (grid s t n (k + 1))).sub
      (h.mart.integrable (grid s t n k))).bdd_mul
      ((hV k).mono (𝓕.le _)).aestronglyMeasurable (.of_forall (hVb k))
    refine this.congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  rw [integral_finset_sum _ fun k _ => hint k]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := MathFin.LevyQuadraticSums.integral_mul_increment_eq_zero h.mart
    (grid_mono n k.le_succ) (hV k) (hVb k)
  rw [← this]
  congr 1; funext ω; ring

/-- **The product rule.** -/
theorem setIntegral_eq {s t : ℝ≥0} (hst : s ≤ t) {H : Set Ω} (hH : MeasurableSet[𝓕 s] H) :
    Integrable (fun ω => ∫ v in (s : ℝ)..t, drift u μ Q q v ω) P ∧
    ∫ ω in H, (u t ω * Q t ω - u s ω * Q s ω) ∂P =
      ∫ ω in H, (∫ v in (s : ℝ)..t, drift u μ Q q v ω) ∂P := by
  set G := fun ω => ∫ v in (s : ℝ)..t, drift u μ Q q v ω with hGd
  have hGsplit : ∀ ω, G ω = (∫ v in (s : ℝ)..t, u v.toNNReal ω * q v ω) +
      ∫ v in (s : ℝ)..t, Q v.toNNReal ω * μ v ω := by
    intro ω
    simp only [hGd, drift]
    rw [intervalIntegral.integral_add (h.intervalIntegrable_Qμ ω _ _)
      (h.intervalIntegrable_uq ω _ _)]
    ring
  have hlim : ∀ ω, Tendsto (fun n => sumA u Q s t n ω + sumB u M Q s t n ω) atTop (𝓝 (G ω)) :=
    fun ω => by rw [hGsplit]; exact (h.tendsto_sumA hst ω).add (h.tendsto_sumB hst ω)
  set B := K * V + K * V with hBd
  have hbd : ∀ n ω, |sumA u Q s t n ω + sumB u M Q s t n ω| ≤ B := fun n ω =>
    (abs_add_le _ _).trans (add_le_add (h.abs_sumA_le hst n ω) (h.abs_sumB_le hst n ω))
  have hmeas : ∀ n, Measurable fun ω => sumA u Q s t n ω + sumB u M Q s t n ω := fun n =>
    (h.measurable_sumA s t n).add (h.measurable_sumB s t n)
  have hGm : AEStronglyMeasurable G P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmeas n).aestronglyMeasurable)
      (.of_forall hlim)
  have hGb : ∀ ω, |G ω| ≤ B := fun ω =>
    le_of_tendsto (hlim ω).abs (.of_forall fun n => hbd n ω)
  have hGi : Integrable G P :=
    (integrable_const B).mono' hGm (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hGb ω)
  refine ⟨hGi, ?_⟩
  -- the weighted identity
  set ξ := H.indicator fun _ => (1 : ℝ) with hξd
  have hξm : Measurable[𝓕 s] ξ := measurable_const.indicator hH
  have hξb : ∀ ω, |ξ ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ H
    · simp [hξd, Set.indicator_of_mem hω]
    · simp [hξd, Set.indicator_of_notMem hω]
  have hξm' : Measurable ξ := hξm.mono (𝓕.le s) le_rfl
  have hDi : Integrable (fun ω => u t ω * Q t ω - u s ω * Q s ω) P := by
    refine (integrable_const (K * K + K * K)).mono'
      (((h.measurable_u t).mul (h.measurable_Q t)).sub
        ((h.measurable_u s).mul (h.measurable_Q s))).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_mul (h.u_bdd _ ω) (h.Q_bdd _ ω) (abs_nonneg _) h.K_nonneg
  have hconst : ∀ n, n ≠ 0 → ∫ ω, ξ ω * (u t ω * Q t ω - u s ω * Q s ω) ∂P =
      ∫ ω, ξ ω * (sumA u Q s t n ω + sumB u M Q s t n ω) ∂P := by
    intro n hn
    have hz := h.integral_mul_sumC hst n hξm.stronglyMeasurable hξb
    have hi1 : Integrable (fun ω => ξ ω * (sumA u Q s t n ω + sumB u M Q s t n ω)) P := by
      refine (integrable_const B).mono' (hξm'.mul (hmeas n)).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hξb ω) (hbd n ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    have hi2 : Integrable (fun ω => ξ ω * sumC M Q s t n ω) P := by
      have hC : Integrable (sumC M Q s t n) P := by
        have e : sumC M Q s t n = fun ω => (u t ω * Q t ω - u s ω * Q s ω) -
            (sumA u Q s t n ω + sumB u M Q s t n ω) := by
          funext ω; rw [prod_telescope u M Q hst hn ω]; ring
        rw [e]
        exact hDi.sub ((integrable_const B).mono' (hmeas n).aestronglyMeasurable
          (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd n ω))
      exact hC.bdd_mul hξm'.aestronglyMeasurable (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hξb ω)
    have e : (fun ω => ξ ω * (u t ω * Q t ω - u s ω * Q s ω)) = fun ω =>
        ξ ω * (sumA u Q s t n ω + sumB u M Q s t n ω) + ξ ω * sumC M Q s t n ω := by
      funext ω; rw [prod_telescope u M Q hst hn ω]; ring
    rw [e, integral_add hi1 hi2, hz, add_zero]
  have htend : Tendsto (fun n => ∫ ω, ξ ω * (sumA u Q s t n ω + sumB u M Q s t n ω) ∂P) atTop
      (𝓝 (∫ ω, ξ ω * G ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hξm'.mul (hmeas n)).aestronglyMeasurable) (integrable_const B)
      (fun n => .of_forall fun ω => ?_) (.of_forall fun ω => ((hlim ω).const_mul (ξ ω)))
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hξb ω) (hbd n ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hEq : ∫ ω, ξ ω * (u t ω * Q t ω - u s ω * Q s ω) ∂P = ∫ ω, ξ ω * G ω ∂P := by
    refine tendsto_nhds_unique ?_ htend
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact hconst n hn
  have hind : ∀ f : Ω → ℝ, (fun ω => ξ ω * f ω) = H.indicator f := fun f => by
    funext ω
    by_cases hω : ω ∈ H
    · simp [hξd, Set.indicator_of_mem hω]
    · simp [hξd, Set.indicator_of_notMem hω]
  rw [hind, hind G, integral_indicator (𝓕.le s H hH), integral_indicator (𝓕.le s H hH)] at hEq
  exact hEq

/-- **Supermartingale criterion.** If `Q₁ = ∫ q₁` and the drift `q₁ + Q μ + u q` is
nonpositive, then `Q₁ + u Q` is a supermartingale. -/
theorem supermartingale_of_drift {Q₁ : ℝ≥0 → Ω → ℝ} {q₁ : ℝ → Ω → ℝ}
    (hQ₁a : StronglyAdapted 𝓕 Q₁) (hQ₁b : ∀ t ω, |Q₁ t ω| ≤ K)
    (hq₁i : ∀ ω (a b : ℝ), IntervalIntegrable (fun v => q₁ v ω) volume a b)
    (hQ₁eq : ∀ (p r : ℝ≥0) ω, Q₁ r ω - Q₁ p ω = ∫ v in (p : ℝ)..r, q₁ v ω)
    (hdrift : ∀ ω, ∀ᵐ v ∂volume, 0 ≤ v → q₁ v ω + drift u μ Q q v ω ≤ 0) :
    Supermartingale (fun t ω => Q₁ t ω + u t ω * Q t ω) 𝓕 P := by
  set D := fun t ω => Q₁ t ω + u t ω * Q t ω with hDd
  have hDa : StronglyAdapted 𝓕 D := fun t =>
    (hQ₁a t).add ((h.u_adapted t).mul (h.Q_adapted t))
  have hDm : ∀ t, Measurable (D t) := fun t => ((hDa t).mono (𝓕.le t)).measurable
  have hDi : ∀ t, Integrable (D t) P := fun t =>
    (integrable_const (K + K * K)).mono' (hDm t).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hQ₁b t ω) ?_)
      rw [abs_mul]; exact mul_le_mul (h.u_bdd _ ω) (h.Q_bdd _ ω) (abs_nonneg _) h.K_nonneg)
  have hsub : Submartingale (-D) 𝓕 P := by
    refine submartingale_of_setIntegral_le (fun t => (hDa t).neg) (fun t => (hDi t).neg) ?_
    intro s t hst H hH
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff]
    obtain ⟨hGi, hG⟩ := h.setIntegral_eq hst hH
    have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
    have hQ₁m : ∀ t, Measurable (Q₁ t) := fun t => ((hQ₁a t).mono (𝓕.le t)).measurable
    have hI1 : Integrable (fun ω => Q₁ t ω - Q₁ s ω) P :=
      (integrable_const (K + K)).mono' ((hQ₁m t).sub (hQ₁m s)).aestronglyMeasurable
        (.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (hQ₁b t ω) (hQ₁b s ω)))
    have hI2 : Integrable (fun ω => u t ω * Q t ω - u s ω * Q s ω) P :=
      ((hDi t).sub (hDi s)).sub hI1 |>.congr (.of_forall fun ω => by
        simp only [hDd, Pi.sub_apply]; ring)
    have hpath : ∀ ω, Q₁ t ω - Q₁ s ω + ∫ v in (s : ℝ)..t, drift u μ Q q v ω ≤ 0 := by
      intro ω
      have hdi : IntervalIntegrable (fun v => drift u μ Q q v ω) volume s t :=
        (h.intervalIntegrable_Qμ ω _ _).add (h.intervalIntegrable_uq ω _ _)
      rw [hQ₁eq, ← intervalIntegral.integral_add (hq₁i ω _ _) hdi]
      have := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume) hst'
        (f := fun v => -(q₁ v ω + drift u μ Q q v ω))
        ((ae_restrict_iff' measurableSet_Icc).2 ((hdrift ω).mono fun v hv hvI => by
          have := hv (le_trans s.2 hvI.1); simp only [Pi.zero_apply]; linarith))
      rw [intervalIntegral.integral_neg] at this
      linarith
    have key : ∫ ω in H, D t ω ∂P - ∫ ω in H, D s ω ∂P =
        ∫ ω in H, (Q₁ t ω - Q₁ s ω + ∫ v in (s : ℝ)..t, drift u μ Q q v ω) ∂P := by
      rw [← integral_sub (hDi t).integrableOn (hDi s).integrableOn,
        integral_add hI1.integrableOn hGi.integrableOn, ← hG,
        ← integral_add hI1.integrableOn hI2.integrableOn]
      congr 1; funext ω; simp only [hDd]; ring
    have hle : ∫ ω in H, (Q₁ t ω - Q₁ s ω + ∫ v in (s : ℝ)..t, drift u μ Q q v ω) ∂P ≤ 0 :=
      integral_nonpos fun ω => hpath ω
    linarith
  have := hsub.neg
  simpa only [neg_neg] using this

end ProdData

end IGBlueprint.Lib.Semimart
