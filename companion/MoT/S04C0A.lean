import MoT.LevBasic

/-!
# Strong law for the jumps of a Poisson process: lemmas

Variance of the Poisson law; monotone interpolation between squares; convergence of monotone functions to the identity is locally uniform;
almost sure convergence of the normalized counts at one label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal Nat

namespace MoT.S04C0

/-- `∑ e^{-r} r^n/n! (n-r)² = r`. -/
theorem hasSum_variance (r : ℝ) : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * ((n : ℝ) - r) ^ 2) r := by
  have h0 : HasSum (fun n : ℕ => r ^ n / (n)!) (Real.exp r) := by
    have := NormedSpace.expSeries_div_hasSum_exp r
    rwa [← Real.exp_eq_exp_ℝ] at this
  have h1 : HasSum (fun n : ℕ => r ^ n / (n)! * n) (r * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    refine (h0.mul_left r).congr_fun fun n => ?_
    have : ((n)! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have h2 : HasSum (fun n : ℕ => r ^ n / (n)! * (n * (n - 1))) (r ^ 2 * Real.exp r) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Nat.cast_one, zero_mul, sub_self, mul_zero,
      add_zero, sub_zero]
    refine (h0.mul_left (r ^ 2)).congr_fun fun n => ?_
    have : ((n)! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; field_simp; ring
  have h := ((h2.add (h1.mul_left (1 - 2 * r))).add (h0.mul_left (r ^ 2))).mul_left (Real.exp (-r))
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  convert! h using 1
  · ext n; ring
  · linear_combination (-r) * he

/-- The variance of the Poisson law. -/
theorem lintegral_poisson_sq (r : ℝ≥0) : ∫⁻ n : ℕ, ENNReal.ofReal (((n : ℝ) - r) ^ 2) ∂(poissonMeasure r) = r := by
  rw [lintegral_countable']
  have h := hasSum_variance (r : ℝ)
  have : ∀ n : ℕ, ENNReal.ofReal (((n : ℝ) - r) ^ 2) * poissonMeasure r {n} =
      ENNReal.ofReal (Real.exp (-r) * r ^ n / (n)! * ((n : ℝ) - r) ^ 2) := by
    intro n
    rw [poissonMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [this]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq, ENNReal.ofReal_coe_nnreal]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Variance of a count with a Poisson law. -/
theorem lintegral_count_sq {c : Ω → ℝ≥0∞} {r : ℝ≥0} (h : HasLaw c ((poissonMeasure r).map fun k : ℕ => (k : ℝ≥0∞)) P) :
    ∫⁻ ω, ENNReal.ofReal (((c ω).toReal - r) ^ 2) ∂P = r := by
  have hm : Measurable fun x : ℝ≥0∞ => ENNReal.ofReal ((x.toReal - r) ^ 2) := by fun_prop
  rw [← lintegral_map' (μ := P) (f := fun x : ℝ≥0∞ => ENNReal.ofReal ((x.toReal - r) ^ 2)) hm.aemeasurable h.aemeasurable, h.map_eq,
    lintegral_map hm (by fun_prop)]
  simpa using lintegral_poisson_sq r

/-- A count with a Poisson law is finite. -/
theorem ae_count_ne_top {c : Ω → ℝ≥0∞} {r : ℝ≥0} (h : HasLaw c ((poissonMeasure r).map fun k : ℕ => (k : ℝ≥0∞)) P) :
    ∀ᵐ ω ∂P, c ω ≠ ⊤ := by
  have h1 : ∀ᵐ x ∂(P.map c), x ≠ ⊤ := by
    have hc : Measurable fun k : ℕ => (k : ℝ≥0∞) := by fun_prop
    have hs : MeasurableSet {x : ℝ≥0∞ | x ≠ ⊤} := (measurableSet_singleton _).compl
    rw [h.map_eq, ae_map_iff hc.aemeasurable hs]
    exact Eventually.of_forall fun k => ENNReal.natCast_ne_top k
  exact ae_of_ae_map h.aemeasurable h1

/-- **One label, along the squares.** If `c n` is Poisson with mean `s K (n+1)²`, then `c n / (K (n+1)²) → s` almost surely. -/
theorem ae_tendsto_sq {c : ℕ → Ω → ℝ≥0∞} {K : ℝ} (hK : 0 < K) (s : ℝ≥0)
    (h : ∀ n : ℕ, HasLaw (c n) ((poissonMeasure (s * (K * ((n : ℝ) + 1) ^ 2).toNNReal)).map fun k : ℕ => (k : ℝ≥0∞)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (c n ω).toReal / (K * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 (s : ℝ)) := by
  set Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (((c n ω).toReal / (K * ((n : ℝ) + 1) ^ 2) - s) ^ 2) with hY
  have hu : ∀ n : ℕ, 0 < K * ((n : ℝ) + 1) ^ 2 := fun n => by positivity
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n =>
    ((((h n).aemeasurable.ennreal_toReal.div_const _).sub_const _).pow_const 2).ennreal_ofReal
  have hI : ∀ n, ∫⁻ ω, Y n ω ∂P = ENNReal.ofReal (s / K * (1 / ((n : ℝ) + 1) ^ 2)) := by
    intro n
    have h1 := lintegral_count_sq (h n)
    have h2 : ∀ ω, Y n ω = ENNReal.ofReal (1 / (K * ((n : ℝ) + 1) ^ 2) ^ 2) *
        ENNReal.ofReal (((c n ω).toReal - ((s * (K * ((n : ℝ) + 1) ^ 2).toNNReal : ℝ≥0) : ℝ)) ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity), hY]
      congr 1
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (hu n).le]
      have := (hu n).ne'
      field_simp
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hu n).le]
    field_simp
  have hsum : Summable fun n : ℕ => (s : ℝ) / K * (1 / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
    simpa using this
  have hT : ∫⁻ ω, ∑' n, Y n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hYm]
    simp_rw [hI]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hYm) hT] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 : Tendsto (fun n : ℕ => ((c n ω).toReal / (K * ((n : ℝ) + 1) ^ 2) - s) ^ 2) atTop (𝓝 0) := by
    refine h2.congr fun n => ?_
    simp only [Function.comp, hY]
    exact ENNReal.toReal_ofReal (by positivity)
  have h4 := h3.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h4
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 h4)

/-- **Between the squares:** for a nondecreasing `G ≥ 0`, convergence of `G u / (K u)` along `u = (n+1)²` gives convergence. -/
theorem tendsto_of_sq {G : ℝ → ℝ} {K l : ℝ} (hK : 0 < K) (h0 : ∀ u, 0 < u → 0 ≤ G u) (hm : ∀ u v, 0 < u → u ≤ v → G u ≤ G v)
    (h : Tendsto (fun n : ℕ => G (((n : ℝ) + 1) ^ 2) / (K * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 l)) :
    Tendsto (fun u => G u / (K * u)) atTop (𝓝 l) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    push_cast
    field_simp
    ring
  have hr' : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have := hr.inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun n => by rw [inv_div]
  have hlo := h.mul (hr.pow 2)
  have hhi := ((tendsto_add_atTop_iff_nat 1).2 h).mul (hr'.pow 2)
  rw [one_pow, mul_one] at hlo hhi
  set m : ℝ → ℕ := fun u => ⌊√u⌋₊ - 1 with hmdef
  have hmt : Tendsto m atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop)
  have key : ∀ u : ℝ, 1 ≤ u → ((m u : ℝ) + 1) ^ 2 ≤ u ∧ u ≤ ((m u : ℝ) + 2) ^ 2 := by
    intro u hu
    have h1 : 1 ≤ √u := Real.one_le_sqrt.2 hu
    have h2 : 1 ≤ ⌊√u⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
    have h3 : (m u : ℝ) + 1 = ⌊√u⌋₊ := by rw [hmdef]; push_cast [h2]; ring
    have h4 : (⌊√u⌋₊ : ℝ) ≤ √u := Nat.floor_le (Real.sqrt_nonneg u)
    have h5 : √u < (⌊√u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h6 : √u ^ 2 = u := Real.sq_sqrt (by linarith)
    refine ⟨?_, ?_⟩
    · rw [h3]; exact (pow_le_pow_left₀ (by positivity) h4 2).trans h6.le
    · rw [show (m u : ℝ) + 2 = ⌊√u⌋₊ + 1 by linarith]; exact h6.ge.trans (pow_le_pow_left₀ (by positivity) h5.le 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hmt) (hhi.comp hmt) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with u hu
    obtain ⟨h1, h2⟩ := key u hu
    have h3 := hm _ _ (by positivity) h1
    have h4 := h0 _ (show (0 : ℝ) < ((m u : ℝ) + 1) ^ 2 by positivity)
    calc G (((m u : ℝ) + 1) ^ 2) / (K * ((m u : ℝ) + 1) ^ 2) * (((m u : ℝ) + 1) / ((m u : ℝ) + 2)) ^ 2
        = G (((m u : ℝ) + 1) ^ 2) / (K * ((m u : ℝ) + 2) ^ 2) := by field_simp
      _ ≤ G u / (K * u) := by
        have : 0 < u := by linarith
        gcongr
        exact h4.trans h3
  · filter_upwards [eventually_ge_atTop 1] with u hu
    obtain ⟨h1, h2⟩ := key u hu
    have hu0 : 0 < u := by linarith
    have h3 := hm _ _ hu0 h2
    have h4 := h0 _ (show (0 : ℝ) < ((m u : ℝ) + 2) ^ 2 by positivity)
    calc G u / (K * u) ≤ G (((m u : ℝ) + 2) ^ 2) / (K * ((m u : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := by
        simp only [Function.comp]
        push_cast
        rw [show (m u : ℝ) + 1 + 1 = (m u : ℝ) + 2 by ring]
        field_simp

/-- Nondecreasing functions which converge to the identity at the rational points converge uniformly on bounded sets. -/
theorem tendstoUniformlyOn_id {ι : Type*} {l : Filter ι} {F : ι → ℝ≥0 → ℝ} (hF : ∀ᶠ i in l, Monotone (F i))
    (h : ∀ q : ℚ≥0, Tendsto (fun i => F i (q : ℝ≥0)) l (𝓝 ((q : ℝ≥0) : ℝ))) (S : ℝ≥0) :
    TendstoUniformlyOn F (fun s => (s : ℝ)) l (Iic S) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hg : ∀ᶠ i in l, ∀ j ∈ Finset.range (⌊S * (k + 1)⌋₊ + 2),
      |F i (((j : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) - ((((j : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) : ℝ)| < ε / 2 := by
    rw [eventually_all_finset]
    intro j _
    have := Metric.tendsto_nhds.1 (h ((j : ℚ≥0) / (k + 1))) _ (half_pos hε)
    simpa [Real.dist_eq] using this
  filter_upwards [hF, hg] with i hi hj s hs
  set j := ⌊s * (k + 1)⌋₊ with hjdef
  have hjS : j ≤ ⌊S * (k + 1)⌋₊ := Nat.floor_le_floor (by gcongr; exact hs)
  have e1 := hj j (Finset.mem_range.2 (by omega))
  have e2 := hj (j + 1) (Finset.mem_range.2 (by omega))
  have hk0 : (0 : ℝ≥0) < k + 1 := by positivity
  have l1 : (((j : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) ≤ s := by
    push_cast
    rw [div_le_iff₀ hk0]
    exact Nat.floor_le zero_le
  have l2 : s ≤ ((((j + 1 : ℕ) : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) := by
    push_cast
    rw [le_div_iff₀ hk0]
    exact (Nat.lt_floor_add_one _).le
  have m1 := hi l1
  have m2 := hi l2
  have r1 : (((((j : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0)) : ℝ) ≤ s := NNReal.coe_le_coe.2 l1
  have r2 : (s : ℝ) ≤ ((((j + 1 : ℕ) : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) := NNReal.coe_le_coe.2 l2
  have r3 : (((((j + 1 : ℕ) : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) : ℝ) = (((j : ℚ≥0) / (k + 1) : ℚ≥0) : ℝ≥0) + 1 / ((k : ℝ) + 1) := by
    push_cast
    ring
  rw [abs_lt] at e1 e2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- Lebesgue measure of `[0,s]`. -/
theorem leb_Iic (s : ℝ≥0) : leb (Iic s) = s := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iic, Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have : Real.toNNReal ⁻¹' Iic s ∩ Ici 0 = Icc 0 (s : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ici, mem_Icc, Real.toNNReal_le_iff_le_coe]
    tauto
  rw [this, Real.volume_Icc, sub_zero, ENNReal.ofReal_coe_nnreal]

end MoT.S04C0
