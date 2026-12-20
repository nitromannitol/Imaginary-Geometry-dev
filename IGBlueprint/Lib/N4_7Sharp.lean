import InteractingSLE.Spec.Dimension.Ordinary

/-! Sharp upper bound for the interior dimension of ordinary chordal SLE.
We use the one-point estimate of InteractingSLE.Spec.Dimension.OnePoint.
Following the measurable-hull argument of InteractingSLE.Spec.Dimension.Ordinary,
take a separate full event for each positive loss in the exponent.
A representative of a square in the compact set inherits its height bound. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_7Dim
open InteractingSLE InteractingSLE.Dimension QuantumZipper

/-- Markov bound on the number of occupied indices, even when occupancy
is only controlled by outer measures. -/
theorem count_bound {Ω ι : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → Set ι) (s : Finset ι) (hs : ∀ ω, A ω ⊆ s)
    {p t : ℝ} (ht : 0 < t) (hp : ∀ i, P {ω | i ∈ A ω} ≤ ENNReal.ofReal p) :
    P {ω | t < ((A ω).ncard : ℝ)} ≤ ENNReal.ofReal (s.card * p / t) := by
  classical
  let E (i : ι) := toMeasurable P {ω | i ∈ A ω}
  let S (ω : Ω) := ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ≥0∞) ω
  have he (i : ι) : MeasurableSet (E i) := measurableSet_toMeasurable _ _
  have hm (i : ι) : Measurable ((E i).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_one.indicator (he i)
  have hS : Measurable S := Finset.measurable_fun_sum _ fun i _ => hm i
  have hle (ω : Ω) : ((A ω).ncard : ℝ≥0∞) ≤ S ω := by
    have hsub : A ω ⊆ ↑(s.filter (fun i => ω ∈ E i)) := by
      intro i hi
      exact Finset.mem_filter.2 ⟨hs ω hi,subset_toMeasurable P {ω | i ∈ A ω} hi⟩
    have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h
    simp only [S,Set.indicator_apply,Pi.one_apply,Finset.sum_boole]
    exact_mod_cast h
  have hint : ∫⁻ ω, S ω ∂P ≤ ENNReal.ofReal (s.card * p) := by
    unfold S
    rw [
      lintegral_finsetSum _ fun i _ => hm i, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    rw [lintegral_indicator_one (he i)]
    exact (measure_toMeasurable _).trans_le (hp i)
  rw [ENNReal.ofReal_div_of_pos ht]
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div hS.aemeasurable
    (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top).trans (by gcongr))
  intro ω hω
  exact (ENNReal.ofReal_le_ofReal (show t < ((A ω).ncard : ℝ) from hω).le).trans
    (by simpa only [ENNReal.ofReal_natCast] using hle ω)

/-- The normalized first moment has a summable tail for every positive loss. -/
theorem count_decay (n : ℕ) (β ε : ℝ) :
    (4 : ℝ)^n * (((2 : ℝ)^n)^β)⁻¹ / ((2 : ℝ)^n)^(2-β+ε) =
      (((2 : ℝ)^ε)⁻¹)^n := by
  have h₂ : (0 : ℝ) ≤ 2 := by norm_num
  have h := InteractingSLE.Dimension.two_pow_pos n
  have he : ((2 : ℝ)^n)^ε = ((2 : ℝ)^ε)^n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h₂, mul_comm, Real.rpow_mul_natCast h₂]
  rw [show (4 : ℝ)^n = ((2 : ℝ)^n)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num,
    inv_pow, ← he, ← Real.rpow_two, ← Real.rpow_neg h.le, ← Real.rpow_neg h.le,
    ← Real.rpow_add h, ← Real.rpow_sub h]
  congr 1
  ring

theorem square_bound {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    {K : Set ℂ} {a : ℝ} (ha : 0 < a) (hK : ∀ z ∈ K, a ≤ z.im) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ k,
      P {ω | k ∈ dyadicHits n (sleTrace κ B ω '' Ici 0 ∩ K)} ≤
        ENNReal.ofReal (M * (((2 : ℝ)^n)^onePointExponent κ)⁻¹) := by
  obtain ⟨C,hC,hpt⟩ := prob_infDist_sleTrace_lt hκ hκ8
  let β := onePointExponent κ
  have hβ : 0 < β := onePointExponent_pos hκ8
  refine ⟨C * (3/a)^β,by positivity,fun n k => ?_⟩
  by_cases hk : k ∈ dyadicHits n K
  swap
  · have he : {ω | k ∈ dyadicHits n (sleTrace κ B ω '' Ici 0 ∩ K)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ h => hk (dyadicHits_mono inter_subset_right h)
    rw [he,measure_empty]
    exact zero_le
  obtain ⟨z,hz,hzK⟩ := hk
  have him := hK z hzK
  have hz0 := ha.trans_le him
  have h := InteractingSLE.Dimension.two_pow_pos n
  have hi := hpt P B hB z hz0 (3 / 2^n) (by positivity)
  refine (measure_mono ?_).trans (hi.trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro ω ⟨y,hy,hγ,_⟩
    exact lt_of_le_of_lt ((infDist_le_dist_of_mem hγ).trans (dist_le_of_mem_dyadicSquare hz hy))
      (div_lt_div_of_pos_right (by norm_num) h)
  · have hr : 3 / (2 : ℝ)^n / z.im ≤ 3 / a / (2 : ℝ)^n := by
      rw [div_right_comm]
      gcongr
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hβ.le) hC).trans_eq ?_
    rw [Real.div_rpow (by positivity) h.le,div_eq_mul_inv,mul_assoc]

theorem dimension_with_loss {κ ε : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) (hε : 0 < ε)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    {K : Set ℂ} {a R : ℝ} (ha : 0 < a) (hK : ∀ z ∈ K, a ≤ z.im)
    (hR : 0 ≤ R) (hKR : K ⊆ closedBall 0 R) :
    ∀ᵐ ω ∂P, dimH (sleTrace κ B ω '' Ici 0 ∩ K) ≤ ENNReal.ofReal (1+κ/8+ε) := by
  obtain ⟨M,hM,hcnt⟩ := square_bound hκ hκ8 P B hB ha hK
  let β := onePointExponent κ
  let d := 2-β+ε
  let q := ((2 : ℝ)^ε)⁻¹
  have hq : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
  have hq0 : 0 ≤ q := by unfold q; positivity
  let S (ω : Ω) := sleTrace κ B ω '' Ici 0 ∩ K
  let Bad (n : ℕ) := {ω | ((2 : ℝ)^n)^d < (dyadicCount n (S ω) : ℝ)}
  have hbad (n : ℕ) : P (Bad n) ≤ ENNReal.ofReal ((2*R+4)^2 * M * q^n) := by
    have hpos := Real.rpow_pos_of_pos (InteractingSLE.Dimension.two_pow_pos n) d
    have hs (ω : Ω) : dyadicHits n (S ω) ⊆ dyadicBox n R :=
      (dyadicHits_mono inter_subset_right).trans (dyadicHits_subset_box hKR)
    refine (count_bound P (fun ω => dyadicHits n (S ω)) _ hs hpos (hcnt n)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (card_dyadicBox_le hR n) (by positivity)) hpos.le).trans_eq ?_
    unfold q d β
    rw [← count_decay n (onePointExponent κ) ε]
    ring
  have hsum : ∑' n, P (Bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    have hp : 0 ≤ (2 * R + 4)^2 * M := by positivity
    simp_rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_pow hq0]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hq)).ne')
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hd : d = 1+κ/8+ε := by unfold d β onePointExponent; ring
  refine dimH_le_of_eventually_dyadicCount_le (by positivity) ?_
  filter_upwards [hω] with n hn
  exact ⟨dyadicHits_finite (isBounded_closedBall.subset (inter_subset_right.trans hKR)),
    hd ▸ (not_lt.1 (show ¬ ((2 : ℝ)^n)^d < (dyadicCount n (S ω) : ℝ) from hn))⟩

theorem trace_dimension {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, dimH (sleTrace κ B ω '' Ici 0 ∩ QuantumZipper.H) ≤ ENNReal.ofReal (1+κ/8) := by
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε,Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => ENNReal.ofReal (1+κ/8+ε n)) atTop (𝓝 (ENNReal.ofReal (1+κ/8))) := by
    simpa only [Function.comp_def,add_zero] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x := 1+κ/8)).add hε)
  have hb (m n : ℕ) : ∀ᵐ ω ∂P,
      dimH (sleTrace κ B ω '' Ici 0 ∩ exhaustSet m) ≤ ENNReal.ofReal (1+κ/8+ε n) :=
    dimension_with_loss hκ hκ8 (by unfold ε; positivity) P B hB (by positivity)
      (exhaustSet_im m) (by positivity) (exhaustSet_subset_closedBall m)
  filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 (hb m)] with ω hω
  rw [← iUnion_exhaustSet, inter_iUnion, dimH_iUnion]
  exact iSup_le fun m => ge_of_tendsto' he (hω m)

end IGBlueprint.Lib.N4_7Dim
