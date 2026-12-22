import IGBlueprint.Lib.N25_1FinBridge

/-!
# Node 25.3: limits of conditionally Gaussian sequences

`exists_lim`: if the differences of a sequence are conditionally centred Gaussian, with variances
the differences of a convergent sequence, then the sequence converges in probability: there is one
limit `Z` such that every subsequence has a further subsequence converging almost surely to `Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_3Fin

open N25_1Fin N22_1Fin

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A sequence tending to zero is geometrically small along a deterministic subsequence. -/
theorem exists_fast_subseq [IsFiniteMeasure P] {v : ℕ → Ω → ℝ} (hm : ∀ n, AEMeasurable (v n) P)
    (h : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 0)) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂P, ∀ᶠ j in atTop, |v (k j) x| ≤ (1 / 8 : ℝ) ^ j := by
  have h1 := tendstoInMeasure_of_tendsto_ae (f := v) (g := fun _ => (0 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) h
  have h2 : ∀ j : ℕ, ∀ᶠ n in atTop, P {x | (1 / 8 : ℝ) ^ j ≤ |v n x|} ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro j
    have h3 := h1 (ENNReal.ofReal ((1 / 8 : ℝ) ^ j)) (by positivity)
    have h4 := h3.eventually (Iic_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j by
      exact ENNReal.pow_pos (by simp) j))
    filter_upwards [h4] with n hn
    refine le_trans (measure_mono fun x hx => ?_) hn
    show ENNReal.ofReal _ ≤ edist (v n x) 0
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨k, hk, hkP⟩ := extraction_forall_of_eventually h2
  refine ⟨k, hk, ?_⟩
  have hs : ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]; simp
  have hBC := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hkP))
  filter_upwards [hBC] with x hx
  filter_upwards [hx] with j hj
  exact (not_le.1 hj).le

/-- **Convergence.** -/
theorem exists_lim (hG : G ≤ mΩ) {Y v : ℕ → Ω → ℝ} {w : Ω → ℝ} (hY : ∀ n, Measurable (Y n))
    (h : ∀ m n, m ≤ n → CG P G (fun x => Y n x - Y m x) fun x => v n x - v m x)
    (hvm : ∀ n, AEMeasurable (v n) P)
    (hv : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ks : ℕ → ℕ, StrictMono ks ∧
      ∀ᵐ x ∂P, Tendsto (fun j => Y (ns (ks j)) x) atTop (𝓝 (Z x)) := by
  have hwm : AEMeasurable w P := aemeasurable_of_tendsto_metrizable_ae atTop hvm hv
  have hmono : ∀ᵐ x ∂P, ∀ m n, m ≤ n → v m x ≤ v n x := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hmn : m ≤ n
    · filter_upwards [(h m n hmn).nn] with x hx _
      linarith
    · exact ae_of_all _ fun x h' => absurd h' hmn
  have hle : ∀ᵐ x ∂P, ∀ n, v n x ≤ w x := by
    filter_upwards [hmono, hv] with x h1 h2 n
    exact ge_of_tendsto h2 (eventually_atTop.2 ⟨n, fun m hm => h1 n m hm⟩)
  obtain ⟨k, hk, hfast⟩ := exists_fast_subseq (P := P) (v := fun n x => w x - v n x)
    (fun n => hwm.sub (hvm n)) (hv.mono fun x hx => by
      have := (tendsto_const_nhds (x := w x)).sub hx
      rwa [sub_self] at this)
  -- almost sure convergence along `k`
  have hz : ∀ᵐ x ∂P, Tendsto (fun j => (2 : ℝ) ^ j * (Y (k (j + 1)) x - Y (k j) x)) atTop (𝓝 0) := by
    refine CG.tendsto_zero hG (fun j => (h _ _ (hk.monotone j.le_succ)).smul ((2 : ℝ) ^ j)) ?_
    filter_upwards [hfast, hmono, hle] with x h1 h2 h3
    have hsm : Summable fun j => ((2 : ℝ) ^ j) ^ 2 * (v (k (j + 1)) x - v (k j) x) := by
      refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
      filter_upwards [h1] with j hj
      have h4 := h2 _ _ (hk.monotone j.le_succ)
      have h5 := h3 (k (j + 1))
      have h6 : v (k (j + 1)) x - v (k j) x ≤ (1 / 8 : ℝ) ^ j :=
        le_trans (by linarith) ((le_abs_self _).trans hj)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h4))]
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
      norm_num
    exact hsm.tsum_ofReal_lt_top
  have hcv : ∀ᵐ x ∂P, ∃ l, Tendsto (fun j => Y (k j) x) atTop (𝓝 l) := by
    filter_upwards [hz] with x hx
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    have h1 := (tendsto_zero_iff_abs_tendsto_zero _).1 hx
    filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with j hj
    have h2 : |(2 : ℝ) ^ j * (Y (k (j + 1)) x - Y (k j) x)| < 1 := hj
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)] at h2
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, one_div, inv_pow,
      ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact h2.le
  let Z : Ω → ℝ := fun x => limUnder atTop fun j => Y (k j) x
  have hZm : Measurable Z := (StronglyMeasurable.limUnder fun j => (hY (k j)).stronglyMeasurable).measurable
  have hZ : ∀ᵐ x ∂P, Tendsto (fun j => Y (k j) x) atTop (𝓝 (Z x)) :=
    hcv.mono fun x hx => tendsto_nhds_limUnder hx
  refine ⟨Z, hZm, fun ns hns => ?_⟩
  have hd : ∀ i, CG P G (fun x => Z x - Y (ns i) x) fun x => w x - v (ns i) x := fun i => by
    refine CG.lim hG (Y := fun j x => Y (k (j + ns i)) x - Y (ns i) x)
      (v := fun j x => v (k (j + ns i)) x - v (ns i) x) (fun j => h _ _ ?_) ?_ ?_
    · exact (Nat.le_add_left _ _).trans hk.le_apply
    · filter_upwards [hZ] with x hx
      exact (hx.comp (tendsto_add_atTop_nat (ns i))).sub_const _
    · filter_upwards [hv] with x hx
      exact ((hx.comp hk.tendsto_atTop).comp (tendsto_add_atTop_nat (ns i))).sub_const _
  obtain ⟨ks, hks, hl⟩ := CG.subseq_zero hG hd (hv.mono fun x hx => by
    have := (tendsto_const_nhds (x := w x)).sub (hx.comp hns.tendsto_atTop)
    rwa [sub_self] at this)
  refine ⟨ks, hks, hl.mono fun x hx => ?_⟩
  have := (tendsto_const_nhds (x := Z x)).sub hx
  simpa using this

end IGBlueprint.Lib.N25_3Fin
