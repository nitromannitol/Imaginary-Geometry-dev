import IGBlueprint.Lib.N30_5FinMkDefs
import IGBlueprint.Lib.N29_7FinLevy

/-!
# Node 30.5: conditional normality passes to increasing limits (`LimNor`)

* `exists_subseq_lim`: if `cis (t * c k)` converges in `L¹` for every real `t` and the `c k` are read from `G`, then a
  subsequence of the `c k` converges almost surely, the limit `b` is read from `G`, and the `L¹` limits are `cis (t * b)`.
  Proof: the mean over `t ∈ [0, 1]` of `1 - cos (t u)` is at least `min 1 u² / 15`; Fubini; Borel–Cantelli.
* `limNor : LimNor`: Lévy's upward theorem and the lemma above.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

theorem norm_cisR (x : ℝ) : ‖cis x‖ = 1 := by rw [cis, Complex.norm_exp_ofReal_mul_I]

theorem continuous_cisR : Continuous cis := by unfold cis; fun_prop

/-- `1 - cos` of a difference is at most the distance of the two characters. -/
theorem one_sub_cos_le (a b : ℝ) : 1 - Real.cos (a - b) ≤ ‖cis a - cis b‖ := by
  have h : cis a = cis (a - b) * cis b := by
    simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : cis a - cis b = (cis (a - b) - 1) * cis b := by rw [h]; ring
  rw [h2, norm_mul, norm_cisR, mul_one, norm_sub_rev]
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  rw [cis, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]

/-- The mean of `1 - cos (t u)` over `t ∈ [0, 1]` is bounded below. -/
theorem cosMean_lower (u : ℝ) : (1 / 15) * min 1 (u ^ 2) ≤ ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * u)) := by
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  by_cases hu : |u| ≤ π
  · have h1 : ∫ t in (0 : ℝ)..1, (2 / π ^ 2 * u ^ 2) * t ^ 2 ≤ ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * u)) := by
      refine intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop) fun t ht => ?_
      have h2 : |t * u| ≤ π := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg u, ht.1, ht.2]
      have := Real.cos_le_one_sub_mul_cos_sq h2
      nlinarith [this]
    refine le_trans ?_ h1
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h3 : (1 : ℝ) / 15 ≤ 2 / π ^ 2 * (1 / 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h4 : min 1 (u ^ 2) ≤ u ^ 2 := min_le_right _ _
    norm_num
    norm_num at h3
    nlinarith [sq_nonneg u]
  · push Not at hu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; linarith
    have h1 : ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * u)) = 1 - Real.sin u / u := by
      rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hu0]
      simp [integral_cos, div_eq_inv_mul]
    have h2 : Real.sin u / u ≤ 1 / 3 := by
      refine (le_abs_self _).trans ?_
      rw [abs_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.abs_sin_le_one u]
    rw [h1]
    have h4 : min 1 (u ^ 2) ≤ 1 := min_le_left _ _
    linarith

section Lemma
variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Convergence in `L¹` of all characters makes the averaged `1 - cos` of the differences small. -/
theorem tendsto_cosMean {c : ℕ → Ω → ℝ} (hc : ∀ k, Measurable (c k)) {m : ℝ → Ω → ℂ}
    (hm : ∀ t, Integrable (m t) μ)
    (h : ∀ t, Tendsto (fun k => ∫ x, ‖cis (t * c k x) - m t x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, (∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c p.1 x - c p.2 x)))) ∂μ) atTop (𝓝 0) := by
  have hb : ∀ u : ℝ, ‖1 - Real.cos u‖ ≤ 2 := fun u => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.neg_one_le_cos u, Real.cos_le_one u]
  have hint : ∀ (t : ℝ) k, Integrable (fun x => ‖cis (t * c k x) - m t x‖) μ := fun t k => by
    refine ((Integrable.of_bound (C := 1) ?_ ?_).sub (hm t)).norm
    · exact (continuous_cisR.measurable.comp (measurable_const.mul (hc k))).aestronglyMeasurable
    · exact Eventually.of_forall fun x => (norm_cisR _).le
  have hswap : ∀ p : ℕ × ℕ, ∫ x, (∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c p.1 x - c p.2 x)))) ∂μ =
      ∫ t in Ioc (0 : ℝ) 1, (∫ x, (1 - Real.cos (t * (c p.1 x - c p.2 x))) ∂μ) := fun p => by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine integral_integral_swap (f := fun x t => 1 - Real.cos (t * (c p.1 x - c p.2 x))) ?_
    refine Integrable.of_bound (C := 2) ?_ (Eventually.of_forall fun q => hb _)
    refine Measurable.aestronglyMeasurable ?_
    have h1 := (hc p.1).comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
    have h2 := (hc p.2).comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
    exact measurable_const.sub (Real.measurable_cos.comp (measurable_snd.mul (h1.sub h2)))
  simp only [hswap]
  suffices H : Tendsto (fun p : ℕ × ℕ => ∫ t in Ioc (0 : ℝ) 1, (∫ x, (1 - Real.cos (t * (c p.1 x - c p.2 x))) ∂μ)) atTop
      (𝓝 (∫ _t in Ioc (0 : ℝ) 1, (0 : ℝ))) by simpa using H
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * μ.real univ) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun p => ?_
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine StronglyMeasurable.integral_prod_right' (f := fun q : ℝ × Ω => 1 - Real.cos (q.1 * (c p.1 q.2 - c p.2 q.2))) ?_
    refine Measurable.stronglyMeasurable ?_
    have h1 := (hc p.1).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω))
    have h2 := (hc p.2).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω))
    exact measurable_const.sub (Real.measurable_cos.comp (measurable_fst.mul (h1.sub h2)))
  · exact Eventually.of_forall fun p => Eventually.of_forall fun t => norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun x => hb _)
  · exact integrable_const _
  · refine Eventually.of_forall fun t => ?_
    have h1 : Tendsto (fun p : ℕ × ℕ => ∫ x, ‖cis (t * c p.1 x) - m t x‖ ∂μ + ∫ x, ‖cis (t * c p.2 x) - m t x‖ ∂μ)
        atTop (𝓝 0) := by
      have := ((h t).comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).add
        ((h t).comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop)))
      rw [prod_atTop_atTop_eq, add_zero] at this
      exact this
    refine squeeze_zero (fun p => integral_nonneg fun x => sub_nonneg.2 (Real.cos_le_one _)) (fun p => ?_) h1
    rw [← integral_add (hint t p.1) (hint t p.2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sub_nonneg.2 (Real.cos_le_one _))
      ((hint t p.1).add (hint t p.2)) (Eventually.of_forall fun x => ?_)
    have h2 := one_sub_cos_le (t * c p.1 x) (t * c p.2 x)
    have h3 := norm_sub_le (cis (t * c p.1 x) - m t x) (cis (t * c p.2 x) - m t x)
    rw [sub_sub_sub_cancel_right] at h3
    simp only [mul_sub]
    exact h2.trans h3

/-- **Characters converging in `L¹` come from variables converging along a subsequence.** -/
theorem exists_subseq_lim (hG : G ≤ mΩ) {c : ℕ → Ω → ℝ} (hc : ∀ k, Measurable[G] (c k)) {m : ℝ → Ω → ℂ}
    (hm : ∀ t, Integrable (m t) μ)
    (h : ∀ t, Tendsto (fun k => ∫ x, ‖cis (t * c k x) - m t x‖ ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : Ω → ℝ, Measurable[G] b ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => c (φ k) x) atTop (𝓝 (b x))) ∧ ∀ t, ∀ᵐ x ∂μ, m t x = cis (t * b x) := by
  have hc' : ∀ k, Measurable (c k) := fun k => (hc k).mono hG le_rfl
  have hT := tendsto_cosMean hc' hm h
  have hgm : ∀ k l, Integrable (fun x => ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c k x - c l x)))) μ := fun k l => by
    refine Integrable.of_bound (C := 2 * |1 - 0|) ?_ (Eventually.of_forall fun x => ?_)
    · have h1 : Continuous fun u : ℝ => ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * u)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
      exact (h1.measurable.comp ((hc' k).sub (hc' l))).aestronglyMeasurable
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.neg_one_le_cos (t * (c k x - c l x)), Real.cos_le_one (t * (c k x - c l x))]
  obtain ⟨φ, hφ, hF⟩ := extraction_forall_of_eventually' (P := fun n k => ∀ l ≥ k,
      ∫ x, (∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c k x - c l x)))) ∂μ ≤ (1 / 8) ^ n) fun n => by
    have h1 := hT.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 8) ^ n by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 h1
    exact ⟨N, fun k hk l hl => hN k hk l (le_trans hk hl)⟩
  -- the differences along the subsequence
  have hmeas : ∀ n, μ {x | (1 / 2 : ℝ) ^ n ≤ |c (φ n) x - c (φ (n + 1)) x|} ≤ ENNReal.ofReal (15 * (1 / 2) ^ n) := fun n => by
    set s := {x | (1 / 2 : ℝ) ^ n ≤ |c (φ n) x - c (φ (n + 1)) x|} with hs
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun x => ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c (φ n) x - c (φ (n + 1)) x))))
      (Eventually.of_forall fun x => (le_trans (by positivity) (cosMean_lower _))) (hgm _ _) (1 / 15 * (1 / 4) ^ n)
    have h2 : μ.real s ≤ μ.real {x | 1 / 15 * (1 / 4 : ℝ) ^ n ≤
        ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * (c (φ n) x - c (φ (n + 1)) x)))} := by
      refine measureReal_mono fun x hx => ?_
      refine le_trans ?_ (cosMean_lower _)
      have h3 : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ (c (φ n) x - c (φ (n + 1)) x) ^ 2 := by
        rw [← sq_abs (c (φ n) x - _)]
        exact pow_le_pow_left₀ (by positivity) hx 2
      have h4 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h5 : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [h4] at h3
      exact mul_le_mul_of_nonneg_left (le_min h5 h3) (by norm_num)
    have h3 := h1.trans (hF n (φ (n + 1)) (hφ (Nat.lt_succ_self n)).le)
    have h4 : (1 / 8 : ℝ) ^ n = (1 / 4) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    rw [h4] at h3
    by_contra h6
    push Not at h6
    nlinarith [mul_lt_mul_of_pos_left h6 h5]
  have hsum : (∑' n, μ {x | (1 / 2 : ℝ) ^ n ≤ |c (φ n) x - c (φ (n + 1)) x|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmeas)
    have h1 : Summable fun n : ℕ => 15 * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left 15
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h1]
    exact ENNReal.ofReal_ne_top
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => c (φ k) x) atTop (𝓝 (limUnder atTop fun k => c (φ k) x)) := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    refine CauchySeq.tendsto_limUnder (cauchySeq_of_summable_dist ?_)
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hx] with n hn
    replace hn := not_le.1 hn
    rw [Real.norm_of_nonneg dist_nonneg, Real.dist_eq]
    exact hn.le
  refine ⟨φ, hφ, fun x => limUnder atTop fun k => c (φ k) x, ?_, hlim, fun t => ?_⟩
  · let := G
    exact (StronglyMeasurable.limUnder fun k => (hc (φ k)).stronglyMeasurable).measurable
  · have hbm : AEStronglyMeasurable (fun x => cis (t * limUnder atTop fun k => c (φ k) x)) μ := by
      refine (continuous_cisR.measurable.comp (measurable_const.mul ?_)).aestronglyMeasurable
      exact (StronglyMeasurable.limUnder fun k => (hc' (φ k)).stronglyMeasurable).measurable
    have hdc : Tendsto (fun k => ∫ x, ‖cis (t * c (φ k) x) - m t x‖ ∂μ) atTop
        (𝓝 (∫ x, ‖cis (t * limUnder atTop fun k => c (φ k) x) - m t x‖ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 1 + ‖m t x‖) (fun k => ?_)
        ((integrable_const _).add (hm t).norm) (fun k => Eventually.of_forall fun x => ?_) ?_
      · exact ((continuous_cisR.measurable.comp (measurable_const.mul (hc' (φ k)))).aestronglyMeasurable.sub
          (hm t).aestronglyMeasurable).norm
      · rw [norm_norm]
        exact (norm_sub_le _ _).trans (by rw [norm_cisR])
      · filter_upwards [hlim] with x hx
        exact (((continuous_cisR.tendsto _).comp (hx.const_mul t)).sub_const _).norm
    have h0 := tendsto_nhds_unique hdc ((h t).comp hφ.tendsto_atTop)
    have hi : Integrable (fun x => ‖cis (t * limUnder atTop fun k => c (φ k) x) - m t x‖) μ :=
      ((Integrable.of_bound (C := 1) hbm (Eventually.of_forall fun x => (norm_cisR _).le)).sub (hm t)).norm
    have h1 := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg _) hi).1 h0
    filter_upwards [h1] with x hx
    exact (sub_eq_zero.1 (norm_eq_zero.1 hx)).symm

end Lemma

theorem charG_cis (a v : ℝ) : charGaussian a v = cis a * (Real.exp (-(v / 2)) : ℂ) := by
  simp only [charGaussian, cis]
  push_cast
  rw [← Complex.exp_add]
  congr 1
  ring

/-- **Conditional normality passes to increasing limits.** -/
theorem limNor : LimNor := by
  intro Ω mΩ P _ H E Y V W hmono hle hE hY hN hW
  have hle' : (⨆ k, H k) ≤ mΩ := iSup_le hle
  choose c hc hcE using hN
  have hZ : ∀ t : ℝ, Integrable (fun y => cis (t * Y y)) P := fun t =>
    Integrable.of_bound (C := 1) (continuous_cisR.measurable.comp_aemeasurable (hY.const_mul t)).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_cisR _).le)
  let m : ℝ → Ω → ℂ := fun t x =>
    (condExp (⨆ k, H k) P (fun y => cis (t * Y y))) x * (Real.exp (t ^ 2 * V x / 2) : ℂ)
  have hae : ∀ t : ℝ, ∀ᵐ x ∂P.restrict E, Tendsto (fun k => cis (t * c k x)) atTop (𝓝 (m t x)) := fun t => by
    rw [ae_restrict_iff' hE]
    filter_upwards [N29_7Fin.tendsto_condExp_complex hmono hle (hZ t), ae_all_iff.2 fun k => hcE k t, hW]
      with x h1 h2 h3 hx
    have h4 : Tendsto (fun k => ((Real.exp (t ^ 2 * W k x / 2) : ℝ) : ℂ)) atTop (𝓝 (Real.exp (t ^ 2 * V x / 2) : ℂ)) :=
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const 2))).tendsto _).comp (h3 hx)
    refine (h1.mul h4).congr fun k => ?_
    rw [h2 k hx, charG_cis, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hcm : ∀ (t : ℝ) k, AEStronglyMeasurable (fun x => cis (t * c k x)) (P.restrict E) := fun t k =>
    (continuous_cisR.measurable.comp (measurable_const.mul ((hc k).mono (hle k) le_rfl))).aestronglyMeasurable
  have hmi : ∀ t : ℝ, Integrable (m t) (P.restrict E) := fun t => by
    refine Integrable.of_bound (C := 1) (aestronglyMeasurable_of_tendsto_ae atTop (hcm t) (hae t)) ?_
    filter_upwards [hae t] with x hx
    exact le_of_eq (tendsto_nhds_unique (hx.norm.congr fun k => norm_cisR _) tendsto_const_nhds)
  obtain ⟨φ, -, b, hb, -, hbm⟩ := exists_subseq_lim (μ := P.restrict E) hle'
    (fun k => (hc k).mono (le_iSup H k) le_rfl) hmi fun t => by
      suffices h : Tendsto (fun k => ∫ x in E, ‖cis (t * c k x) - m t x‖ ∂P) atTop (𝓝 (∫ x in E, (0 : ℝ) ∂P)) by
        simpa using h
      refine tendsto_integral_of_dominated_convergence (fun x => 1 + ‖m t x‖)
        (fun k => ((hcm t k).sub (hmi t).aestronglyMeasurable).norm) ((integrable_const _).add (hmi t).norm)
        (fun k => Eventually.of_forall fun x => ?_) ?_
      · rw [norm_norm]
        exact (norm_sub_le _ _).trans (by rw [norm_cisR])
      · filter_upwards [hae t] with x hx
        simpa using (hx.sub_const (m t x)).norm
  refine ⟨b, hb, fun t => ?_⟩
  filter_upwards [(ae_restrict_iff' hE).1 (hbm t)] with x hx hxE
  rw [charG_cis, ← hx hxE, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

end IGBlueprint.Lib.N30_5Fin
