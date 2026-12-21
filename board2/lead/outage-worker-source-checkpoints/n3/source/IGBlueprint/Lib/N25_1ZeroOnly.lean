import IGBlueprint.Lib.N25_1Grid
import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N30_2ReadIndependence
import InteractingSLE.GFF.LocalSets.GermZeroOne
import LQGMetric.Field.MarkovGermVer3A

/-! Zero-only germ triviality (both proper domains and the plane) and
general subdomain covariance monotonicity/point-removal lemmas:

1. `dualNormSq_sdiff_finset`: removing a finite set `S` from an open set `U`
   preserves `dualNormSq` for measures giving zero mass to `S` (logarithmic cutoffs).
2. `zeroGFFTestCov_sdiff_finset`: removing a finite set `S` preserves `zeroGFFTestCov`,
   so `IsZBGFFExtOn (U \ S) U h₀ P` holds for any zero-boundary GFF `h₀` on `U`.
3. `tendsto_zeroGFFTestCov_iUnion_of_adm`: monotone convergence of `zeroGFFTestCov (V n) φ ψ`
   for any increasing sequence of open sets `V n ↑ A`.
4. `zero_only_trivial_proper` and `zero_only_trivial_plane`: triviality of the
   decreasing germ σ-algebra around a finite seed set in both proper domains
   (via `GermZeroOne.isTrivialSigma_iInf_restrictSigma`) and the plane
   (via `N25_2.clause_one` local equivalence). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGermVer
open InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

/-- Energy of `logCutoff z₀ r R` (translated version of `integral_norm_fderiv_logInf_sq_le`). -/
theorem integral_norm_fderiv_logCutoff_sq_le (z₀ : ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R) :
    ∫ x, ‖fderiv ℝ (logCutoff z₀ r R) x‖ ^ 2 ≤
      2 * Real.pi * logCutoffConst ^ 2 / Real.log (R / (2 * r)) := by
  have htr : ∀ x : ℂ, logCutoff z₀ r R x = 1 - logInf r R (x - z₀) := fun x => by
    unfold logInf logCutoff
    simp
  have hfd : ∀ x : ℂ, ‖fderiv ℝ (logCutoff z₀ r R) x‖ ^ 2 =
      ‖fderiv ℝ (logInf r R) (x - z₀)‖ ^ 2 := fun x => by
    have hcomp : logCutoff z₀ r R = fun y => 1 - logInf r R (y - z₀) := funext htr
    rw [hcomp]
    have h1 : fderiv ℝ (fun y : ℂ => 1 - logInf r R (y - z₀)) x =
        -(fderiv ℝ (fun y : ℂ => logInf r R (y - z₀)) x) := fderiv_const_sub _
    rw [h1, norm_neg]
    have h2 : fderiv ℝ (fun y : ℂ => logInf r R (y - z₀)) x = fderiv ℝ (logInf r R) (x - z₀) := by
      simpa using (fderiv_comp_sub x (f := logInf r R) z₀)
    rw [h2]
  simp_rw [hfd]
  rw [MeasureTheory.integral_sub_right_eq_self (fun y => ‖fderiv ℝ (logInf r R) y‖ ^ 2) z₀]
  exact integral_norm_fderiv_logInf_sq_le hr h2R

/-- Product of `logCutoff w r R` over a finite set `S : Finset ℂ`. -/
private def finLogCutoff (S : Finset ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  ∏ w ∈ S, logCutoff w r R z

private theorem contDiff_finLogCutoff (S : Finset ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (finLogCutoff S r R) := by
  unfold finLogCutoff
  refine ContDiff.finset_prod fun w _ => ?_
  unfold logCutoff
  exact (bubbleCutoff_contDiff_logCutoffRadial hr h2R).comp
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

private theorem finLogCutoff_mem_Icc (S : Finset ℂ) (r R : ℝ) (z : ℂ) :
    0 ≤ finLogCutoff S r R z ∧ finLogCutoff S r R z ≤ 1 := by
  unfold finLogCutoff
  refine ⟨Finset.prod_nonneg fun w _ => (bubbleCutoff_logCutoff_mem_Icc w r R z).1,
    Finset.prod_le_one (fun w _ => (bubbleCutoff_logCutoff_mem_Icc w r R z).1)
      (fun w _ => (bubbleCutoff_logCutoff_mem_Icc w r R z).2)⟩

private theorem finLogCutoff_eq_zero_near (S : Finset ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R)
    {w : ℂ} (hw : w ∈ S) {z : ℂ} (hz : ‖z - w‖ ≤ 2 * r) :
    finLogCutoff S r R z = 0 := by
  unfold finLogCutoff
  exact Finset.prod_eq_zero hw (bubbleCutoff_logCutoff_eq_zero w hr h2R hz)

private theorem finLogCutoff_eq_one_far (S : Finset ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R)
    {z : ℂ} (hz : ∀ w ∈ S, R ≤ ‖z - w‖) :
    finLogCutoff S r R z = 1 := by
  unfold finLogCutoff
  exact Finset.prod_eq_one fun w hw => bubbleCutoff_logCutoff_eq_one w hr h2R (hz w hw)

private theorem norm_fderiv_finLogCutoff_le (S : Finset ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R)
    (z : ℂ) :
    ‖fderiv ℝ (finLogCutoff S r R) z‖ ≤ ∑ w ∈ S, ‖fderiv ℝ (logCutoff w r R) z‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [finLogCutoff]
  | insert a s ha ih =>
    have hfun : finLogCutoff (insert a s) r R = fun y => logCutoff a r R y * finLogCutoff s r R y := by
      funext y
      simp [finLogCutoff, Finset.prod_insert ha]
    rw [hfun]
    have ha_diff : DifferentiableAt ℝ (logCutoff a r R) z := by
      have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff a r R) := by
        unfold logCutoff
        exact (bubbleCutoff_contDiff_logCutoffRadial hr h2R).comp
          ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
      exact (hc.differentiable (by simp)).differentiableAt
    have hs_diff : DifferentiableAt ℝ (finLogCutoff s r R) z :=
      ((contDiff_finLogCutoff s hr h2R).differentiable (by simp)).differentiableAt
    rw [fderiv_fun_mul ha_diff hs_diff, Finset.sum_insert ha]
    have ha_b := bubbleCutoff_logCutoff_mem_Icc a r R z
    have hs_b := finLogCutoff_mem_Icc s r R z
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ha_b.1, abs_of_nonneg hs_b.1]
    have h1 : logCutoff a r R z * ‖fderiv ℝ (finLogCutoff s r R) z‖ ≤
        ∑ w ∈ s, ‖fderiv ℝ (logCutoff w r R) z‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) ha_b.2).trans ih
    have h2 : finLogCutoff s r R z * ‖fderiv ℝ (logCutoff a r R) z‖ ≤
        ‖fderiv ℝ (logCutoff a r R) z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hs_b.2
    linarith

private theorem integral_norm_fderiv_finLogCutoff_sq_le (S : Finset ℂ) {r R : ℝ} (hr : 0 < r)
    (h2R : 2 * r < R) :
    ∫ z, ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2 ≤
      (S.card : ℝ) * (S.card : ℝ) * (2 * Real.pi * logCutoffConst ^ 2 / Real.log (R / (2 * r))) := by
  have hint_w : ∀ w : ℂ, Integrable (fun z => ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2) := fun w => by
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff w r R) := by
      unfold logCutoff
      exact (bubbleCutoff_contDiff_logCutoffRadial hr h2R).comp
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hsupp : HasCompactSupport (fun z => ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2) := by
      refine HasCompactSupport.intro (isCompact_closedBall w R) fun z hz => ?_
      simp only [mem_closedBall, dist_eq_norm, not_le] at hz
      rw [bubbleTransfer_fderiv_logCutoff_eq_zero w hr h2R (fun h => not_lt.2 h.2.le hz),
        norm_zero, zero_pow two_ne_zero]
    exact (((hc.continuous_fderiv (by simp)).norm).pow 2).integrable_of_hasCompactSupport hsupp
  have hpt : ∀ z, ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2 ≤
      (S.card : ℝ) * ∑ w ∈ S, ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2 := fun z => by
    have h1 := norm_fderiv_finLogCutoff_le S hr h2R z
    have h2 : ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2 ≤
        (∑ w ∈ S, ‖fderiv ℝ (logCutoff w r R) z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (sq_sum_le_card_mul_sum_sq)
  have hsum_int : Integrable (fun z => (S.card : ℝ) * ∑ w ∈ S, ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2) :=
    (integrable_finset_sum S fun w _ => hint_w w).const_mul _
  have hfin_int : Integrable (fun z => ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2) := by
    have hmeas := (((contDiff_finLogCutoff S hr h2R).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
    exact hsum_int.mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  calc ∫ z, ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2
      ≤ ∫ z, (S.card : ℝ) * ∑ w ∈ S, ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2 :=
        integral_mono hfin_int hsum_int hpt
    _ = (S.card : ℝ) * ∑ w ∈ S, ∫ z, ‖fderiv ℝ (logCutoff w r R) z‖ ^ 2 := by
        rw [integral_const_mul, integral_finset_sum S fun w _ => hint_w w]
    _ ≤ (S.card : ℝ) * ∑ _w ∈ S, (2 * Real.pi * logCutoffConst ^ 2 / Real.log (R / (2 * r))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
          integral_norm_fderiv_logCutoff_sq_le w hr h2R) (Nat.cast_nonneg _)
    _ = (S.card : ℝ) * (S.card : ℝ) * (2 * Real.pi * logCutoffConst ^ 2 / Real.log (R / (2 * r))) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Removing a finite set `S` from an open set `U` preserves `dualNormSq` for any finite measure
giving zero mass to `S` (in particular any measure `≪ volume`). -/
theorem dualNormSq_sdiff_finset {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ)
    {μ : Measure ℂ} [IsFiniteMeasure μ] (hμS : μ (S : Set ℂ) = 0) :
    dualNormSq (U \ (S : Set ℂ)) (zeroSpace (U \ (S : Set ℂ))) μ =
      dualNormSq U (zeroSpace U) μ := by
  have hle : dualNormSq (U \ (S : Set ℂ)) (zeroSpace (U \ (S : Set ℂ))) μ ≤
      dualNormSq U (zeroSpace U) μ :=
    dualNormSq_zeroSpace_mono (hU.sdiff S.finite_toSet.isClosed) diff_subset
  refine le_antisymm hle ?_
  unfold dualNormSq
  refine iSup₂_le fun f hf => ?_
  rcases hf with ⟨hfz, hfpos⟩
  let R : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let r : ℕ → ℝ := fun k => R k / (2 * Real.exp ((k : ℝ) + 1))
  have hR_pos : ∀ k, 0 < R k := fun k => by dsimp [R]; positivity
  have hr_pos : ∀ k, 0 < r k := fun k => by dsimp [r]; positivity
  have h2r_lt : ∀ k, 2 * r k < R k := fun k => by
    dsimp [r]
    have h1 : (1 : ℝ) < Real.exp ((k : ℝ) + 1) := by
      rw [Real.one_lt_exp_iff]; positivity
    rw [show 2 * (R k / (2 * Real.exp ((k : ℝ) + 1))) = R k / Real.exp ((k : ℝ) + 1) by
      field_simp]
    exact div_lt_self (hR_pos k) h1
  have hlog_eq : ∀ k, Real.log (R k / (2 * r k)) = (k : ℝ) + 1 := fun k => by
    have hratio : R k / (2 * r k) = Real.exp ((k : ℝ) + 1) := by
      dsimp [r]
      have hRne : R k ≠ 0 := (hR_pos k).ne'
      have hene : Real.exp ((k : ℝ) + 1) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hratio, Real.log_exp]
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    simpa [R, one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  let χ : ℕ → ℂ → ℝ := fun k => finLogCutoff S (r k) (R k)
  let g : ℕ → ℂ → ℝ := fun k z => χ k z * f z
  have hg_zero : ∀ k, g k ∈ zeroSpace (U \ (S : Set ℂ)) := fun k => by
    refine ⟨(contDiff_finLogCutoff S (hr_pos k) (h2r_lt k)).mul hfz.1,
      hfz.2.1.mul_left, ?_⟩
    intro z hz
    refine ⟨hfz.2.2 (tsupport_mul_subset_right hz), fun hzS => ?_⟩
    have h0 : g k =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.ball_mem_nhds z (hr_pos k)] with y hy
      have hy' : ‖y - z‖ ≤ 2 * r k := by
        rw [mem_ball, dist_eq_norm] at hy; linarith
      simp [g, χ, finLogCutoff_eq_zero_near S (hr_pos k) (h2r_lt k) hzS hy']
    exact (notMem_tsupport_iff_eventuallyEq.2 h0) hz
  have hχ_ev : ∀ z, z ∉ (S : Set ℂ) → ∀ᶠ k in atTop, χ k z = 1 := fun z hzS => by
    have hev : ∀ w ∈ S, ∀ᶠ k in atTop, R k ≤ ‖z - w‖ := fun w hw => by
      have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq => hzS (heq ▸ hw))
      exact (hR_lim.eventually (gt_mem_nhds hpos)).mono fun k hk => hk.le
    filter_upwards [(Finset.eventually_all S).2 hev] with k hk
    exact finLogCutoff_eq_one_far S (hr_pos k) (h2r_lt k) hk
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M := by
    obtain ⟨M, hM⟩ := hfz.1.continuous.bounded_above_of_compact_support hfz.2.1
    exact ⟨max M 0, le_max_right _ _, fun z => (hM z).trans (le_max_left _ _)⟩
  obtain ⟨M, hM0, hMf⟩ := hf_bdd
  have hμ_ae : ∀ᵐ z ∂μ, z ∉ (S : Set ℂ) := by
    rw [ae_iff]; simpa using hμS
  have hint_g : Tendsto (fun k => ∫ z, g k z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((hg_zero k).1.continuous).aestronglyMeasurable) (integrable_const M)
      (fun k => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs]
      have hb := finLogCutoff_mem_Icc S (r k) (R k) z
      calc |χ k z * f z| = χ k z * |f z| := by rw [abs_mul, abs_of_nonneg hb.1]
        _ ≤ 1 * M := mul_le_mul hb.2 (hMf z) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [hμ_ae] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_ev z hz] with k hk
      simp [g, hk]
  have hE_eq : ∀ k, dirichletEnergyOn (U \ (S : Set ℂ)) (g k) =
      (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (g k) z‖ ^ 2 := fun k => by
    unfold dirichletEnergyOn
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : g k =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hts => hz ((hg_zero k).2.2 hts)
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  have hEf_eq : dirichletEnergyOn U f = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    unfold dirichletEnergyOn
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hts => hz (hfz.2.2 hts)
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  have hvol_ae : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ (S : Set ℂ) := by
    rw [ae_iff]
    simpa using S.finite_toSet.measure_zero (volume : Measure ℂ)
  have hf_df_int : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) :=
    (((hfz.1.continuous_fderiv (by simp)).norm).pow 2).integrable_of_hasCompactSupport
      ((hfz.2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  have hdiff_lim : Tendsto (fun k => ∫ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun k => ∫ z, ((1 - χ k z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _z : ℂ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ f z‖ ^ 2)
        (fun k => ((((contDiff_const.sub (contDiff_finLogCutoff S (hr_pos k) (h2r_lt k))).continuous.pow 2).mul
          (((hfz.1.continuous_fderiv (by simp)).norm).pow 2))).aestronglyMeasurable)
        hf_df_int (fun k => Eventually.of_forall fun z => ?_) ?_
      · have hb := finLogCutoff_mem_Icc S (r k) (R k) z
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      · filter_upwards [hvol_ae] with z hz
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hχ_ev z hz] with k hk
        simp [hk]
    have hterm2 : Tendsto (fun k => ∫ z, (M ^ 2 * ‖fderiv ℝ (χ k) z‖ ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun k => ?_) ?_
      · rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (integral_norm_fderiv_finLogCutoff_sq_le S (hr_pos k) (h2r_lt k)) (sq_nonneg _)
      · simp_rw [hlog_eq]
        have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
        have hmul := hinv.const_mul (M ^ 2 * ((S.card : ℝ) * (S.card : ℝ) * (2 * Real.pi * logCutoffConst ^ 2)))
        simpa [div_eq_mul_inv, mul_assoc] using hmul
    refine squeeze_zero (fun k => integral_nonneg fun z => sq_nonneg _) (fun k => ?_)
      (by simpa using (hterm1.const_mul 2).add (hterm2.const_mul 2))
    have hpt : ∀ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 ≤
        2 * ((1 - χ k z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) + 2 * (M ^ 2 * ‖fderiv ℝ (χ k) z‖ ^ 2) := fun z => by
      have hd1 : DifferentiableAt ℝ (χ k) z :=
        ((contDiff_finLogCutoff S (hr_pos k) (h2r_lt k)).differentiable (by simp)).differentiableAt
      have hd2 : DifferentiableAt ℝ f z := (hfz.1.differentiable (by simp)).differentiableAt
      have heq : fderiv ℝ (g k) z - fderiv ℝ f z =
          (χ k z - 1) • fderiv ℝ f z + f z • fderiv ℝ (χ k) z := by
        change fderiv ℝ (fun y => χ k y * f y) z - fderiv ℝ f z = _
        rw [fderiv_fun_mul hd1 hd2, sub_smul, one_smul]
        abel
      rw [heq]
      have h1 : ‖(χ k z - 1) • fderiv ℝ f z + f z • fderiv ℝ (χ k) z‖ ≤
          |1 - χ k z| * ‖fderiv ℝ f z‖ + M * ‖fderiv ℝ (χ k) z‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMf z) (norm_nonneg _)
      have h2 : ‖(χ k z - 1) • fderiv ℝ f z + f z • fderiv ℝ (χ k) z‖ ^ 2 ≤
          (|1 - χ k z| * ‖fderiv ℝ f z‖ + M * ‖fderiv ℝ (χ k) z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (|1 - χ k z| * ‖fderiv ℝ f z‖ + M * ‖fderiv ℝ (χ k) z‖) ^ 2 ≤
          2 * ((1 - χ k z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) + 2 * (M ^ 2 * ‖fderiv ℝ (χ k) z‖ ^ 2) := by
        nlinarith [sq_nonneg (|1 - χ k z| * ‖fderiv ℝ f z‖ - M * ‖fderiv ℝ (χ k) z‖), sq_abs (1 - χ k z)]
      exact h2.trans h3
    have hint1 : Integrable (fun z => (1 - χ k z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) := by
      refine hf_df_int.mono' ((((contDiff_const.sub (contDiff_finLogCutoff S (hr_pos k) (h2r_lt k))).continuous.pow 2).mul
        (((hfz.1.continuous_fderiv (by simp)).norm).pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      have hb := finLogCutoff_mem_Icc S (r k) (R k) z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hint2 : Integrable (fun z => M ^ 2 * ‖fderiv ℝ (χ k) z‖ ^ 2) := by
      have hsub : HasCompactSupport (fun z => ‖fderiv ℝ (χ k) z‖ ^ 2) := by
        refine HasCompactSupport.intro (S.finite_toSet.isCompact.biUnion fun w _ => isCompact_closedBall w (R k))
          fun z hz => ?_
        have hfar : ∀ w ∈ S, R k < ‖z - w‖ := fun w hw => by
          by_contra hle; push_neg at hle
          exact hz (mem_biUnion hw (by simpa [mem_closedBall, dist_eq_norm] using hle))
        have hev : χ k =ᶠ[𝓝 z] fun _ => 1 := by
          have hop : IsOpen {y : ℂ | ∀ w ∈ S, R k < ‖y - w‖} := by
            have : {y : ℂ | ∀ w ∈ S, R k < ‖y - w‖} = ⋂ w ∈ S, {y : ℂ | R k < ‖y - w‖} := by
              ext y; simp
            rw [this]
            exact isOpen_biInter_finset fun w _ =>
              isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
          filter_upwards [hop.mem_nhds hfar] with y hy
          exact finLogCutoff_eq_one_far S (hr_pos k) (h2r_lt k) fun w hw => (hy w hw).le
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
      exact ((((contDiff_finLogCutoff S (hr_pos k) (h2r_lt k)).continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
        hsub).const_mul _
    have hintL : Integrable (fun z => ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2) := by
      have hmeas := (((((hg_zero k).1.continuous_fderiv (by simp)).sub
        (hfz.1.continuous_fderiv (by simp))).norm).pow 2).aestronglyMeasurable
      exact ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' hmeas (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
    exact integral_mono hintL ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
  have hE_lim : Tendsto (fun k => dirichletEnergyOn (U \ (S : Set ℂ)) (g k)) atTop
      (𝓝 (dirichletEnergyOn U f)) := by
    simp_rw [hE_eq, hEf_eq]
    refine Tendsto.const_mul _ ?_
    have hnorm_lim : Tendsto (fun k => Real.sqrt (∫ z, ‖fderiv ℝ (g k) z‖ ^ 2)) atTop
        (𝓝 (Real.sqrt (∫ z, ‖fderiv ℝ f z‖ ^ 2))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        (by simpa using (Real.continuous_sqrt.tendsto 0).comp hdiff_lim)
      have hgk_int : Integrable (fun z => ‖fderiv ℝ (g k) z‖ ^ 2) :=
        ((((hg_zero k).1.continuous_fderiv (by simp)).norm).pow 2).integrable_of_hasCompactSupport
          (((hg_zero k).2.1.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
      have hmem1 : MemLp (fderiv ℝ (g k)) 2 volume :=
        (memLp_two_iff_integrable_sq_norm ((hg_zero k).1.continuous_fderiv (by simp)).aestronglyMeasurable).2 hgk_int
      have hmem2 : MemLp (fderiv ℝ f) 2 volume :=
        (memLp_two_iff_integrable_sq_norm (hfz.1.continuous_fderiv (by simp)).aestronglyMeasurable).2 hf_df_int
      have hlp : ∀ (F : ℂ → (ℂ →L[ℝ] ℝ)) (hF : MemLp F 2 volume),
          ‖hF.toLp F‖ = Real.sqrt (∫ z, ‖F z‖ ^ 2) := fun F hF => by
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        have h1 : ∫⁻ z, ‖(hF.toLp F) z‖ₑ ^ (2 : ℝ≥0∞).toReal = ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hF.coeFn_toLp] with z hz
          rw [hz, ENNReal.toReal_ofNat, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal
            ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF)
            (Eventually.of_forall fun _ => sq_nonneg _),
          ENNReal.toReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num),
          ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
          ← Real.sqrt_eq_rpow]
      have hsub := hmem1.sub hmem2
      have htri : |‖hmem1.toLp (fderiv ℝ (g k))‖ - ‖hmem2.toLp (fderiv ℝ f)‖| ≤
          ‖hmem1.toLp (fderiv ℝ (g k)) - hmem2.toLp (fderiv ℝ f)‖ :=
        abs_norm_sub_norm_le _ _
      rw [hlp _ hmem1, hlp _ hmem2, ← MemLp.toLp_sub, hlp _ hsub] at htri
      simpa [Real.norm_eq_abs, Pi.sub_apply] using htri
    have hsq := hnorm_lim.pow 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      show (fun k => Real.sqrt (∫ z, ‖fderiv ℝ (g k) z‖ ^ 2) ^ 2) = fun k => ∫ z, ‖fderiv ℝ (g k) z‖ ^ 2 from
        funext fun k => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hquot_lim : Tendsto
      (fun k => ENNReal.ofReal ((∫ z, g k z ∂μ) ^ 2 / dirichletEnergyOn (U \ (S : Set ℂ)) (g k)))
      atTop (𝓝 (ENNReal.ofReal ((∫ z, f z ∂μ) ^ 2 / dirichletEnergyOn U f))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hint_g.pow 2).div hE_lim hfpos.ne')
  have hle_ev : ∀ᶠ k in atTop,
      ENNReal.ofReal ((∫ z, g k z ∂μ) ^ 2 / dirichletEnergyOn (U \ (S : Set ℂ)) (g k)) ≤
        ⨆ h ∈ {h ∈ zeroSpace (U \ (S : Set ℂ)) | 0 < dirichletEnergyOn (U \ (S : Set ℂ)) h},
          ENNReal.ofReal ((∫ x, h x ∂μ) ^ 2 / dirichletEnergyOn (U \ (S : Set ℂ)) h) := by
    filter_upwards [hE_lim.eventually (lt_mem_nhds hfpos)] with k hk
    exact le_iSup₂_of_le (g k) ⟨hg_zero k, hk⟩ le_rfl
  exact le_of_tendsto hquot_lim hle_ev

/-- Removing a finite set `S` from an open set `U` preserves `zeroGFFTestCov` for any
continuous compactly supported functions `ρ, σ`. -/
theorem zeroGFFTestCov_sdiff_finset {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ)
    {ρ σ : ℂ → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hσ : Continuous σ) (hσc : HasCompactSupport σ) :
    zeroGFFTestCov (U \ (S : Set ℂ)) ρ σ = zeroGFFTestCov U ρ σ := by
  have hfin1 : IsFiniteMeasure (testMeasPos ρ) := (K3.isGoodMeas_withDensity hρ hρc).1
  have hfin2 : IsFiniteMeasure (testMeasNeg ρ) := (K3.isGoodMeas_withDensity hρ.neg hρc.neg).1
  have hfin3 : IsFiniteMeasure (testMeasPos σ) := (K3.isGoodMeas_withDensity hσ hσc).1
  have hfin4 : IsFiniteMeasure (testMeasNeg σ) := (K3.isGoodMeas_withDensity hσ.neg hσc.neg).1
  have hvolS : (volume : Measure ℂ) (S : Set ℂ) = 0 := S.finite_toSet.measure_zero volume
  have hzero : ∀ (f : ℂ → ℝ), (volume.withDensity (fun z => ENNReal.ofReal (max (f z) 0))) (S : Set ℂ) = 0 :=
    fun f => (Measure.withDensity_absolutelyContinuous _ _) hvolS
  have hzero_neg : ∀ (f : ℂ → ℝ), (volume.withDensity (fun z => ENNReal.ofReal (max (-f z) 0))) (S : Set ℂ) = 0 :=
    fun f => (Measure.withDensity_absolutelyContinuous _ _) hvolS
  have hadd_zero : ∀ (μ ν : Measure ℂ), μ (S : Set ℂ) = 0 → ν (S : Set ℂ) = 0 → (μ + ν) (S : Set ℂ) = 0 :=
    fun μ ν h1 h2 => by simp [h1, h2]
  have hdc : ∀ (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      μ (S : Set ℂ) = 0 → ν (S : Set ℂ) = 0 →
      dualCov (U \ (S : Set ℂ)) (zeroSpace (U \ (S : Set ℂ))) μ ν = dualCov U (zeroSpace U) μ ν := by
    intro μ ν _ _ hμ hν
    unfold dualCov
    rw [dualNormSq_sdiff_finset hU S (hadd_zero μ ν hμ hν),
      dualNormSq_sdiff_finset hU S hμ, dualNormSq_sdiff_finset hU S hν]
  unfold zeroGFFTestCov
  rw [hdc (testMeasPos ρ) (testMeasPos σ) (hzero ρ) (hzero σ),
    hdc (testMeasPos ρ) (testMeasNeg σ) (hzero ρ) (hzero_neg σ),
    hdc (testMeasNeg ρ) (testMeasPos σ) (hzero_neg ρ) (hzero σ),
    hdc (testMeasNeg ρ) (testMeasNeg σ) (hzero_neg ρ) (hzero_neg σ)]

/-- Monotone convergence of `dualNormSq` along an increasing sequence of open sets `V n ↑ A`. -/
theorem dualNormSq_iUnion {V : ℕ → Set ℂ} (hVopen : ∀ n, IsOpen (V n)) (hVmono : Monotone V)
    (μ : Measure ℂ) :
    dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ =
      ⨆ n, dualNormSq (V n) (zeroSpace (V n)) μ := by
  refine le_antisymm ?_ ?_
  · unfold dualNormSq
    refine iSup₂_le fun f ⟨hfz, hfpos⟩ => ?_
    obtain ⟨F, hF⟩ := hfz.2.1.isCompact.elim_finite_subcover V hVopen hfz.2.2
    let N : ℕ := F.sup id
    have hsub : tsupport f ⊆ V N := fun z hz => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hF hz)
      obtain ⟨hnF, hzn⟩ := mem_iUnion.1 hn
      exact hVmono (Finset.le_sup (f := id) hnF) hzn
    have hfN : f ∈ zeroSpace (V N) := ⟨hfz.1, hfz.2.1, hsub⟩
    have hEeq : dirichletEnergyOn (V N) f = dirichletEnergyOn (⋃ n, V n) f := by
      rw [energy_eq_of_tsupport_subset hsub, energy_eq_of_tsupport_subset hfz.2.2]
    refine le_iSup_of_le N ?_
    refine le_iSup₂_of_le f ⟨hfN, hEeq.symm ▸ hfpos⟩ ?_
    rw [hEeq]
  · refine iSup_le fun n => dualNormSq_zeroSpace_mono (hVopen n) (subset_iUnion V n)

/-- General monotone convergence of `zeroGFFTestCov (V n) φ ψ → zeroGFFTestCov (⋃ n, V n) φ ψ`
whenever the four positive/negative test measures have finite dual norm on `A = ⋃ n, V n`. -/
theorem tendsto_zeroGFFTestCov_iUnion_of_adm {V : ℕ → Set ℂ} (hVopen : ∀ n, IsOpen (V n))
    (hVmono : Monotone V) {ρ σ : ℂ → ℝ}
    (h1 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasPos ρ) < ⊤)
    (h2 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasNeg ρ) < ⊤)
    (h3 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasPos σ) < ⊤)
    (h4 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasNeg σ) < ⊤)
    (h13 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasPos ρ + testMeasPos σ) < ⊤)
    (h14 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasPos ρ + testMeasNeg σ) < ⊤)
    (h23 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasNeg ρ + testMeasPos σ) < ⊤)
    (h24 : dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (testMeasNeg ρ + testMeasNeg σ) < ⊤) :
    Tendsto (fun n => zeroGFFTestCov (V n) ρ σ) atTop
      (𝓝 (zeroGFFTestCov (⋃ n, V n) ρ σ)) := by
  have ht_norm : ∀ μ : Measure ℂ, dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ < ⊤ →
      Tendsto (fun n => (dualNormSq (V n) (zeroSpace (V n)) μ).toReal) atTop
        (𝓝 (dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ).toReal) := by
    intro μ hlt
    have hmono : Monotone (fun n => dualNormSq (V n) (zeroSpace (V n)) μ) :=
      fun a b hab => dualNormSq_zeroSpace_mono (hVopen a) (hVmono hab)
    have hsup := dualNormSq_iUnion hVopen hVmono μ
    exact (ENNReal.tendsto_toReal hlt.ne).comp (hsup ▸ tendsto_atTop_iSup hmono)
  have ht_cov : ∀ μ ν : Measure ℂ,
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ < ⊤ →
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) ν < ⊤ →
      dualNormSq (⋃ n, V n) (zeroSpace (⋃ n, V n)) (μ + ν) < ⊤ →
      Tendsto (fun n => dualCov (V n) (zeroSpace (V n)) μ ν) atTop
        (𝓝 (dualCov (⋃ n, V n) (zeroSpace (⋃ n, V n)) μ ν)) := by
    intro μ ν hμ hν hμν
    unfold dualCov
    exact (((ht_norm (μ + ν) hμν).sub (ht_norm μ hμ)).sub (ht_norm ν hν)).div_const 2
  unfold zeroGFFTestCov
  exact (((ht_cov _ _ h1 h3 h13).sub (ht_cov _ _ h1 h4 h14)).sub
    (ht_cov _ _ h2 h3 h23)).add (ht_cov _ _ h2 h4 h24)

/-- Any zero-boundary GFF on `U` is also `IsZBGFFExtOn (U \ S) U` for any finite set `S`. -/
theorem isZBGFFExtOn_sdiff_finset {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {h₀ : Ω → Fld U} (hh : IsZeroBoundaryGFF U h₀ P) (S : Finset ℂ) :
    IsZBGFFExtOn ⟨points U \ (S : Set ℂ), U.isOpen.sdiff S.finite_toSet.isClosed⟩ U h₀ P := by
  let V : Window := ⟨points U \ (S : Set ℂ), U.isOpen.sdiff S.finite_toSet.isClosed⟩
  refine ⟨hh.measurable, hh.process.gaussian, hh.process.centered, fun φ ψ => ?_⟩
  rw [hh.process.covariance_eq, zeroGFFTestCov_indicator V φ.continuous φ.hasCompactSupport
    ψ.continuous ψ.hasCompactSupport]
  exact (zeroGFFTestCov_sdiff_finset U.isOpen S φ.continuous φ.hasCompactSupport
    ψ.continuous ψ.hasCompactSupport).symm

/-- Proper-domain zero-only germ triviality: for a GFF `h` on `U` (`Greenian U`, harmonic `m`),
a finite set `S`, and any antitone sequence of open neighborhoods `O n ≤ U` eventually disjoint
from every compact subset of `U \ S`, the decreasing completed germ σ-algebra
`⨅ n, readSigma P (fun x => restrictField (O n) (h x))` is trivial! -/
theorem zero_only_trivial_proper {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {m : ℂ → ℝ} (hU : ZBAdmissible U)
    (hm : Harmonic (points U) m) {h : Ω → Fld U} (hh : HasLawOn P h (gffLaw U m))
    (S : Finset ℂ) {O : ℕ → Window} (hOanti : Antitone O) (hOU : ∀ n, O n ≤ U)
    (hsep : ∀ C : Set ℂ, IsCompact C → C ⊆ points U \ (S : Set ℂ) → ∃ n, Disjoint C (O n)) :
    ∀ B : Set Ω, Known P (⨅ n, readSigma P (fun x => restrictField (O n) (h x))) B →
      P B = 0 ∨ P Bᶜ = 0 := by
  -- Work with a measurable version `h'` of `h` (since `HasLawOn` only gives `AEMeasurable`)
  let h' : Ω → Fld U := hh.1.mk h
  have hh'm : Measurable h' := hh.1.measurable_mk
  have hh'ae : h =ᵐ[P] h' := hh.1.ae_eq_mk
  have hh'law : P.map h' = gffLaw U m := by rw [← Measure.map_congr hh'ae, hh.2]
  have hml : LocallyIntegrableOn m (points U) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet
  let c : Fld U := regular U m
  let h₀ : Ω → Fld U := fun x => h' x - c
  have hh₀ : IsZeroBoundaryGFF U h₀ P := by
    apply InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq (N25_2.isZeroBoundaryGFF_gffLaw hU hml)
      ((N25_2.measurable_sub_fld c).comp hh'm)
    rw [← Measure.map_map (N25_2.measurable_sub_fld c) hh'm, hh'law]
  let V : Window := ⟨points U \ (S : Set ℂ), U.isOpen.sdiff S.finite_toSet.isClosed⟩
  have hExt : IsZBGFFExtOn V U h₀ P := isZBGFFExtOn_sdiff_finset hh₀ S
  have htriv := hExt.isTrivialSigma_iInf_restrictSigma hU diff_subset hOanti hOU hsep
  intro B ⟨B', hB'm, hBB'⟩
  -- For each n, `B'` is in `readSigma P (fun x => restrictField (O n) (h x))`, hence `Known` in
  -- `observed (fun x => restrictField (O n) (h x))` = `restrictSigma (O n) h₀` modulo null sets!
  have hstep : ∀ n : ℕ, ∃ C : Set Ω, MeasurableSet[restrictSigma (O n) h₀] C ∧ B' =ᵐ[P] C := by
    intro n
    have hkn := N30_2ReadIndependence.known_of_readSigma (fun x => restrictField (O n) (h x))
      ((iInf_le _ n) B' hB'm)
    obtain ⟨A, ⟨D, hDm, rfl⟩, hBA⟩ := hkn
    -- `restrictField (O n) (h' x) = restrictDist (O n) (h₀ x) + restrictDist (O n) c`
    let f : Fld (O n) → Fld (O n) := fun T => T + restrictDist (O n) c
    have hfm : Measurable f := N25_2.measurable_add_fld _
    refine ⟨(fun x => restrictDist (O n) (h₀ x)) ⁻¹' (f ⁻¹' D), ⟨f ⁻¹' D, hfm hDm, rfl⟩, ?_⟩
    filter_upwards [hBA, hh'ae] with x h1 h2
    have hres : restrictField (O n) (h x) = f (restrictDist (O n) (h₀ x)) := by
      rw [h2, N25_2.restrictField_eq (hOU n)]
      exact N25_2.fld_ext fun φ => by
        change h' x (testIncl (O n) U φ) = (h' x - c) (testIncl (O n) U φ) + c (testIncl (O n) U φ)
        simp
    exact propext (h1.trans (by simp [hres]))
  choose C hCm hBC using hstep
  -- Replace `C n` by `⋂ k ≥ n, C k` or simply use `limsup`!
  let C_inf : Set Ω := ⋂ m : ℕ, ⋃ k ≥ m, C k
  have hC_meas : MeasurableSet[⨅ n, restrictSigma (O n) h₀] C_inf := by
    refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
    have heq : C_inf = ⋂ m ≥ n, ⋃ k ≥ m, C k := by
      ext x
      simp only [C_inf, mem_iInter, mem_iUnion]
      refine ⟨fun h m _ => h m, fun h m => ?_⟩
      obtain ⟨k, hkm, hxk⟩ := h (max m n) (le_max_right m n)
      exact ⟨k, (le_max_left m n).trans hkm, hxk⟩
    rw [heq]
    refine MeasurableSet.biInter (to_countable _) fun m hm =>
      MeasurableSet.biUnion (to_countable _) fun k hk => ?_
    have hle : restrictSigma (O k) h₀ ≤ restrictSigma (O n) h₀ := by
      have hkn : O k ≤ O n := hOanti (hm.trans hk)
      have hcomp : (fun x => restrictDist (O k) (h₀ x)) =
          restrictDist (O k) ∘ (fun x => restrictDist (O n) (h₀ x)) := by
        funext x; exact N25_2.fld_ext fun φ => by
          change h₀ x (testIncl (O k) U φ) = h₀ x (testIncl (O n) U (testIncl (O k) (O n) φ))
          congr 1; ext z; rw [coe_testIncl (hOU k), coe_testIncl (hOU n), coe_testIncl hkn]
      rw [restrictSigma, restrictSigma, hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_restrictDist (O k)).comap_le
    exact hle _ (hCm k)
  have hB_eq : B =ᵐ[P] C_inf := by
    filter_upwards [hBB', ae_all_iff.2 hBC] with x h1 h2
    have h1' : (x ∈ B) = (x ∈ B') := propext h1
    rw [h1']
    refine propext ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [C_inf, mem_iInter, mem_iUnion]
      intro m
      exact ⟨m, le_rfl, (h2 m).mp hx⟩
    · simp only [C_inf, mem_iInter, mem_iUnion] at hx
      obtain ⟨k, _, hxk⟩ := hx 0
      exact (h2 k).mpr hxk
  rcases htriv C_inf hC_meas with h0 | h1
  · exact Or.inl (by rw [measure_congr hB_eq]; exact h0)
  · right
    have hcompl : Bᶜ =ᵐ[P] C_infᶜ := hB_eq.compl
    rw [measure_congr hcompl]
    have hCm0 : MeasurableSet C_inf := ((iInf_le _ 0).trans (restrictSigma_le _ hh₀.measurable)) _ hC_meas
    rw [measure_compl hCm0 (measure_ne_top P C_inf), h1, measure_univ, tsub_self]

/-- Plane zero-only germ triviality: for a plane field (`b.U = ⊤`, `b.gauge.plane`), a finite
set `S`, and any antitone sequence of open neighborhoods `O n` eventually inside a bounded ball
`B(0, R)` and eventually disjoint from every compact subset of `ℂ \ S`, the decreasing completed
germ σ-algebra `⨅ n, readSigma P (fun x => b.gauge.localize (O n) (h x))` is trivial! -/
theorem zero_only_trivial_plane {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Gauge} (hg : g.plane) {h : Ω → PlaneField}
    (hh : HasLawOn P h (g.planeLaw ⊤)) (S : Finset ℂ) {O : ℕ → Window}
    (hOanti : Antitone O) {R : ℝ} (hR : 0 < R)
    (hOball : ∃ N, ∀ n ≥ N, points (O n) ⊆ Metric.ball (0 : ℂ) R)
    (hsep : ∀ C : Set ℂ, IsCompact C → C ⊆ (S : Set ℂ)ᶜ → ∃ n, Disjoint C (O n)) :
    ∀ B : Set Ω, Known P (⨅ n, readSigma P (fun x => g.localize (O n) (h x))) B →
      P B = 0 ∨ P Bᶜ = 0 := by
  obtain ⟨N, hN⟩ := hOball
  let V : Window := win (Metric.ball (0 : ℂ) (R + 1))
  let W : Window := win (Metric.ball (0 : ℂ) (R + 2))
  have hVpts : points V = Metric.ball (0 : ℂ) (R + 1) := N25_2.points_ballWin 0 (R + 1)
  have hWpts : points W = Metric.ball (0 : ℂ) (R + 2) := N25_2.points_ballWin 0 (R + 2)
  have hVne : (points V).Nonempty := ⟨0, by rw [hVpts, mem_ball, dist_self]; linarith⟩
  have hWne : (points W).Nonempty := ⟨0, by rw [hWpts, mem_ball, dist_self]; linarith⟩
  have hW_green : Greenian W := ⟨hWne, LQGMetric.zbAdmissible_of_bounded W (by
    rw [hWpts]; exact isBounded_ball)⟩
  have hVW : insideCompactly V W := by
    refine ⟨?_, ?_⟩
    · rw [hVpts]
      exact (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    · rw [hVpts, hWpts]
      exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        (closedBall_subset_ball (by linarith))
  have hEquiv : Equivalent (g.properLaw W 0 V) (g.planeLaw V) :=
    N25_2.clause_one hg hW_green (fun _ _ => innerProductSpace_harmonicAt_const _ _) hVW
  -- Step 1: On `P`, `g.localize (O (n + N)) (h x)` is a measurable function `ψ_n (g.localize V (h x))`!
  have hON_le : ∀ n, O (n + N) ≤ V := fun n z hz => by
    rw [hVpts]
    exact ball_subset_ball (by linarith) (hN (n + N) (Nat.le_add_left N n) hz)
  have hloc_factor : ∀ (n : ℕ) (T : PlaneField),
      g.localize (O (n + N)) T = g.localize (O (n + N)) (g.localize V T) := fun n T => by
    have hOV : O (n + N) ≤ V := hON_le n
    by_cases hOne : (points (O (n + N))).Nonempty
    · cases g with
      | absolute => exact absurd hg id
      | constants =>
        unfold Gauge.localize
        have h1 : restrictField (O (n + N)) (Gauge.constants.pin (restrictField V T)) =
            shift (restrictField (O (n + N)) T) (-(restrictField V T (unitTest V))) := by
          rw [N25_2.restrictField_eq hOV, N25_2.restrictField_eq le_top]
          exact N25_2Pin.fld_ext fun φ => by
            rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.pin_constants_apply,
              N25_2.restrictField_eq le_top, restrictDist_apply, restrictDist_apply,
              N25_2.mass_testIncl]
            congr 1
            · change T (testIncl V ⊤ (testIncl (O (n + N)) V φ)) = T (testIncl (O (n + N)) ⊤ φ)
              congr 1; ext z; rw [coe_testIncl le_top, coe_testIncl hOV, coe_testIncl le_top]
            · change -(T (testIncl V ⊤ (unitTest V)) * ∫ z, testIncl (O (n + N)) V φ z) =
                -(T (testIncl V ⊤ (unitTest V))) * mass φ
              simp [mass, coe_testIncl hOV]; ring
        rw [h1, N25_2Pin.pin_constants_shift hOne]
      | turns r =>
        unfold Gauge.localize
        have hr : 0 < r := hg
        obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec hVne hr (reduceField r (restrictField V T))).1
        have h1 : restrictField (O (n + N)) ((reduceField r (restrictField V T)).rep) =
            shift (restrictField (O (n + N)) T) ((j : ℝ) * r) := by
          rw [hj, N25_2.restrictField_eq hOV, N25_2.restrictField_eq le_top]
          exact N25_2Pin.fld_ext fun φ => by
            rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.shift_apply,
              N25_2.restrictField_eq le_top, restrictDist_apply]
            congr 1
            · change T (testIncl V ⊤ (testIncl (O (n + N)) V φ)) = T (testIncl (O (n + N)) ⊤ φ)
              congr 1; ext z; rw [coe_testIncl le_top, coe_testIncl hOV, coe_testIncl le_top]
            · unfold mass; simp [coe_testIncl hOV]
        rw [h1]
        exact N25_2Pin.pin_turns_shift hOne hr _ j
    · haveI := N25_2.subsingleton_fld hOne
      exact Subsingleton.elim _ _
  -- Step 2: `P.map (fun x => g.localize V (h x)) = g.planeLaw V`!
  have hVlaw : P.map (fun x => g.localize V (h x)) = g.planeLaw V := by
    have hlocV_m : Measurable (g.localize (U := ⊤) V) :=
      (N25_2Pin.measurable_pin hVne hg).comp (N25_2.measurable_restrictField le_top)
    rw [← AEMeasurable.map_map_of_aemeasurable hlocV_m.aemeasurable hh.1, hh.2]
    have hrep_m : Measurable (fun x : WPField (N25_2.period g) => g.localize ⊤ x.rep) :=
      (N25_2Pin.measurable_pin (V := ⊤) Set.univ_nonempty hg).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep (N25_2.period_pos hg)))
    have e0 : g.planeLaw ⊤ = (wpField (N25_2.period g)).map (fun x => g.localize ⊤ x.rep) := by
      cases g <;> rfl
    have e1 : g.planeLaw V = (wpField (N25_2.period g)).map (fun x => g.localize V x.rep) := by
      cases g <;> rfl
    rw [e0, e1, Measure.map_map hlocV_m hrep_m]
    congr 1
    funext x
    simp only [Function.comp_apply]
    -- `g.localize V (g.localize ⊤ x.rep) = g.localize V x.rep`!
    cases g with
    | absolute => exact absurd hg id
    | constants =>
      unfold Gauge.localize
      have h1 : restrictField V (Gauge.constants.pin (restrictField ⊤ x.rep)) =
          shift (restrictField V x.rep) (-(restrictField ⊤ x.rep (unitTest ⊤))) := by
        rw [N25_2.restrictField_eq le_top, N25_2.restrictField_eq le_top]
        exact N25_2Pin.fld_ext fun φ => by
          rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.pin_constants_apply,
            restrictDist_apply, N25_2.mass_testIncl]
          ring
      rw [h1, N25_2Pin.pin_constants_shift hVne]
    | turns r =>
      unfold Gauge.localize
      have hr : 0 < r := hg
      obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec (V := ⊤) Set.univ_nonempty hr (reduceField r (restrictField ⊤ x.rep))).1
      have h1 : restrictField V ((reduceField r (restrictField ⊤ x.rep)).rep) =
          shift (restrictField V x.rep) ((j : ℝ) * r) := by
        rw [hj, N25_2.restrictField_eq le_top, N25_2.restrictField_eq le_top]
        exact N25_2Pin.fld_ext fun φ => by
          rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.shift_apply, restrictDist_apply]
          unfold mass; simp [coe_testIncl le_top]
      rw [h1]
      exact N25_2Pin.pin_turns_shift hVne hr _ j
  -- Step 3: Pull back `B` to an event `D` on `Fld V` in the germ σ-algebra of `g.localize (O (n + N))`,
  -- then transfer triviality from `gffLaw W 0` via `g.properLaw W 0 V ~ g.planeLaw V`!
  intro B ⟨B', hB'm, hBB'⟩
  have hstep : ∀ n : ℕ, ∃ D : Set (Fld V),
      MeasurableSet[observed (g.localize (U := V) (O (n + N)))] D ∧
      B' =ᵐ[P] (fun x => g.localize V (h x)) ⁻¹' D := by
    intro n
    have hkn := N30_2ReadIndependence.known_of_readSigma (fun x => g.localize (O (n + N)) (h x))
      ((iInf_le _ (n + N)) B' hB'm)
    obtain ⟨_, ⟨E, hEm, rfl⟩, hBE⟩ := hkn
    refine ⟨(g.localize (U := V) (O (n + N))) ⁻¹' E, ⟨E, hEm, rfl⟩, ?_⟩
    filter_upwards [hBE] with x hx
    exact propext (hx.trans (by simp [← hloc_factor n (h x)]))
  choose D hDm hBD using hstep
  let D_inf : Set (Fld V) := ⋂ m : ℕ, ⋃ k ≥ m, D k
  have hD_meas : ∀ n : ℕ, MeasurableSet[observed (g.localize (U := V) (O (n + N)))] D_inf := by
    intro n
    have heq : D_inf = ⋂ m ≥ n, ⋃ k ≥ m, D k := by
      ext y
      simp only [D_inf, mem_iInter, mem_iUnion]
      refine ⟨fun h m _ => h m, fun h m => ?_⟩
      obtain ⟨k, hkm, hxk⟩ := h (max m n) (le_max_right m n)
      exact ⟨k, (le_max_left m n).trans hkm, hxk⟩
    rw [heq]
    refine MeasurableSet.biInter (to_countable _) fun m hm =>
      MeasurableSet.biUnion (to_countable _) fun k hk => ?_
    -- Show `observed (g.localize (O (k + N))) ≤ observed (g.localize (O (n + N)))`
    have hle_win : O (k + N) ≤ O (n + N) := hOanti (Nat.add_le_add_right (hm.trans hk) N)
    have hfactor : g.localize (U := V) (O (k + N)) =
        g.localize (U := O (n + N)) (O (k + N)) ∘ g.localize (U := V) (O (n + N)) := by
      funext T
      by_cases hOk : (points (O (k + N))).Nonempty
      · have hOn : (points (O (n + N))).Nonempty := hOk.mono hle_win
        cases g with
        | absolute => exact absurd hg id
        | constants =>
          unfold Gauge.localize
          have h1 : restrictField (O (k + N)) (Gauge.constants.pin (restrictField (O (n + N)) T)) =
              shift (restrictField (O (k + N)) T) (-(restrictField (O (n + N)) T (unitTest (O (n + N))))) := by
            rw [N25_2.restrictField_eq hle_win, N25_2.restrictField_eq (hON_le k)]
            exact N25_2Pin.fld_ext fun φ => by
              rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.pin_constants_apply,
                N25_2.restrictField_eq (hON_le n), restrictDist_apply, restrictDist_apply]
              congr 1
              · change T (testIncl (O (n + N)) V (testIncl (O (k + N)) (O (n + N)) φ)) =
                  T (testIncl (O (k + N)) V φ)
                congr 1; ext z; rw [coe_testIncl (hON_le n), coe_testIncl hle_win, coe_testIncl (hON_le k)]
              · unfold mass; simp [coe_testIncl hle_win]; ring
          rw [h1, N25_2Pin.pin_constants_shift hOk]
        | turns r =>
          unfold Gauge.localize
          have hr : 0 < r := hg
          obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec hOn hr (reduceField r (restrictField (O (n + N)) T))).1
          have h1 : restrictField (O (k + N)) ((reduceField r (restrictField (O (n + N)) T)).rep) =
              shift (restrictField (O (k + N)) T) ((j : ℝ) * r) := by
            rw [hj, N25_2.restrictField_eq hle_win, N25_2.restrictField_eq (hON_le k)]
            exact N25_2Pin.fld_ext fun φ => by
              rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.shift_apply,
                N25_2.restrictField_eq (hON_le n), restrictDist_apply]
              congr 1
              · change T (testIncl (O (n + N)) V (testIncl (O (k + N)) (O (n + N)) φ)) =
                  T (testIncl (O (k + N)) V φ)
                congr 1; ext z; rw [coe_testIncl (hON_le n), coe_testIncl hle_win, coe_testIncl (hON_le k)]
              · unfold mass; simp [coe_testIncl hle_win]
          rw [h1]
          exact N25_2Pin.pin_turns_shift hOk hr _ j
      · haveI := N25_2.subsingleton_fld hOk
        exact Subsingleton.elim _ _
    have hmeas_step : Measurable (g.localize (U := O (n + N)) (O (k + N))) := by
      by_cases hOk : (points (O (k + N))).Nonempty
      · exact (N25_2Pin.measurable_pin hOk hg).comp (N25_2.measurable_restrictField hle_win)
      · haveI := N25_2.subsingleton_fld hOk
        exact measurable_of_subsingleton_codomain _
    have hle_sig : observed (g.localize (U := V) (O (k + N))) ≤
        observed (g.localize (U := V) (O (n + N))) := by
      rw [observed, observed, hfactor, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hmeas_step.comap_le
    exact hle_sig _ (hDm k)
  have hD_meas_amb : MeasurableSet D_inf := by
    have hloc0 : Measurable (g.localize (U := V) (O (0 + N))) := by
      by_cases hO0 : (points (O (0 + N))).Nonempty
      · exact (N25_2Pin.measurable_pin hO0 hg).comp (N25_2.measurable_restrictField (hON_le 0))
      · haveI := N25_2.subsingleton_fld hO0
        exact measurable_of_subsingleton_codomain _
    exact hloc0.comap_le _ (hD_meas 0)
  have hB_eq : B =ᵐ[P] (fun x => g.localize V (h x)) ⁻¹' D_inf := by
    filter_upwards [hBB', ae_all_iff.2 hBD] with x h1 h2
    rw [propext h1]
    refine propext ⟨fun hx => ?_, fun hx => ?_⟩
    · simp only [D_inf, mem_preimage, mem_iInter, mem_iUnion]
      intro m; exact ⟨m, le_rfl, (h2 m).mp hx⟩
    · simp only [D_inf, mem_preimage, mem_iInter, mem_iUnion] at hx
      obtain ⟨k, _, hxk⟩ := hx 0
      exact (h2 k).mpr hxk
  -- Step 4: Under `gffLaw W 0`, `g.localize V ⁻¹' D_inf` is in the proper germ of `O (n + N)`!
  let μW : Measure (Fld W) := gffLaw W 0
  haveI : IsProbabilityMeasure μW :=
    N25_2.isProbabilityMeasure_gffLaw hW_green.2 (locallyIntegrableOn_const 0)
  let B_W : Set (Fld W) := (g.localize (U := W) V) ⁻¹' D_inf
  have hBW_known : Known μW (⨅ n, readSigma μW (fun T => restrictField (O (n + N)) T)) B_W := by
    refine ⟨B_W, MeasurableSpace.measurableSet_iInf.2 fun n => ?_, Eventually.of_forall fun _ => Iff.rfl⟩
    have hVW' : V ≤ W := fun z hz => hVW.2 (subset_closure hz)
    have hOW : O (n + N) ≤ W := (hON_le n).trans hVW'
    have hloc_W : g.localize (U := V) (O (n + N)) ∘ g.localize (U := W) V =
        g.localize (U := W) (O (n + N)) := by
      funext T
      by_cases hOn : (points (O (n + N))).Nonempty
      · cases g with
        | absolute => exact absurd hg id
        | constants =>
          unfold Gauge.localize
          have h1 : restrictField (O (n + N)) (Gauge.constants.pin (restrictField V T)) =
              shift (restrictField (O (n + N)) T) (-(restrictField V T (unitTest V))) := by
            rw [N25_2.restrictField_eq (hON_le n), N25_2.restrictField_eq hOW]
            exact N25_2Pin.fld_ext fun φ => by
              rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.pin_constants_apply,
                N25_2.restrictField_eq hVW', restrictDist_apply, restrictDist_apply]
              congr 1
              · change T (testIncl V W (testIncl (O (n + N)) V φ)) = T (testIncl (O (n + N)) W φ)
                congr 1; ext z; rw [coe_testIncl hVW', coe_testIncl (hON_le n), coe_testIncl hOW]
              · unfold mass; simp [coe_testIncl (hON_le n)]; ring
          rw [h1, N25_2Pin.pin_constants_shift hOn]
        | turns r =>
          unfold Gauge.localize
          have hr : 0 < r := hg
          obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 (N25_2Pin.rep_spec hVne hr (reduceField r (restrictField V T))).1
          have h1 : restrictField (O (n + N)) ((reduceField r (restrictField V T)).rep) =
              shift (restrictField (O (n + N)) T) ((j : ℝ) * r) := by
            rw [hj, N25_2.restrictField_eq (hON_le n), N25_2.restrictField_eq hOW]
            exact N25_2Pin.fld_ext fun φ => by
              rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.shift_apply,
                N25_2.restrictField_eq hVW', restrictDist_apply]
              congr 1
              · change T (testIncl V W (testIncl (O (n + N)) V φ)) = T (testIncl (O (n + N)) W φ)
                congr 1; ext z; rw [coe_testIncl hVW', coe_testIncl (hON_le n), coe_testIncl hOW]
              · unfold mass; simp [coe_testIncl (hON_le n)]
          rw [h1]
          exact N25_2Pin.pin_turns_shift hOn hr _ j
      · haveI := N25_2.subsingleton_fld hOn
        exact Subsingleton.elim _ _
    obtain ⟨E, hEm, hDE⟩ := hD_meas n
    have hBW_eq : B_W = (g.localize (U := W) (O (n + N))) ⁻¹' E := by
      dsimp only [B_W]
      rw [← hDE, Set.preimage_comp, hloc_W]
    have hpin_m : Measurable (g.pin (U := O (n + N))) := by
      by_cases hOn : (points (O (n + N))).Nonempty
      · exact N25_2Pin.measurable_pin hOn hg
      · haveI := N25_2.subsingleton_fld hOn
        exact measurable_of_subsingleton_codomain _
    have hBW_res : B_W = (restrictField (U := W) (O (n + N))) ⁻¹' (g.pin ⁻¹' E) := by
      rw [hBW_eq]; rfl
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨?_, ⟨B_W, ⟨g.pin ⁻¹' E, hpin_m hEm, hBW_res.symm⟩, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    rw [hBW_res]
    exact (N25_2.measurable_restrictField hOW) (hpin_m hEm)
  have htrivW := zero_only_trivial_proper hW_green.2 (fun _ _ => innerProductSpace_harmonicAt_const _ _)
    ⟨aemeasurable_id, Measure.map_id⟩ S (fun a b hab => hOanti (Nat.add_le_add_right hab N))
    (fun n => (hON_le n).trans (fun z hz => hVW.2 (subset_closure hz)))
    (fun C hC hCW => by
      obtain ⟨k, hk⟩ := hsep C hC (fun z hz => (hCW hz).2)
      exact ⟨k, hk.mono_right (hOanti (Nat.le_add_right k N))⟩)
    B_W hBW_known
  have hlocW_m : Measurable (g.localize (U := W) V) :=
    (N25_2Pin.measurable_pin hVne hg).comp (N25_2.measurable_restrictField (fun z hz => hVW.2 (subset_closure hz)))
  have hlocP_m : AEMeasurable (fun x => g.localize V (h x)) P :=
    ((N25_2Pin.measurable_pin hVne hg).comp (N25_2.measurable_restrictField le_top)).comp_aemeasurable hh.1
  rcases htrivW with h0 | h1
  · left
    rw [measure_congr hB_eq, ← Measure.map_apply_of_aemeasurable hlocP_m hD_meas_amb, hVlaw]
    exact hEquiv.2 (by
      change (μW.map (g.localize (U := W) V)) D_inf = 0
      rwa [Measure.map_apply hlocW_m hD_meas_amb])
  · right
    rw [measure_congr hB_eq.compl, ← Set.preimage_compl,
      ← Measure.map_apply_of_aemeasurable hlocP_m hD_meas_amb.compl, hVlaw]
    exact hEquiv.2 (by
      change (μW.map (g.localize (U := W) V)) D_infᶜ = 0
      rwa [Measure.map_apply hlocW_m hD_meas_amb.compl])

end IGBlueprint.Lib.N25_1
