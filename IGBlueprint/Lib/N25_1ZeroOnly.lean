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

open MeasureTheory Set Filter Topology Metric TopologicalSpace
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
      simpa using (fderiv_comp_sub (f := logInf r R) (x := x) z₀)
    rw [h2]
  simp_rw [hfd]
  rw [MeasureTheory.integral_sub_right_eq_self (fun y => ‖fderiv ℝ (logInf r R) y‖ ^ 2) z₀]
  exact integral_norm_fderiv_logInf_sq_le hr h2R

/-- Product of `logCutoff w r R` over a finite set `S : Finset ℂ`. -/
private def finLogCutoff (S : Finset ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  ∏ w ∈ S, logCutoff w r R z

private theorem contDiff_finLogCutoff (S : Finset ℂ) {r R : ℝ} (hr : 0 < r) (h2R : 2 * r < R) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (finLogCutoff S r R) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfun : finLogCutoff ∅ r R = fun _ => (1 : ℝ) := funext fun _ => by simp [finLogCutoff]
    rw [hfun]
    exact contDiff_const
  | insert a s ha ih =>
    have hfun : finLogCutoff (insert a s) r R = fun y => logCutoff a r R y * finLogCutoff s r R y := by
      funext y; simp [finLogCutoff, Finset.prod_insert ha]
    rw [hfun]
    have ha_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logCutoff a r R) := by
      unfold logCutoff
      exact (bubbleCutoff_contDiff_logCutoffRadial hr h2R).comp
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    exact ha_cd.mul ih

private theorem finLogCutoff_mem_Icc (S : Finset ℂ) (r R : ℝ) (z : ℂ) :
    0 ≤ finLogCutoff S r R z ∧ finLogCutoff S r R z ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finLogCutoff]
  | insert a s ha ih =>
    have hfun : finLogCutoff (insert a s) r R z = logCutoff a r R z * finLogCutoff s r R z := by
      simp [finLogCutoff, Finset.prod_insert ha]
    rw [hfun]
    have ha_b := bubbleCutoff_logCutoff_mem_Icc a r R z
    exact ⟨mul_nonneg ha_b.1 ih.1, by nlinarith [ha_b.1, ha_b.2, ih.1, ih.2]⟩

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
    have hfun : finLogCutoff ∅ r R = fun _ => (1 : ℝ) := funext fun _ => by simp [finLogCutoff]
    rw [hfun, fderiv_const_apply]; simp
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
    have hmeas : AEStronglyMeasurable (fun z => ‖fderiv ℝ (finLogCutoff S r R) z‖ ^ 2) (volume : Measure ℂ) :=
      (((contDiff_finLogCutoff S hr h2R).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable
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

private def cutoffR (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
private def cutoffr (k : ℕ) : ℝ := cutoffR k / (2 * Real.exp ((k : ℝ) + 1))

private theorem cutoffR_pos (k : ℕ) : 0 < cutoffR k := by unfold cutoffR; positivity
private theorem cutoffr_pos (k : ℕ) : 0 < cutoffr k := by unfold cutoffr cutoffR; positivity

private theorem two_mul_cutoffr_lt (k : ℕ) : 2 * cutoffr k < cutoffR k := by
  unfold cutoffr
  have h1 : (1 : ℝ) < Real.exp ((k : ℝ) + 1) := by rw [Real.one_lt_exp_iff]; positivity
  rw [show 2 * (cutoffR k / (2 * Real.exp ((k : ℝ) + 1))) = cutoffR k / Real.exp ((k : ℝ) + 1) by field_simp]
  exact div_lt_self (cutoffR_pos k) h1

private theorem log_cutoffR_div_two_cutoffr (k : ℕ) :
    Real.log (cutoffR k / (2 * cutoffr k)) = (k : ℝ) + 1 := by
  have hratio : cutoffR k / (2 * cutoffr k) = Real.exp ((k : ℝ) + 1) := by
    unfold cutoffr
    have hRne : cutoffR k ≠ 0 := (cutoffR_pos k).ne'
    have hene : Real.exp ((k : ℝ) + 1) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [hratio, Real.log_exp]

private theorem tendsto_cutoffR_zero : Tendsto cutoffR atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))).congr
    fun k => by simp [cutoffR, one_div]

private theorem finLogCutoff_eventually_one (S : Finset ℂ) {z : ℂ} (hzS : z ∉ (S : Set ℂ)) :
    ∀ᶠ k in atTop, finLogCutoff S (cutoffr k) (cutoffR k) z = 1 := by
  have hev : ∀ w ∈ S, ∀ᶠ k in atTop, cutoffR k ≤ ‖z - w‖ := fun w hw => by
    have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq => hzS (heq ▸ hw))
    exact (tendsto_cutoffR_zero.eventually (gt_mem_nhds hpos)).mono fun k hk => hk.le
  filter_upwards [(Finset.eventually_all S).2 hev] with k hk
  exact finLogCutoff_eq_one_far S (cutoffr_pos k) (two_mul_cutoffr_lt k) hk

private theorem contDiff_top_continuous_fderiv {f : ℂ → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) : Continuous (fderiv ℝ f) :=
  hf.continuous_fderiv (by norm_num)

private theorem integrable_norm_fderiv_sq {f : ℂ → ℝ}
    (hf1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf2 : HasCompactSupport f) :
    Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) := by
  have hsupp : HasCompactSupport (fun z => ‖fderiv ℝ f z‖ ^ 2) :=
    HasCompactSupport.intro hf2.isCompact fun z hz => by
      have h0 : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.1 hz
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  exact ((contDiff_top_continuous_fderiv hf1).norm.pow 2).integrable_of_hasCompactSupport hsupp

private theorem tendsto_fderiv_finLogCutoff_sq (S : Finset ℂ) {f : ℂ → ℝ}
    (hf1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hf2 : HasCompactSupport f) :
    Tendsto (fun k => ∫ z, ‖fderiv ℝ (fun y => finLogCutoff S (cutoffr k) (cutoffR k) y * f y) z - fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ))
      atTop (𝓝 0) := by
  obtain ⟨M0, hM0⟩ := hf1.continuous.bounded_above_of_compact_support hf2
  set M := max M0 0
  have hMf : ∀ z, |f z| ≤ M := fun z => (hM0 z).trans (le_max_left _ _)
  have hvol_ae : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ (S : Set ℂ) := by
    rw [ae_iff]; simpa using S.finite_toSet.measure_zero (volume : Measure ℂ)
  have hf_df_cont : Continuous (fderiv ℝ f) := contDiff_top_continuous_fderiv hf1
  have hf_df_int : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) :=
    integrable_norm_fderiv_sq hf1 hf2
  have hterm1 : Tendsto (fun k => ∫ z, ((1 - finLogCutoff S (cutoffr k) (cutoffR k) z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) ∂(volume : Measure ℂ))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _z : ℂ, (0 : ℝ) ∂(volume : Measure ℂ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖fderiv ℝ f z‖ ^ 2)
      (fun k => (((continuous_const.sub (contDiff_finLogCutoff S (cutoffr_pos k) (two_mul_cutoffr_lt k)).continuous).pow 2).mul
        (hf_df_cont.norm.pow 2)).aestronglyMeasurable)
      hf_df_int (fun k => Eventually.of_forall fun z => ?_) ?_
    · have hb := finLogCutoff_mem_Icc S (cutoffr k) (cutoffR k) z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hb.1, hb.2])
    · filter_upwards [hvol_ae] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [finLogCutoff_eventually_one S hz] with k hk
      simp [hk]
  have hterm2 : Tendsto (fun k => ∫ z, (M ^ 2 * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) ∂(volume : Measure ℂ))
      atTop (𝓝 0) := by
    refine squeeze_zero
      (f := fun k : ℕ => ∫ z, (M ^ 2 * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) ∂(volume : Measure ℂ))
      (g := fun k : ℕ => M ^ 2 * ((S.card : ℝ) * (S.card : ℝ) * (2 * Real.pi * logCutoffConst ^ 2) / ((k : ℝ) + 1)))
      (fun k => integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k => ?_) ?_
    · rw [integral_const_mul]
      have hle := integral_norm_fderiv_finLogCutoff_sq_le S (cutoffr_pos k) (two_mul_cutoffr_lt k)
      rw [log_cutoffR_div_two_cutoffr] at hle
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (by ring)
    · have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hmul := hinv.const_mul (M ^ 2 * ((S.card : ℝ) * (S.card : ℝ) * (2 * Real.pi * logCutoffConst ^ 2)))
      rw [mul_zero] at hmul
      exact hmul.congr fun k => by ring
  refine squeeze_zero (fun k => integral_nonneg fun z => sq_nonneg _) (fun k => ?_)
    (by simpa using (hterm1.const_mul 2).add (hterm2.const_mul 2))
  have hχ_cd := contDiff_finLogCutoff S (cutoffr_pos k) (two_mul_cutoffr_lt k)
  have hpt : ∀ z, ‖fderiv ℝ (fun y => finLogCutoff S (cutoffr k) (cutoffR k) y * f y) z - fderiv ℝ f z‖ ^ 2 ≤
      2 * ((1 - finLogCutoff S (cutoffr k) (cutoffR k) z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) +
      2 * (M ^ 2 * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) := fun z => by
    have hd1 : DifferentiableAt ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z :=
      (hχ_cd.differentiable (by norm_num)).differentiableAt
    have hd2 : DifferentiableAt ℝ f z := (hf1.differentiable (by norm_num)).differentiableAt
    have heq : fderiv ℝ (fun y => finLogCutoff S (cutoffr k) (cutoffR k) y * f y) z - fderiv ℝ f z =
        (finLogCutoff S (cutoffr k) (cutoffR k) z - 1) • fderiv ℝ f z +
        f z • fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z := by
      rw [fderiv_fun_mul hd1 hd2, sub_smul, one_smul]; abel
    rw [heq]
    have h1 : ‖(finLogCutoff S (cutoffr k) (cutoffR k) z - 1) • fderiv ℝ f z +
        f z • fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ≤
        |1 - finLogCutoff S (cutoffr k) (cutoffR k) z| * ‖fderiv ℝ f z‖ +
        M * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMf z) (norm_nonneg _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (|1 - finLogCutoff S (cutoffr k) (cutoffR k) z| * ‖fderiv ℝ f z‖ +
        M * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖) ^ 2 ≤
        2 * ((1 - finLogCutoff S (cutoffr k) (cutoffR k) z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) +
        2 * (M ^ 2 * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) := by
      nlinarith [sq_nonneg (|1 - finLogCutoff S (cutoffr k) (cutoffR k) z| * ‖fderiv ℝ f z‖ -
        M * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖),
        sq_abs (1 - finLogCutoff S (cutoffr k) (cutoffR k) z)]
    exact h2.trans h3
  have hint1 : Integrable (fun z => (1 - finLogCutoff S (cutoffr k) (cutoffR k) z) ^ 2 * ‖fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) := by
    refine hf_df_int.mono' (((continuous_const.sub hχ_cd.continuous).pow 2).mul
      (hf_df_cont.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hb := finLogCutoff_mem_Icc S (cutoffr k) (cutoffR k) z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hb.1, hb.2])
  have hint2 : Integrable (fun z => M ^ 2 * ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) (volume : Measure ℂ) := by
    have hsub : HasCompactSupport (fun z => ‖fderiv ℝ (finLogCutoff S (cutoffr k) (cutoffR k)) z‖ ^ 2) := by
      refine HasCompactSupport.intro (Set.Finite.isCompact_biUnion S.finite_toSet fun w _ => isCompact_closedBall w (cutoffR k))
        fun z hz => ?_
      have hfar : ∀ w ∈ S, cutoffR k < ‖z - w‖ := fun w hw => by
        by_contra hle; push_neg at hle
        exact hz (mem_biUnion hw (by simpa [mem_closedBall, dist_eq_norm] using hle))
      have hev : finLogCutoff S (cutoffr k) (cutoffR k) =ᶠ[𝓝 z] fun _ => 1 := by
        have hop : IsOpen {y : ℂ | ∀ w ∈ S, cutoffR k < ‖y - w‖} := by
          have : {y : ℂ | ∀ w ∈ S, cutoffR k < ‖y - w‖} = ⋂ w ∈ S, {y : ℂ | cutoffR k < ‖y - w‖} := by ext y; simp
          rw [this]
          exact isOpen_biInter_finset fun w _ => isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
        filter_upwards [hop.mem_nhds hfar] with y hy
        exact finLogCutoff_eq_one_far S (cutoffr_pos k) (two_mul_cutoffr_lt k) fun w hw => (hy w hw).le
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    exact (((contDiff_top_continuous_fderiv hχ_cd).norm.pow 2).integrable_of_hasCompactSupport hsub).const_mul _
  have hintL : Integrable (fun z => ‖fderiv ℝ (fun y => finLogCutoff S (cutoffr k) (cutoffR k) y * f y) z - fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) := by
    have hmeas : AEStronglyMeasurable (fun z => ‖fderiv ℝ (fun y => finLogCutoff S (cutoffr k) (cutoffR k) y * f y) z - fderiv ℝ f z‖ ^ 2)
        (volume : Measure ℂ) :=
      (((contDiff_top_continuous_fderiv (hχ_cd.mul hf1)).sub hf_df_cont).norm.pow 2).aestronglyMeasurable
    exact ((hint1.const_mul 2).add (hint2.const_mul 2)).mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; exact hpt z)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul 2) (hint2.const_mul 2)]
  exact integral_mono hintL ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt

private theorem tendsto_sq_norm_fderiv_of_diff {g : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hg_cont : ∀ k, Continuous (fderiv ℝ (g k))) (hf_cont : Continuous (fderiv ℝ f))
    (hg_int : ∀ k, Integrable (fun z => ‖fderiv ℝ (g k) z‖ ^ 2) (volume : Measure ℂ))
    (hf_int : Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ))
    (hdiff : Tendsto (fun k => ∫ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ‖fderiv ℝ (g k) z‖ ^ 2 ∂(volume : Measure ℂ)) atTop
      (𝓝 (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ))) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let C : ℝ := (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    linarith [integral_nonneg (μ := (volume : Measure ℂ)) (f := fun z => ‖fderiv ℝ f z‖ ^ 2) fun _ => sq_nonneg _]
  let ε : ℝ := δ / (2 * C)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hcoeff_pos : 0 < 1 + ε⁻¹ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hdiff (δ / (2 * (1 + ε⁻¹))) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hdiff_int : Integrable (fun z => ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) := by
    have hmeas : AEStronglyMeasurable (fun z => ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2) (volume : Measure ℂ) :=
      (((hg_cont k).sub hf_cont).norm.pow 2).aestronglyMeasurable
    exact (((hg_int k).const_mul 2).add (hf_int.const_mul 2)).mono' hmeas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have h1 : ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ≤ ‖fderiv ℝ (g k) z‖ + ‖fderiv ℝ f z‖ := norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (‖fderiv ℝ (g k) z‖ + ‖fderiv ℝ f z‖) ^ 2 ≤
          2 * ‖fderiv ℝ (g k) z‖ ^ 2 + 2 * ‖fderiv ℝ f z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖fderiv ℝ (g k) z‖ - ‖fderiv ℝ f z‖)]
      exact h2.trans h3)
  have hpt_abs : ∀ z, |‖fderiv ℝ (g k) z‖ ^ 2 - ‖fderiv ℝ f z‖ ^ 2| ≤
      (1 + ε⁻¹) * ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 + ε * ‖fderiv ℝ f z‖ ^ 2 := fun z => by
    set u := ‖fderiv ℝ (g k) z - fderiv ℝ f z‖
    set v := ‖fderiv ℝ f z‖
    set w := ‖fderiv ℝ (g k) z‖
    have hwu : |w - v| ≤ u := abs_norm_sub_norm_le _ _
    have hwle : w ≤ u + v := by linarith [(abs_le.1 hwu).2]
    have h1 : |w ^ 2 - v ^ 2| ≤ u * (u + 2 * v) := by
      rw [show w ^ 2 - v ^ 2 = (w - v) * (w + v) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hwu (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    have hyoung : 2 * u * v ≤ ε⁻¹ * u ^ 2 + ε * v ^ 2 := by
      have hmul : 2 * ε * u * v ≤ u ^ 2 + ε ^ 2 * v ^ 2 := by nlinarith [sq_nonneg (u - ε * v)]
      have hdiv := div_le_div_of_nonneg_right hmul hε_pos.le
      have hL : 2 * ε * u * v / ε = 2 * u * v := by field_simp [hε_pos.ne']
      have hR : (u ^ 2 + ε ^ 2 * v ^ 2) / ε = ε⁻¹ * u ^ 2 + ε * v ^ 2 := by field_simp [hε_pos.ne']
      linarith
    nlinarith
  have hdk : ∫ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ) < δ / (2 * (1 + ε⁻¹)) := by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  rw [Real.dist_eq, ← integral_sub (hg_int k) hf_int]
  calc |∫ z, (‖fderiv ℝ (g k) z‖ ^ 2 - ‖fderiv ℝ f z‖ ^ 2) ∂(volume : Measure ℂ)|
      ≤ ∫ z, |‖fderiv ℝ (g k) z‖ ^ 2 - ‖fderiv ℝ f z‖ ^ 2| ∂(volume : Measure ℂ) := abs_integral_le_integral_abs
    _ ≤ ∫ z, ((1 + ε⁻¹) * ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 + ε * ‖fderiv ℝ f z‖ ^ 2) ∂(volume : Measure ℂ) :=
        integral_mono ((hg_int k).sub hf_int).abs ((hdiff_int.const_mul _).add (hf_int.const_mul _)) hpt_abs
    _ = (1 + ε⁻¹) * (∫ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) + ε * (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) := by
        rw [integral_add (hdiff_int.const_mul _) (hf_int.const_mul _), integral_const_mul, integral_const_mul]
    _ < (1 + ε⁻¹) * (δ / (2 * (1 + ε⁻¹))) + ε * C := by
        have h1 : (1 + ε⁻¹) * (∫ z, ‖fderiv ℝ (g k) z - fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) <
            (1 + ε⁻¹) * (δ / (2 * (1 + ε⁻¹))) := mul_lt_mul_of_pos_left hdk hcoeff_pos
        have h2 : ε * (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(volume : Measure ℂ)) < ε * C :=
          mul_lt_mul_of_pos_left (by dsimp only [C]; linarith) hε_pos
        linarith
    _ = δ := by dsimp only [ε]; field_simp [hcoeff_pos.ne', hC_pos.ne']; ring

/-- Removing a finite set `S` from an open set `U` preserves `dualNormSq` for any finite measure
giving zero mass to `S` (in particular any measure `≪ volume`). -/
theorem dualNormSq_sdiff_finset {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ)
    {μ : Measure ℂ} [IsFiniteMeasure μ] (hμS : μ (S : Set ℂ) = 0) :
    dualNormSq (U \ (S : Set ℂ)) (zeroSpace (U \ (S : Set ℂ))) μ =
      dualNormSq U (zeroSpace U) μ := by
  have hle : dualNormSq (U \ (S : Set ℂ)) (zeroSpace (U \ (S : Set ℂ))) μ ≤
      dualNormSq U (zeroSpace U) μ :=
    dualNormSq_zeroSpace_mono (hU.sdiff S.finite_toSet.isClosed) Set.sdiff_subset
  refine le_antisymm hle ?_
  unfold dualNormSq
  refine iSup₂_le fun f hf => ?_
  rcases hf with ⟨hfz, hfpos⟩
  let g : ℕ → ℂ → ℝ := fun k z => finLogCutoff S (cutoffr k) (cutoffR k) z * f z
  have hg_zero : ∀ k, g k ∈ zeroSpace (U \ (S : Set ℂ)) := fun k => by
    refine ⟨(contDiff_finLogCutoff S (cutoffr_pos k) (two_mul_cutoffr_lt k)).mul hfz.1,
      hfz.2.1.mul_left, ?_⟩
    intro z hz
    refine ⟨hfz.2.2 (tsupport_mul_subset_right hz), fun hzS => ?_⟩
    have h0 : g k =ᶠ[𝓝 z] 0 := by
      filter_upwards [Metric.ball_mem_nhds z (cutoffr_pos k)] with y hy
      have hy' : ‖y - z‖ ≤ 2 * cutoffr k := by
        rw [mem_ball, dist_eq_norm] at hy; linarith [cutoffr_pos k]
      simp [g, finLogCutoff_eq_zero_near S (cutoffr_pos k) (two_mul_cutoffr_lt k) hzS hy']
    exact (notMem_tsupport_iff_eventuallyEq.2 h0) hz
  obtain ⟨M0, hM0⟩ := hfz.1.continuous.bounded_above_of_compact_support hfz.2.1
  set M := max M0 0
  have hMf : ∀ z, |f z| ≤ M := fun z => (hM0 z).trans (le_max_left _ _)
  have hμ_ae : ∀ᵐ z ∂μ, z ∉ (S : Set ℂ) := by rw [ae_iff]; simpa using hμS
  have hint_g : Tendsto (fun k => ∫ z, g k z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => ((hg_zero k).1.continuous).aestronglyMeasurable) (integrable_const M)
      (fun k => Eventually.of_forall fun z => ?_) ?_
    · rw [Real.norm_eq_abs]
      have hb := finLogCutoff_mem_Icc S (cutoffr k) (cutoffR k) z
      calc |finLogCutoff S (cutoffr k) (cutoffR k) z * f z| = finLogCutoff S (cutoffr k) (cutoffR k) z * |f z| := by
            rw [abs_mul, abs_of_nonneg hb.1]
        _ ≤ 1 * M := mul_le_mul hb.2 (hMf z) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [hμ_ae] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [finLogCutoff_eventually_one S hz] with k hk
      simp [g, hk]
  have hE_eq : ∀ k, dirichletEnergyOn (U \ (S : Set ℂ)) (g k) =
      (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ (g k) z‖ ^ 2 := fun k => by
    unfold dirichletEnergyOn; congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : g k =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.1 fun hts => hz ((hg_zero k).2.2 hts)
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  have hEf_eq : dirichletEnergyOn U f = (2 * Real.pi)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    unfold dirichletEnergyOn; congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : f =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.1 fun hts => hz (hfz.2.2 hts)
    rw [h0.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
  have hE_lim : Tendsto (fun k => dirichletEnergyOn (U \ (S : Set ℂ)) (g k)) atTop (𝓝 (dirichletEnergyOn U f)) := by
    simp_rw [hE_eq, hEf_eq]
    refine Tendsto.const_mul _ (tendsto_sq_norm_fderiv_of_diff
      (fun k => contDiff_top_continuous_fderiv (hg_zero k).1)
      (contDiff_top_continuous_fderiv hfz.1)
      (fun k => integrable_norm_fderiv_sq (hg_zero k).1 (hg_zero k).2.1)
      (integrable_norm_fderiv_sq hfz.1 hfz.2.1)
      (tendsto_fderiv_finLogCutoff_sq S hfz.1 hfz.2.1))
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
  have hzero : ∀ (f : ℂ → ℝ), testMeasPos f (S : Set ℂ) = 0 :=
    fun f => withDensity_absolutelyContinuous _ _ hvolS
  have hzero_neg : ∀ (f : ℂ → ℝ), testMeasNeg f (S : Set ℂ) = 0 :=
    fun f => withDensity_absolutelyContinuous _ _ hvolS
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
  have htriv := hExt.isTrivialSigma_iInf_restrictSigma hU Set.sdiff_subset hOanti hOU hsep
  intro B ⟨B', hB'm, hBB'⟩
  -- For each n, `B'` is in `readSigma P (fun x => restrictField (O n) (h x))`, hence `Known` in
  -- `observed (fun x => restrictField (O n) (h x))` = `restrictSigma (O n) h₀` modulo null sets!
  have hstep : ∀ n : ℕ, ∃ C : Set Ω, MeasurableSet[restrictSigma (O n) h₀] C ∧ B' =ᵐ[P] C := by
    intro n
    have hkn := N30_2ReadIndependence.known_of_readSigma (fun x => restrictField (O n) (h x))
      ((iInf_le (fun k => readSigma P (fun x => restrictField (O k) (h x))) n) B' hB'm)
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
      have hkn : O k ≤ O n := hOanti (le_trans hm hk)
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
    have hCm0 : MeasurableSet C_inf :=
      ((iInf_le (fun n => restrictSigma (O n) h₀) 0).trans (restrictSigma_le (O 0) hh₀.measurable)) _ hC_meas
    rw [measure_compl hCm0 (measure_ne_top P C_inf), h1, measure_univ, tsub_self]

/-- Functoriality of `Gauge.localize` for plane gauges (`constants` / `turns r`) along nested windows `W ≤ V ≤ U`. -/
private theorem localize_comp_localize {g : Gauge} (hg : g.plane) {U V W : Window}
    (hWV : W ≤ V) (hVU : V ≤ U) (T : Fld U) :
    g.localize W (g.localize V T) = g.localize W T := by
  by_cases hWne : (points W).Nonempty
  · have hVne : (points V).Nonempty := hWne.mono hWV
    have hWU : W ≤ U := hWV.trans hVU
    cases g with
    | absolute => exact absurd hg id
    | constants =>
      unfold Gauge.localize
      have h1 : restrictField W (Gauge.constants.pin (restrictField V T)) =
          shift (restrictField W T) (-(restrictField V T (unitTest V))) := by
        rw [N25_2.restrictField_eq hWV, N25_2.restrictField_eq hWU]
        exact N25_2Pin.fld_ext fun φ => by
          rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.pin_constants_apply,
            N25_2.restrictField_eq hVU, restrictDist_apply, restrictDist_apply, restrictDist_apply]
          have htest : testIncl V U (testIncl W V φ) = testIncl W U φ := by
            ext z; rw [coe_testIncl hVU, coe_testIncl hWV, coe_testIncl hWU]
          have hmass : mass (testIncl W V φ) = mass φ := by
            unfold mass; rw [coe_testIncl hWV]
          rw [htest, hmass]; ring
      rw [h1, N25_2Pin.pin_constants_shift hWne]
    | turns r =>
      unfold Gauge.localize
      have hr : 0 < r := hg
      let j : ℤ := -⌊restrictField V T (unitTest V) / r⌋
      have h1 : restrictField W ((Gauge.turns r).pin (restrictField V T)) =
          shift (restrictField W T) ((j : ℝ) * r) := by
        rw [N25_2Pin.pin_turns hVne hr]
        unfold N25_2Pin.canon
        rw [N25_2.restrictField_eq hWV, N25_2.restrictField_eq hWU]
        exact N25_2Pin.fld_ext fun φ => by
          rw [N25_2Pin.shift_apply, restrictDist_apply, N25_2Pin.shift_apply,
            N25_2.restrictField_eq hVU, restrictDist_apply, restrictDist_apply]
          dsimp only [j]
          rw [N25_2.restrictField_eq hVU]
          have htest : testIncl V U (testIncl W V φ) = testIncl W U φ := by
            ext z; rw [coe_testIncl hVU, coe_testIncl hWV, coe_testIncl hWU]
          have hmass : mass (testIncl W V φ) = mass φ := by
            unfold mass; rw [coe_testIncl hWV]
          rw [htest, hmass, restrictDist_apply, restrictDist_apply]
      rw [h1]
      exact N25_2Pin.pin_turns_shift hWne hr _ j
  · have := N25_2.subsingleton_fld hWne
    exact Subsingleton.elim _ _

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
  let V : Window := ⟨Metric.ball (0 : ℂ) (R + 1), isOpen_ball⟩
  let W : Window := ⟨Metric.ball (0 : ℂ) (R + 2), isOpen_ball⟩
  have hVpts : points V = Metric.ball (0 : ℂ) (R + 1) := rfl
  have hWpts : points W = Metric.ball (0 : ℂ) (R + 2) := rfl
  have hVne : (points V).Nonempty := ⟨0, by rw [hVpts, mem_ball, dist_self]; linarith⟩
  have hWne : (points W).Nonempty := ⟨0, by rw [hWpts, mem_ball, dist_self]; linarith⟩
  have hW_green : Greenian W := ⟨hWne, LQGMetric.zbAdmissible_of_isBounded (by
    change Bornology.IsBounded (Metric.ball (0 : ℂ) (R + 2)); exact isBounded_ball)⟩
  have hVW : insideCompactly V W := by
    refine ⟨?_, ?_⟩
    · rw [hVpts]
      exact (isCompact_closedBall (0 : ℂ) (R + 1)).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    · rw [hVpts, hWpts]
      exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
        (closedBall_subset_ball (by linarith))
  have hEquiv : Equivalent (g.properLaw W 0 V) (g.planeLaw V) :=
    N25_2.clause_one hg hW_green (fun _ _ => InnerProductSpace.harmonicAt_const 0) hVW
  -- Step 1: On `P`, `g.localize (O (n + N)) (h x)` is a measurable function `ψ_n (g.localize V (h x))`!
  have hON_le : ∀ n, O (n + N) ≤ V := fun n z hz =>
    ball_subset_ball (by linarith) (hN (n + N) (Nat.le_add_left N n) hz)
  have hloc_factor : ∀ (n : ℕ) (T : PlaneField),
      g.localize (O (n + N)) T = g.localize (O (n + N)) (g.localize V T) := fun n T =>
    (localize_comp_localize hg (hON_le n) le_top T).symm
  -- Step 2: `P.map (fun x => g.localize V (h x)) = g.planeLaw V`!
  have hVlaw : P.map (fun x => g.localize V (h x)) = g.planeLaw V := by
    have hlocV_m : Measurable (g.localize (U := ⊤) V) :=
      (N25_2Pin.measurable_pin hVne hg).comp (N25_2.measurable_restrictField le_top)
    rw [show (fun x => g.localize V (h x)) = g.localize V ∘ h from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hlocV_m.aemeasurable hh.1, hh.2]
    have hrep_m : Measurable (fun x : WPField (N25_2.period g) => g.localize ⊤ x.rep) :=
      (N25_2Pin.measurable_pin (V := ⊤) Set.univ_nonempty hg).comp
        ((N25_2.measurable_restrictField le_top).comp (N21_2.measurable_rep (N25_2.period_pos hg)))
    have e0 : g.planeLaw ⊤ = (wpField (N25_2.period g)).map (fun x => g.localize ⊤ x.rep) := by
      cases g <;> rfl
    have e1 : g.planeLaw V = (wpField (N25_2.period g)).map (fun x => g.localize V x.rep) := by
      cases g <;> rfl
    rw [e0, e1, Measure.map_map hlocV_m hrep_m]
    congr 1; funext x
    exact localize_comp_localize hg le_top le_top x.rep
  -- Step 3: Pull back `B` to an event `D` on `Fld V` in the germ σ-algebra of `g.localize (O (n + N))`,
  -- then transfer triviality from `gffLaw W 0` via `g.properLaw W 0 V ~ g.planeLaw V`!
  intro B ⟨B', hB'm, hBB'⟩
  have hstep : ∀ n : ℕ, ∃ D : Set (Fld V),
      MeasurableSet[observed (g.localize (U := V) (O (n + N)))] D ∧
      B' =ᵐ[P] (fun x => g.localize V (h x)) ⁻¹' D := by
    intro n
    have hkn := N30_2ReadIndependence.known_of_readSigma (fun x => g.localize (O (n + N)) (h x))
      ((iInf_le (fun k => readSigma P (fun x => g.localize (O k) (h x))) (n + N)) B' hB'm)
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
    have hle_win : O (k + N) ≤ O (n + N) := hOanti (Nat.add_le_add_right (le_trans hm hk) N)
    have hfactor : g.localize (U := V) (O (k + N)) =
        g.localize (U := O (n + N)) (O (k + N)) ∘ g.localize (U := V) (O (n + N)) := by
      funext T
      exact (localize_comp_localize hg hle_win (hON_le n) T).symm
    have hmeas_step : Measurable (g.localize (U := O (n + N)) (O (k + N))) := by
      by_cases hOk : (points (O (k + N))).Nonempty
      · exact (N25_2Pin.measurable_pin hOk hg).comp (N25_2.measurable_restrictField hle_win)
      · have := N25_2.subsingleton_fld hOk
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
      · have := N25_2.subsingleton_fld hO0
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
      exact localize_comp_localize hg (hON_le n) hVW' T
    obtain ⟨E, hEm, hDE⟩ := hD_meas n
    have hBW_eq : B_W = (g.localize (U := W) (O (n + N))) ⁻¹' E := by
      dsimp only [B_W]
      rw [← hDE, ← Set.preimage_comp, hloc_W]
    have hpin_m : Measurable (g.pin (U := O (n + N))) := by
      by_cases hOn : (points (O (n + N))).Nonempty
      · exact N25_2Pin.measurable_pin hOn hg
      · have := N25_2.subsingleton_fld hOn
        exact measurable_of_subsingleton_codomain _
    have hBW_res : B_W = (restrictField (U := W) (O (n + N))) ⁻¹' (g.pin ⁻¹' E) := by
      rw [hBW_eq]; rfl
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨?_, ⟨B_W, ⟨g.pin ⁻¹' E, hpin_m hEm, hBW_res.symm⟩, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    rw [hBW_res]
    exact (N25_2.measurable_restrictField hOW) (hpin_m hEm)
  have htrivW := zero_only_trivial_proper hW_green.2 (fun _ _ => InnerProductSpace.harmonicAt_const 0)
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
