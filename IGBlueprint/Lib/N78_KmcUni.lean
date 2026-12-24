import IGBlueprint.Lib.N78_KmvOff

/-!
# Node 78.1, convergence of the means: from countably many bumps to uniform convergence

Functions with one Lipschitz bound on a disc, whose integrals against the countably many small bumps `N78_Kmn.bmp n (denseSeq ℂ i)`
converge, converge uniformly on the disc of half the radius (`unif_of_lip`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv LQGMetric LQGMetric.HarmLoc

/-- The integral against a small bump is near the value at every point of its disc. -/
theorem bump_near {f : ℂ → ℝ} {O : Set ℂ} (hOH : O ⊆ points hWin) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y ∈ O, ∀ y' ∈ O, |f y - f y'| ≤ L * ‖y - y'‖) {n : ℕ} {x : ℂ} (hB : closedBall x (1 / ((n : ℝ) + 1)) ⊆ O)
    {y : ℂ} (hy : y ∈ closedBall x (1 / ((n : ℝ) + 1))) : |f y - ∫ z, f z * bmp n x z| ≤ L * (2 * (1 / ((n : ℝ) + 1))) := by
  have hc : ContinuousOn f O :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm]; exact hf a ha b hb).continuousOn
  have hap := bmp_apply (hB.trans hOH)
  have hI : Integrable (bmp n x : ℂ → ℝ) := (bmp n x).continuous.integrable_of_hasCompactSupport (bmp n x).hasCompactSupport
  have h1 : ∫ z, bmp n x z = 1 := by
    rw [integral_congr_ae (Eventually.of_forall hap), integral_unitBump]
  have hi : Integrable fun z => f z * bmp n x z := N4_5ZM.integrable_mul_of_cont _ (hc.mono ((bmp_supp n x).trans hB))
  have h2 : f y - ∫ z, f z * bmp n x z = ∫ z, (f y * bmp n x z - f z * bmp n x z) := by
    rw [integral_sub (hI.const_mul _) hi, integral_const_mul, h1, mul_one]
  have h3 : L * (2 * (1 / ((n : ℝ) + 1))) = ∫ z, L * (2 * (1 / ((n : ℝ) + 1))) * bmp n x z := by
    rw [integral_const_mul, h1, mul_one]
  rw [h2, h3, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hI.const_mul _) (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport (bmp n x)
  · have h0 : 0 ≤ bmp n x z := by
      rw [hap, unitBump_apply]
      exact mul_nonneg (inv_nonneg.2 (GM.integral_radProf_pos (rad_pos n)).le) (GM.radProf_nonneg _ _)
    have hz' := bmp_supp n x hz
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_right ((hf y (hB hy) z (hB hz')).trans (mul_le_mul_of_nonneg_left ?_ hL)) h0
    rw [← dist_eq_norm]
    have h4 := dist_triangle_right y z x
    rw [mem_closedBall] at hy hz'
    linarith
  · have h9 : bmp n x z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp only [h9, mul_zero, sub_zero, norm_zero, le_refl]

/-- **Uniform convergence from countably many bumps.** -/
theorem unif_of_lip {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℂ → ℝ} {z : ℂ} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hH : ball z (2 * ρ) ⊆ points hWin)
    (hf : ∀ᶠ s in l, ∀ y ∈ ball z (2 * ρ), ∀ y' ∈ ball z (2 * ρ), |f s y - f s y'| ≤ L * ‖y - y'‖)
    (hb : ∀ n i : ℕ, closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ ball z (2 * ρ) →
      ∃ c : ℝ, Tendsto (fun s => ∫ y, f s y * bmp n (TopologicalSpace.denseSeq ℂ i) y) l (𝓝 c)) :
    ∃ m : ℂ → ℝ, TendstoUniformlyOn f m l (ball z ρ) := by
  have hU : UniformCauchySeqOn f l (ball z ρ) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have hη : 0 < min (ρ / 2) (ε / (8 * (L + 1))) := lt_min (by positivity) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    have hn1 : 1 / ((n : ℝ) + 1) < ρ / 2 := hn.trans_le (min_le_left _ _)
    have hn2 : L * (2 * (1 / ((n : ℝ) + 1))) ≤ ε / 4 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ ε / (8 * (L + 1)) := (hn.trans_le (min_le_right _ _)).le
      have h2 : L * (2 * (1 / ((n : ℝ) + 1))) ≤ (L + 1) * (2 * (ε / (8 * (L + 1)))) := by
        have := rad_pos n
        gcongr
        linarith
      refine h2.trans (le_of_eq ?_)
      field_simp
      norm_num
    obtain ⟨t, ht⟩ := (isCompact_closedBall z ρ).elim_finite_subcover
      (fun i : ℕ => ball (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1))) (fun _ => isOpen_ball) fun y _ => by
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt y (rad_pos n)
        exact mem_iUnion.2 ⟨i, hi⟩
    have hC : ∀ᶠ p : ι × ι in l ×ˢ l, ∀ i ∈ t,
        closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ ball z (2 * ρ) →
          |(∫ y, f p.1 y * bmp n (TopologicalSpace.denseSeq ℂ i) y) - ∫ y, f p.2 y * bmp n (TopologicalSpace.denseSeq ℂ i) y|
            < ε / 4 := by
      refine (Filter.eventually_all_finset t).2 fun i _ => ?_
      by_cases hi : closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ ball z (2 * ρ)
      · obtain ⟨c, hc⟩ := hb n i hi
        have h1 := (((hc.comp tendsto_fst).sub (hc.comp tendsto_snd)).abs)
        rw [sub_self, abs_zero] at h1
        filter_upwards [h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with p hp _
        exact hp
      · exact Eventually.of_forall fun _ h => absurd h hi
    filter_upwards [hC, hf.prod_mk hf] with p hp hq y hy
    refine hεu ?_
    obtain ⟨i, hit, hyi⟩ := mem_iUnion₂.1 (ht (ball_subset_closedBall hy))
    have hB : closedBall (TopologicalSpace.denseSeq ℂ i) (1 / ((n : ℝ) + 1)) ⊆ ball z (2 * ρ) := fun x hx => by
      have h1 := dist_triangle4 x (TopologicalSpace.denseSeq ℂ i) y z
      rw [mem_closedBall] at hx
      rw [mem_ball] at hy hyi ⊢
      rw [dist_comm] at hyi
      linarith
    have h1 := bump_near hH hL hq.1 hB (ball_subset_closedBall hyi)
    have h2 := bump_near hH hL hq.2 hB (ball_subset_closedBall hyi)
    have h3 := hp i hit hB
    rw [Real.dist_eq]
    rw [abs_le] at h1 h2
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hp : ∀ y ∈ ball z ρ, ∃ c : ℝ, Tendsto (fun s => f s y) l (𝓝 c) := fun y hy =>
    cauchy_map_iff_exists_tendsto.1 (hU.cauchy_map hy)
  choose! m hm using hp
  exact ⟨m, hU.tendstoUniformlyOn_of_tendsto hm⟩

end IGBlueprint.Lib.N78_Kmc
