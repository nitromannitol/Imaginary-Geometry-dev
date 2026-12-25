import IGBlueprint.Lib.PrintedReflectAcross
import IGBlueprint.Lib.PrintedReflectJump
import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N24_5G

/-!
# One side of the difference near a boundary point

For a chart of a half disc into the exterior of a hull whose diameter goes to the hull, the exterior coordinate of the
chart reflects across the diameter. Two elementary facts used with it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

/-- A continuous function whose exponential is constant on a preconnected set is constant. -/
theorem const_of_exp_eq_const {U : Set ℂ} (hU : IsPreconnected U) {h : ℂ → ℂ} (hc : ContinuousOn h U) {c : ℂ}
    (he : ∀ w ∈ U, exp (h w) = c) {w0 w1 : ℂ} (h0 : w0 ∈ U) (h1 : w1 ∈ U) : h w0 = h w1 := by
  have hc0 : c ≠ 0 := by
    rw [← he w0 h0]
    exact exp_ne_zero _
  have hre : ∀ w ∈ U, (h w).re = Real.log ‖c‖ := by
    intro w hw
    rw [← he w hw, norm_exp, Real.log_exp]
  have hgap : ∀ a ∈ U, ∀ b ∈ U, (h a).im < (h b).im → False := by
    intro a ha b hb hab
    have h2 : exp (h b) = exp (h a) := (he b hb).trans (he a ha).symm
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
    have h3 : (h b).im = (h a).im + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have h4 : (0 : ℝ) < n := by
      have : 0 < (n : ℝ) * (2 * π) := by linarith
      exact pos_of_mul_pos_left this (by positivity)
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by exact_mod_cast h4)
    have h6 : (h a).im + π ≤ (h b).im := by nlinarith [Real.pi_pos]
    obtain ⟨w, hw, hwi⟩ := hU.intermediate_value ha hb (continuous_im.comp_continuousOn hc)
      (show (h a).im + π ∈ Icc (h a).im (h b).im from ⟨by linarith [Real.pi_pos], h6⟩)
    have h7 : exp (h w) = -exp (h a) := by
      have h8 : h w = h a + π * I := by
        refine Complex.ext ?_ ?_
        · simp [hre w hw, hre a ha]
        · simpa using hwi
      rw [h8, exp_add, exp_pi_mul_I, mul_neg_one]
    rw [he w hw, he a ha] at h7
    exact hc0 (by linear_combination h7 / 2)
  have him : (h w0).im = (h w1).im := by
    rcases lt_trichotomy (h w0).im (h w1).im with hl | he' | hl
    · exact (hgap w0 h0 w1 h1 hl).elim
    · exact he'
    · exact (hgap w1 h1 w0 h0 hl).elim
  exact Complex.ext ((hre w0 h0).trans (hre w1 h1).symm) him

/-- The exterior of a compact set with connected complement is its complement. -/
theorem ext_eq_compl {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected Kᶜ) : ext K = Kᶜ := by
  refine Subset.antisymm (fun z hz => Hull.ext_disjoint hz) fun z hz => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hpole : pole ∈ closure (pt '' Kᶜ) := by
    have ht : Tendsto (fun r : ℝ => pt (r : ℂ)) atTop (𝓝 pole) :=
      IGBlueprint.Lib.N24_5.tendsto_pt_cobounded'.comp (by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact tendsto_abs_atTop_atTop)
    refine mem_closure_of_tendsto ht ((eventually_gt_atTop (max R 0)).mono fun r hr => ⟨r, fun hm => ?_, rfl⟩)
    have h1 := hR _ hm
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [le_abs_self r, le_max_left R 0]
  have hA : IsPreconnected (insert pole (pt '' Kᶜ)) :=
    (hc.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hpole subset_closure)
  have hsub : insert pole (pt '' Kᶜ) ⊆ (pt '' K)ᶜ := by
    rintro _ (rfl | ⟨w, hw, rfl⟩) ⟨w', hw', he⟩
    · exact OnePoint.coe_ne_infty _ he
    · exact hw (OnePoint.coe_injective he ▸ hw')
  exact hA.subset_connectedComponentIn (mem_insert _ _) hsub (mem_insert_of_mem _ ⟨z, hz, rfl⟩)

/-- **The exterior coordinate of a chart reflects across the diameter.** -/
theorem side_reflect {K : Set ℂ} (hK : Hull K) {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (halfDisk r)) (hmem : ∀ w ∈ halfDisk r, φ w ∈ ext K)
    (hb : ∀ x ∈ Ioo (-r) r, ∃ b ∈ K, Tendsto φ (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 b)) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball 0 s) ∧ (Φ 0).re = 0 ∧
      ((deriv Φ 0).re = 0 ∧ 0 < (deriv Φ 0).im) ∧ (∀ w ∈ halfDisk s, exp (Φ w) = J K (φ w)) ∧
      ∀ w ∈ halfDisk s, deriv (J K) (φ w) * deriv φ w = exp (Φ w) * deriv Φ w := by
  have hO : IsOpen (halfDisk r) := Lib.N30_2Fin.isOpen_halfDisk r
  have hJd : DifferentiableOn ℂ (fun w => J K (φ w)) (halfDisk r) := hK.J_diff.comp hφ hmem
  obtain ⟨s, hs, hsr, Φ, hΦ, hexp, hre, hder⟩ := exists_log_across hr hJd
    (fun w hw => (mem_punc.1 (hK.J_mem (hmem w hw))).2)
    (fun w hw => (mem_punc.1 (hK.J_mem (hmem w hw))).1) fun x hx => by
      obtain ⟨b, hbK, hbl⟩ := hb x hx
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · obtain ⟨ε, hε, h⟩ := hK.J_near ha
        have h1 : ∀ᶠ w in 𝓝[IGBlueprint.H] (x : ℂ), dist (φ w) b < ε := hbl.eventually (ball_mem_nhds b hε)
        have h2 : ∀ᶠ w in 𝓝[IGBlueprint.H] (x : ℂ), w ∈ ball (0 : ℂ) r := by
          refine mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_)
          rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
          exact abs_lt.2 ⟨hx.1, hx.2⟩
        filter_upwards [self_mem_nhdsWithin, h1, h2] with w hw hwb hwr
        exact h _ (hmem w ⟨hw, hwr⟩) ⟨b, hbK, hwb⟩
      · have h2 : ∀ᶠ w in 𝓝[IGBlueprint.H] (x : ℂ), w ∈ ball (0 : ℂ) r := by
          refine mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ?_)
          rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
          exact abs_lt.2 ⟨hx.1, hx.2⟩
        filter_upwards [self_mem_nhdsWithin, h2] with w hw hwr
        exact (mem_punc.1 (hK.J_mem (hmem w ⟨hw, hwr⟩))).1.trans ha
  have h0 : (0 : ℝ) ∈ Ioo (-s) s := ⟨neg_lt_zero.2 hs, hs⟩
  refine ⟨s, hs, hsr, Φ, hΦ, by simpa using hre 0 h0, by simpa using hder 0 h0, hexp, fun w hw => ?_⟩
  have hwr : w ∈ halfDisk r := Lib.N30_2Fin.halfDisk_mono hsr hw
  have h1 : HasDerivAt (fun v => J K (φ v)) (deriv (J K) (φ w) * deriv φ w) w := by
    have h2 : HasDerivAt (J K) (deriv (J K) (φ w)) (φ w) :=
      (hK.J_diff.differentiableAt (hK.isOpen_ext.mem_nhds (hmem w hwr))).hasDerivAt
    exact h2.comp w (hφ.differentiableAt (hO.mem_nhds hwr)).hasDerivAt
  have h3 : HasDerivAt (fun v => exp (Φ v)) (exp (Φ w) * deriv Φ w) w :=
    (hΦ w hw.2).differentiableAt.hasDerivAt.cexp
  refine h1.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [(Lib.N30_2Fin.isOpen_halfDisk s).mem_nhds hw] with v hv
  exact (hexp v hv).symm

end IGBlueprint.PrintedP5
