import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N22_1ExitRecordStop
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_5BankResidual
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_3PersistenceComplete
import IGBlueprint.Lib.N27_3FirstContactHelpers
import IGBlueprint.Lib.N29_2ExteriorCorrection
import IGBlueprint.Lib.N27_3Realization
import IGBlueprint.Lib.N27_3BankHeights
import IGBlueprint.Lib.N27_3Regime4
import IGBlueprint.Lib.N27_3PocketChart
import IGBlueprint.Lib.N27_3GateAlgebra
import IGBlueprint.Lib.N27_3GatePairRule
import IGBlueprint.Lib.N27_3FiberLaw
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N30_2SplitConditional
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N4_6RandomEdge
import QuantumZipper.Proofs.Thm18.LWExcMaxPrin

/-!
# Node 27.3 — Complete First-Contact Rule Theorem (`N27_3FirstContactComplete`)

Strict standard-only capstone module (zero `sorry`s, acyclic below `S27Arrival`) proving the
complete first-contact rule clause of Node 27.3:
  `∀ᵐ x ∂P, ∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t`
for any `OrdinaryFamily b k P z θ h γ` on `Fin 2` (covering BOTH whole-plane `b.U = ⊤` and
proper domains `b.U ≠ ⊤`), taking `h22 : N25_1.N22_1Hyp`, `h24 : N24_1Hyp`,
`h25_1 : N25_1Hyp`, and `h27_4 : N27_4Hyp k` explicitly.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical ComplexOrder
open InteractingSLE SupercriticalConformalCovariance

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib LQGMetric QuantumZipper
open N4_6 N4_6TurnGraph N4_6ReceiveCoord N4_6ReceiveInverse N4_6LiftCode N4_6FlaredChoice
open N42_1WordField N27_3

/-! ## Section 1: Removable Boundary Singularity, Left Regime-4, and Opposite-Infinity Identity -/

/-- **Removable boundary point for bounded harmonic functions on `halfDisk R`**:
If `u : ℂ → ℝ` is harmonic and bounded on `halfDisk R` (`0 < R`), and `u z → 0` along `𝓝[H] t`
for every `t ∈ Ioo (-R) R \ {0}`, then `u z → 0` along `𝓝[H] 0` as well! -/
theorem tendsto_zero_at_origin_of_bounded_harmonic_halfDisk {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    {u : ℂ → ℝ} (hu_harm : Harmonic (halfDisk R) u)
    (hu_bdd : ∀ z ∈ halfDisk R, |u z| ≤ M)
    (hu_bdry : ∀ t ∈ Ioo (-R) R, t ≠ 0 → Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Tendsto u (𝓝[H] (0 : ℂ)) (𝓝 0) := by
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hr_lt : r < R := half_lt_self hR
  have hsub : halfDisk r ⊆ halfDisk R := fun z hz =>
    ⟨hz.1, Metric.ball_subset_ball hr_lt.le hz.2⟩
  have hopen_r : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have hupper : ∀ (v : ℂ → ℝ), Harmonic (halfDisk R) v →
      (∀ z ∈ halfDisk R, v z ≤ M) →
      (∀ t ∈ Ioo (-R) R, t ≠ 0 → Tendsto v (𝓝[H] (t : ℂ)) (𝓝 0)) →
      ∀ ε₀ > 0, ∃ ρ > 0, ∀ z ∈ halfDisk ρ, v z ≤ 2 * ε₀ := by
    intro v hv_harm hv_le hv_bdry ε₀ hε₀
    have hr_mem : r ∈ Ioo (-R) R := ⟨by linarith, hr_lt⟩
    have hnr_mem : -r ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
    obtain ⟨η₁, hη₁, hη₁_le⟩ := Metric.eventually_nhdsWithin_iff.1
      ((hv_bdry r hr_mem hr.ne').eventually (Iio_mem_nhds hε₀))
    obtain ⟨η₂, hη₂, hη₂_le⟩ := Metric.eventually_nhdsWithin_iff.1
      ((hv_bdry (-r) hnr_mem (neg_ne_zero.2 hr.ne')).eventually (Iio_mem_nhds hε₀))
    let η := min (min η₁ η₂) (r / 2)
    have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (half_pos hr)
    let K_arc : Set ℂ := {z | ‖z‖ = r ∧ 0 ≤ z.im ∧ η ≤ dist z (r : ℂ) ∧ η ≤ dist z ((-r : ℝ) : ℂ)}
    have hK_cl : IsClosed K_arc :=
      ((isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)).inter
        ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
          (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    have hK_cpt : IsCompact K_arc :=
      (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hK_cl fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hz.1.le
    have hK_im_pos : ∀ z ∈ K_arc, 0 < z.im := fun z hz => by
      rcases eq_or_lt_of_le hz.2.1 with him0 | himp
      · exfalso
        have hre_sq : z.re ^ 2 = r ^ 2 := by
          have := Complex.sq_norm z; rw [hz.1, Complex.normSq_apply, ← him0] at this; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hre_sq with hre | hre
        · have hz_eq : z = (r : ℂ) := Complex.ext (by simpa using hre) (by simpa using him0.symm)
          have := hz.2.2.1; rw [hz_eq, dist_self] at this; linarith
        · have hz_eq : z = ((-r : ℝ) : ℂ) := Complex.ext (by simpa using hre) (by simpa using him0.symm)
          have := hz.2.2.2; rw [hz_eq, dist_self] at this; linarith
      · exact himp
    have hη'_ex : ∃ η' > 0, ∀ z ∈ K_arc, η' ≤ z.im := by
      rcases K_arc.eq_empty_or_nonempty with hKe | hKne
      · exact ⟨1, one_pos, fun z hz => by rw [hKe] at hz; exact hz.elim⟩
      · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_cpt.exists_isMinOn hKne Complex.continuous_im.continuousOn
        exact ⟨z₀.im, hK_im_pos z₀ hz₀K, fun z hz => hz₀min hz⟩
    obtain ⟨η', hη', hK_im_ge⟩ := hη'_ex
    have hbar : ∀ δ > 0, ∀ z ∈ halfDisk r,
        v z ≤ ε₀ + (M / η') * z.im + δ * Real.log (2 * r / ‖z‖) := fun δ hδ => by
      let w : ℂ → ℝ := fun z => v z - ε₀ - (M / η') * z.im - δ * Real.log (2 * r / ‖z‖)
      have hw_harm : InnerProductSpace.HarmonicOnNhd w (halfDisk r) := fun z hz => by
        have h1 := hv_harm z (hsub hz)
        have h2 : InnerProductSpace.HarmonicAt (fun _ : ℂ => ε₀) z :=
          (analyticAt_const (𝕜 := ℂ) (v := (ε₀ : ℂ))).harmonicAt_re
        have h3 : InnerProductSpace.HarmonicAt (fun q : ℂ => (M / η') * q.im) z := by
          have : (fun q : ℂ => (M / η') * q.im) = fun q => (((M / η' : ℝ) : ℂ) * q).im := by
            funext q; simp
          rw [this]; exact (analyticAt_const.mul analyticAt_id).harmonicAt_im
        have h4 : InnerProductSpace.HarmonicAt (fun q : ℂ => δ * Real.log (2 * r / ‖q‖)) z := by
          have hz_slit : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hz.1)
          have hlog_an : AnalyticAt ℂ (fun q : ℂ => ((δ : ℂ) * (Complex.log ((2 * r : ℝ) : ℂ) - Complex.log q))) z :=
            analyticAt_const.mul (analyticAt_const.sub (Complex.analyticAt_clog hz_slit))
          have hlog_eq : (fun q : ℂ => δ * Real.log (2 * r / ‖q‖)) =ᶠ[𝓝 z]
              fun q => ((δ : ℂ) * (Complex.log ((2 * r : ℝ) : ℂ) - Complex.log q)).re := by
            filter_upwards [hopen_r.mem_nhds hz] with q hq
            have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 (fun h0 => by rw [h0] at hq; exact lt_irrefl _ hq.1)
            have h2r_pos : 0 < 2 * r := by positivity
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              Complex.sub_re, Complex.log_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2r_pos]
            rw [Real.log_div h2r_pos.ne' hq_pos.ne']
          exact hlog_an.harmonicAt_re.congr hlog_eq.symm
        exact ((h1.sub h2).sub h3).sub h4
      have hw_le : ∀ z ∈ halfDisk r, w z ≤ 0 := by
        refine QuantumZipper.Thm18Asm.LWFar.lwExc_harm_le_zero hopen_r hw_harm (fun x₀ hx₀ ε hε => ?_)
          (fun ε hε => ⟨r + 1, fun y hy hyn => by
            have : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
            linarith⟩)
        have hx₀_cl : x₀ ∈ closure (halfDisk r) := hx₀.1
        have hx₀_le_r : ‖x₀‖ ≤ r := by
          have := (closure_mono inter_subset_right |>.trans closure_ball_subset_closedBall) hx₀_cl
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        have hx₀_im : 0 ≤ x₀.im := by
          have : closure (halfDisk r) ⊆ {z : ℂ | 0 ≤ z.im} :=
            closure_minimal (fun z hz => hz.1.le) (isClosed_le continuous_const Complex.continuous_im)
          exact this hx₀_cl
        by_cases hx₀_zero : x₀ = 0
        · subst hx₀_zero
          let δ₁ := min r (2 * r * Real.exp (-M / δ))
          have hδ₁ : 0 < δ₁ := lt_min hr (mul_pos (by positivity) (Real.exp_pos _))
          refine ⟨δ₁, hδ₁, fun y hy hy_lt => ?_⟩
          have hy_norm : ‖y‖ < 2 * r * Real.exp (-M / δ) :=
            lt_of_lt_of_le (by simpa [dist_zero_right] using hy_lt) (min_le_right _ _)
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hy; exact lt_irrefl _ hy.1
          have hdiv_gt : Real.exp (M / δ) < 2 * r / ‖y‖ := by
            rw [lt_div_iff₀ hy_pos]
            have : Real.exp (M / δ) * Real.exp (-M / δ) = 1 := by
              rw [← Real.exp_add]; simp [neg_div]
            have h1 := mul_lt_mul_of_pos_left hy_norm (Real.exp_pos (M / δ))
            nlinarith
          have hlog_gt : M / δ < Real.log (2 * r / ‖y‖) := by
            have := Real.log_lt_log (Real.exp_pos _) hdiv_gt
            rwa [Real.log_exp] at this
          have hmul : M < δ * Real.log (2 * r / ‖y‖) := by
            rwa [div_lt_iff₀' hδ] at hlog_gt
          have hv_y : v y ≤ M := hv_le y (hsub hy)
          have him_nn : 0 ≤ (M / η') * y.im := mul_nonneg (div_nonneg hM.le hη'.le) hy.1.le
          dsimp only [w]; linarith
        · rcases eq_or_lt_of_le hx₀_im with him0 | him_pos
          · have hx₀_eq : x₀ = (x₀.re : ℂ) := Complex.ext rfl (by simpa using him0.symm)
            have hx₀_re_ne : x₀.re ≠ 0 := fun h => hx₀_zero (by rw [hx₀_eq, h]; simp)
            have hx₀_re_mem : x₀.re ∈ Ioo (-R) R := by
              have h1 : |x₀.re| ≤ r := by
                have := Complex.abs_re_le_norm x₀; linarith
              rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
            obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.eventually_nhdsWithin_iff.1
              ((hv_bdry x₀.re hx₀_re_mem hx₀_re_ne).eventually (Iio_mem_nhds ε₀))
            refine ⟨δ₁, hδ₁, fun y hy hy_lt => ?_⟩
            have hvy : v y < ε₀ := hδ₁_le (by rwa [← hx₀_eq]) hy.1
            have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hy; exact lt_irrefl _ hy.1
            have hy_lt_r : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
            have hlog_nn : 0 ≤ Real.log (2 * r / ‖y‖) := Real.log_nonneg (by rw [le_div_iff₀ hy_pos]; linarith)
            have him_nn : 0 ≤ (M / η') * y.im := mul_nonneg (div_nonneg hM.le hη'.le) hy.1.le
            dsimp only [w]; nlinarith
          · have hx₀_norm : ‖x₀‖ = r := by
              rcases lt_or_eq_of_le hx₀_le_r with hlt | heq
              · exfalso; exact hx₀.2 (hopen_r.interior_eq ▸ ⟨him_pos, by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩)
              · exact heq
            by_cases hd1 : dist x₀ (r : ℂ) < η
            · refine ⟨η - dist x₀ (r : ℂ), sub_pos.2 hd1, fun y hy hy_lt => ?_⟩
              have hyd : dist y (r : ℂ) < η₁ :=
                (dist_triangle y x₀ (r : ℂ)).trans_lt (lt_of_lt_of_le (by linarith) ((min_le_left _ _).trans (min_le_left _ _)))
              have hvy : v y < ε₀ := hη₁_le hyd hy.1
              have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hy; exact lt_irrefl _ hy.1
              have hy_lt_r : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
              have hlog_nn : 0 ≤ Real.log (2 * r / ‖y‖) := Real.log_nonneg (by rw [le_div_iff₀ hy_pos]; linarith)
              have him_nn : 0 ≤ (M / η') * y.im := mul_nonneg (div_nonneg hM.le hη'.le) hy.1.le
              dsimp only [w]; nlinarith
            · by_cases hd2 : dist x₀ ((-r : ℝ) : ℂ) < η
              · refine ⟨η - dist x₀ ((-r : ℝ) : ℂ), sub_pos.2 hd2, fun y hy hy_lt => ?_⟩
                have hyd : dist y ((-r : ℝ) : ℂ) < η₂ :=
                  (dist_triangle y x₀ _).trans_lt (lt_of_lt_of_le (by linarith) ((min_le_left _ _).trans (min_le_right _ _)))
                have hvy : v y < ε₀ := hη₂_le hyd hy.1
                have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hy; exact lt_irrefl _ hy.1
                have hy_lt_r : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
                have hlog_nn : 0 ≤ Real.log (2 * r / ‖y‖) := Real.log_nonneg (by rw [le_div_iff₀ hy_pos]; linarith)
                have him_nn : 0 ≤ (M / η') * y.im := mul_nonneg (div_nonneg hM.le hη'.le) hy.1.le
                dsimp only [w]; nlinarith
              · have hx₀K : x₀ ∈ K_arc := ⟨hx₀_norm, hx₀_im, not_lt.1 hd1, not_lt.1 hd2⟩
                have hge : η' ≤ x₀.im := hK_im_ge x₀ hx₀K
                let δ₂ := ε₀ * η' / (2 * M)
                have hδ₂ : 0 < δ₂ := by positivity
                refine ⟨δ₂, hδ₂, fun y hy hy_lt => ?_⟩
                have hy_im : η' - δ₂ < y.im := by
                  have h1 : |y.im - x₀.im| ≤ ‖y - x₀‖ := by
                    simpa [Complex.sub_im] using Complex.abs_im_le_norm (y - x₀)
                  have h2 : ‖y - x₀‖ < δ₂ := by simpa [dist_eq_norm] using hy_lt
                  linarith [(abs_lt.1 (h1.trans_lt h2)).1]
                have hdom : M - ε₀ / 2 ≤ (M / η') * y.im := by
                  have h1 : (M / η') * (η' - δ₂) = M - ε₀ / 2 := by
                    dsimp only [δ₂]; field_simp [hη'.ne', hM.ne']; ring
                  nlinarith [div_pos hM hη']
                have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hy; exact lt_irrefl _ hy.1
                have hy_lt_r : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
                have hlog_nn : 0 ≤ Real.log (2 * r / ‖y‖) := Real.log_nonneg (by rw [le_div_iff₀ hy_pos]; linarith)
                have hv_y : v y ≤ M := hv_le y (hsub hy)
                dsimp only [w]; nlinarith
      intro z hz; have := hw_le z hz; dsimp only [w] at this; linarith
    have hfix : ∀ z ∈ halfDisk r, v z ≤ ε₀ + (M / η') * z.im := fun z hz => by
      by_contra hgt; push_neg at hgt
      set gap := v z - (ε₀ + (M / η') * z.im)
      have hgap : 0 < gap := sub_pos.2 hgt
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 fun h0 => by rw [h0] at hz; exact lt_irrefl _ hz.1
      have hz_lt_r : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      let L := Real.log (2 * r / ‖z‖) + 1
      have hL_pos : 0 < L := by
        have : 0 ≤ Real.log (2 * r / ‖z‖) := Real.log_nonneg (by rw [le_div_iff₀ hz_pos]; linarith)
        linarith
      have h1 := hbar (gap / (2 * L)) (by positivity) z hz
      have h2 : gap / (2 * L) * Real.log (2 * r / ‖z‖) ≤ gap / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        have : Real.log (2 * r / ‖z‖) ≤ L := by dsimp [L]; linarith
        nlinarith
      linarith
    let ρ := min r (ε₀ * η' / M)
    have hρ : 0 < ρ := lt_min hr (by positivity)
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    have hz_r : z ∈ halfDisk r := ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hz.2⟩
    have hzim : z.im ≤ ε₀ * η' / M := by
      have h1 : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
      have h2 : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      exact (h1.trans h2.le).trans (min_le_right _ _)
    have hmul : (M / η') * z.im ≤ ε₀ := by
      have := mul_le_mul_of_nonneg_left hzim (div_nonneg hM.le hη'.le)
      rwa [show (M / η') * (ε₀ * η' / M) = ε₀ by field_simp [hM.ne', hη'.ne']] at this
    linarith [hfix z hz_r]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ₁, hρ₁, h1⟩ := hupper u hu_harm (fun z hz => (abs_le.1 (hu_bdd z hz)).2) hu_bdry (ε / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, h2⟩ := hupper (fun z => -u z) (fun z hz => (hu_harm z hz).neg)
    (fun z hz => by linarith [(abs_le.1 (hu_bdd z hz)).1])
    (fun t ht ht0 => by simpa using (hu_bdry t ht ht0).neg) (ε / 4) (by positivity)
  refine Metric.eventually_nhdsWithin_iff.2 ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun z hz hH => ?_⟩
  have hz1 : z ∈ halfDisk ρ₁ := ⟨hH, Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_left _ _))⟩
  have hz2 : z ∈ halfDisk ρ₂ := ⟨hH, Metric.mem_ball.2 (lt_of_lt_of_le hz (min_le_right _ _))⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [h2 z hz2], by linarith [h1 z hz1]⟩

/-- **Upgrade bounded off-tip boundary limits to full `Corridor.matched`** (including the two
tips `x` and `y`!) on a 3-piece horseshoe corridor `C = mkHorseshoeCorridor x y r₁ ...`. -/
theorem corridor_matched_of_bounded_bank_limits {k x y r₁ l_box r_box ε h_top : ℝ}
    (hr₁ : 0 < r₁) (hε0 : 0 < ε)
    {f : ℂ → ℂ} {a_f : ℂ → ℝ} {V : Window} {m : ℂ → ℝ} {w : Word}
    (C := mkHorseshoeCorridor x y r₁ l_box r_box ε h_top f a_f)
    (hfits : C.fits V) (hharm : Harmonic (points V) m)
    (hw_harm : Harmonic H (w.mean k))
    (hbdd_x : ∃ M > 0, ∀ z ∈ shiftedHalfDisk x (2 * r₁), |m (f z) - chi k * a_f z - w.mean k z| ≤ M)
    (hbdd_y : ∃ M > 0, ∀ z ∈ shiftedHalfDisk y (2 * r₁), |m (f z) - chi k * a_f z - w.mean k z| ≤ M)
    (hlim_x : ∀ t ∈ Ioo (x - 2 * r₁) (x + 2 * r₁), t ≠ x →
      Tendsto (fun z => m (f z) - chi k * a_f z - w.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0))
    (hlim_y : ∀ t ∈ Ioo (y - 2 * r₁) (y + 2 * r₁), t ≠ y →
      Tendsto (fun z => m (f z) - chi k * a_f z - w.mean k z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    C.matched k w m := by
  have hD_harm : Harmonic (points C.outer) (fun z => m (f z) - chi k * a_f z - w.mean k z) := by
    intro z hz
    have hf_an : AnalyticAt ℂ f z := (hfits.2.2.2.2.2.2.2.2.2.2.1.analyticAt (C.outer.isOpen.mem_nhds hz))
    have hm_at := hharm (f z) (hfits.2.2.2.2.2.2.2.2.2.2.2.2.1 hz)
    have hmf : InnerProductSpace.HarmonicAt (m ∘ f) z := hm_at.comp_analyticAt hf_an
    have ha_at : InnerProductSpace.HarmonicAt (fun q => chi k * a_f q) z := by
      have hd_ne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn C.outer.isOpen
        hfits.2.2.2.2.2.2.2.2.2.2.1 hfits.2.2.2.2.2.2.2.2.2.2.2.1 hz
      have hlift := hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hfd_an : AnalyticAt ℂ (deriv f) z := hf_an.deriv
      have hL_an : AnalyticAt ℂ (fun q => Complex.log (deriv f q / deriv f z)) z :=
        (Complex.analyticAt_clog (by rw [div_self hd_ne]; exact Or.inl one_pos)).comp
          (hfd_an.div_const _)
      have hconst_im : ∀ᶠ q in 𝓝 z, a_f q = a_f z + (Complex.log (deriv f q / deriv f z)).im := by
        obtain ⟨ρ, hρ, hρ_sub, hρ_c⟩ : ∃ ρ > 0, Metric.ball z ρ ⊆ points C.outer ∧
            ∀ q ∈ Metric.ball z ρ, Complex.exp (Complex.log (deriv f q / deriv f z)) = deriv f q / deriv f z ∧
              |a_f q - a_f z - (Complex.log (deriv f q / deriv f z)).im| < π := by
          have h1 : ∀ᶠ q in 𝓝 z, deriv f q / deriv f z ∈ Complex.slitPlane :=
            (hfd_an.continuousAt.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self hd_ne]; exact Or.inl one_pos))
          have h2 : ContinuousAt (fun q => a_f q - a_f z - (Complex.log (deriv f q / deriv f z)).im) z :=
            ((hlift.1 z hz).continuousAt (C.outer.isOpen.mem_nhds hz)).sub continuousAt_const |>.sub
              (Complex.continuous_im.continuousAt.comp hL_an.continuousAt)
          have h3 : ∀ᶠ q in 𝓝 z, |a_f q - a_f z - (Complex.log (deriv f q / deriv f z)).im| < π := by
            have := h2.eventually (Metric.ball_mem_nhds _ Real.pi_pos)
            refine this.mono fun q hq => ?_
            simpa [Real.dist_eq, div_self hd_ne] using hq
          obtain ⟨ρ, hρ, hmem⟩ := Metric.eventually_nhds_iff.1 ((C.outer.isOpen.mem_nhds hz).and (h1.and h3))
          exact ⟨ρ, hρ, fun q hq => (hmem hq).1, fun q hq => ⟨Complex.exp_log (Complex.slitPlane_ne_zero (hmem hq).2.1), (hmem hq).2.2⟩⟩
        filter_upwards [Metric.ball_mem_nhds z hρ] with q hq
        have hqO := hρ_sub hq
        have hexp_q := (hlift.2 q hqO).2
        have hexp_z := (hlift.2 z hz).2
        have hexp_ratio : Complex.exp (((a_f q - a_f z - (Complex.log (deriv f q / deriv f z)).im : ℝ) : ℂ) * Complex.I) = 1 := by
          have hne_q : (‖deriv f q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hlift.2 q hqO).1).ne'
          have hne_z : (‖deriv f z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hd_ne).ne'
          have h1 : Complex.exp ((a_f q - a_f z : ℂ) * Complex.I) = (deriv f q / deriv f z) / ((‖deriv f q‖ / ‖deriv f z‖ : ℝ) : ℂ) := by
            rw [sub_mul, Complex.exp_sub]
            have hq_cis : Complex.exp ((a_f q : ℂ) * Complex.I) = deriv f q / (‖deriv f q‖ : ℂ) := by
              unfold cis at hexp_q; exact eq_div_of_mul_eq' hne_q hexp_q.symm
            have hz_cis : Complex.exp ((a_f z : ℂ) * Complex.I) = deriv f z / (‖deriv f z‖ : ℂ) := by
              unfold cis at hexp_z; exact eq_div_of_mul_eq' hne_z hexp_z.symm
            rw [hq_cis, hz_cis]; push_cast; field_simp [hne_q, hne_z, hd_ne]
          have h2 : Complex.exp (((Complex.log (deriv f q / deriv f z)).im : ℂ) * Complex.I) =
              (deriv f q / deriv f z) / ((‖deriv f q‖ / ‖deriv f z‖ : ℝ) : ℂ) := by
            have hL := (hρ_c q hq).1
            have hre : Real.exp (Complex.log (deriv f q / deriv f z)).re = ‖deriv f q‖ / ‖deriv f z‖ := by
              rw [Complex.log_re, norm_div, Real.exp_log (div_pos (norm_pos_iff.2 (hlift.2 q hqO).1) (norm_pos_iff.2 hd_ne))]
            have hsplit : Complex.exp (Complex.log (deriv f q / deriv f z)) =
                ((Real.exp (Complex.log (deriv f q / deriv f z)).re : ℝ) : ℂ) *
                Complex.exp (((Complex.log (deriv f q / deriv f z)).im : ℂ) * Complex.I) := by
              rw [← Complex.ofReal_exp, ← Complex.exp_add]; congr 1; exact Complex.re_add_im _
            rw [hL, hre] at hsplit
            have hnd : ((‖deriv f q‖ / ‖deriv f z‖ : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.2 (div_pos (norm_pos_iff.2 (hlift.2 q hqO).1) (norm_pos_iff.2 hd_ne)).ne'
            exact eq_div_of_mul_eq' hnd hsplit.symm
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_sub, h1, h2, div_self]
          exact div_ne_zero (div_ne_zero (hlift.2 q hqO).1 hd_ne)
            (Complex.ofReal_ne_zero.2 (div_pos (norm_pos_iff.2 (hlift.2 q hqO).1) (norm_pos_iff.2 hd_ne)).ne')
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp_ratio
        have him := congrArg Complex.im hn; simp at him
        have hlt := (hρ_c q hq).2
        have hn0 : n = 0 := by
          have hab : |(n : ℝ)| * (2 * π) < π := by
            have : |a_f q - a_f z - (Complex.log (deriv f q / deriv f z)).im| = |(n : ℝ) * (2 * π)| := by rw [him]
            rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt; exact hlt
          have hn_lt : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
          have : |n| < 1 := by exact_mod_cast hn_lt
          omega
        rw [hn0] at him; simp at him; linarith
      have han_c : InnerProductSpace.HarmonicAt (fun q => chi k * (a_f z + (Complex.log (deriv f q / deriv f z)).im)) z := by
        have : (fun q => chi k * (a_f z + (Complex.log (deriv f q / deriv f z)).im)) =
            fun q => ((chi k : ℂ) * ((a_f z : ℂ) * Complex.I + Complex.log (deriv f q / deriv f z))).im := by
          funext q; simp
        rw [this]
        exact (analyticAt_const.mul (analyticAt_const.add hL_an)).harmonicAt_im
      exact han_c.congr (hconst_im.mono fun q hq => by rw [hq])
    have hw_at := hw_harm z (hfits.2.2.1 hz)
    exact (hmf.sub ha_at).sub hw_at
  have hlim_at_x : Tendsto (fun z => m (f z) - chi k * a_f z - w.mean k z) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    obtain ⟨Mx, hMx, hbx⟩ := hbdd_x
    let ux : ℂ → ℝ := fun z => m (f (z + (x : ℂ))) - chi k * a_f (z + (x : ℂ)) - w.mean k (z + (x : ℂ))
    have hux_harm : Harmonic (halfDisk (2 * r₁)) ux := fun z hz => by
      have hz_sh : z + (x : ℂ) ∈ shiftedHalfDisk x (2 * r₁) :=
        ⟨by simpa using hz.1, by simpa [Metric.mem_ball, dist_eq_norm] using hz.2⟩
      exact (hD_harm (z + (x : ℂ)) (Or.inl (Or.inl hz_sh))).comp_analyticAt (analyticAt_id.add analyticAt_const)
    have hux_bdd : ∀ z ∈ halfDisk (2 * r₁), |ux z| ≤ Mx := fun z hz =>
      hbx _ ⟨by simpa using hz.1, by simpa [Metric.mem_ball, dist_eq_norm] using hz.2⟩
    have hux_bdry : ∀ t ∈ Ioo (-(2 * r₁)) (2 * r₁), t ≠ 0 → Tendsto ux (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht ht0 => by
      have h1 := hlim_x (t + x) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by intro h; apply ht0; linarith)
      have hmap : Tendsto (fun z : ℂ => z + (x : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] ((t + x : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
            simpa [Complex.ofReal_add] using h)
          (eventually_nhdsWithin_of_forall fun z hz => by simpa using hz)
      exact h1.comp hmap
    have h0 := tendsto_zero_at_origin_of_bounded_harmonic_halfDisk (by positivity) hMx hux_harm hux_bdd hux_bdry
    have hsub_map : Tendsto (fun z : ℂ => z - (x : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
          simpa using h)
        (eventually_nhdsWithin_of_forall fun z hz => by simpa using hz)
    exact (h0.comp hsub_map).congr fun z => by simp [ux]
  have hlim_at_y : Tendsto (fun z => m (f z) - chi k * a_f z - w.mean k z) (𝓝[H] (y : ℂ)) (𝓝 0) := by
    obtain ⟨My, hMy, hby⟩ := hbdd_y
    let uy : ℂ → ℝ := fun z => m (f (z + (y : ℂ))) - chi k * a_f (z + (y : ℂ)) - w.mean k (z + (y : ℂ))
    have huy_harm : Harmonic (halfDisk (2 * r₁)) uy := fun z hz => by
      have hz_sh : z + (y : ℂ) ∈ shiftedHalfDisk y (2 * r₁) :=
        ⟨by simpa using hz.1, by simpa [Metric.mem_ball, dist_eq_norm] using hz.2⟩
      exact (hD_harm (z + (y : ℂ)) (Or.inl (Or.inr hz_sh))).comp_analyticAt (analyticAt_id.add analyticAt_const)
    have huy_bdd : ∀ z ∈ halfDisk (2 * r₁), |uy z| ≤ My := fun z hz =>
      hby _ ⟨by simpa using hz.1, by simpa [Metric.mem_ball, dist_eq_norm] using hz.2⟩
    have huy_bdry : ∀ t ∈ Ioo (-(2 * r₁)) (2 * r₁), t ≠ 0 → Tendsto uy (𝓝[H] (t : ℂ)) (𝓝 0) := fun t ht ht0 => by
      have h1 := hlim_y (t + y) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by intro h; apply ht0; linarith)
      have hmap : Tendsto (fun z : ℂ => z + (y : ℂ)) (𝓝[H] (t : ℂ)) (𝓝[H] ((t + y : ℝ) : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
            simpa [Complex.ofReal_add] using h)
          (eventually_nhdsWithin_of_forall fun z hz => by simpa using hz)
      exact h1.comp hmap
    have h0 := tendsto_zero_at_origin_of_bounded_harmonic_halfDisk (by positivity) hMy huy_harm huy_bdd huy_bdry
    have hsub_map : Tendsto (fun z : ℂ => z - (y : ℂ)) (𝓝[H] (y : ℂ)) (𝓝[H] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
          simpa using h)
        (eventually_nhdsWithin_of_forall fun z hz => by simpa using hz)
    exact (h0.comp hsub_map).congr fun z => by simp [uy]
  intro c hc
  have hce : C.contacts = Icc (x - r₁) (x + r₁) ∪ Icc (y - r₁) (y + r₁) :=
    horseshoe_contacts_eq hr₁ hε0
  rw [hce] at hc
  rcases hc with hcx | hcy
  · refine ⟨r₁ / 2, half_pos hr₁, fun t ht => ?_⟩
    by_cases htx : t = x
    · subst htx; exact hlim_at_x
    · exact hlim_x t ⟨by linarith [hcx.1, ht.1], by linarith [hcx.2, ht.2]⟩ htx
  · refine ⟨r₁ / 2, half_pos hr₁, fun t ht => ?_⟩
    by_cases hty : t = y
    · subst hty; exact hlim_at_y
    · exact hlim_y t ⟨by linarith [hcy.1, ht.1], by linarith [hcy.2, ht.2]⟩ hty

/-- **Left-sided Regime-4 (`Δ ≤ -πχ`) exclusion inside a horseshoe `Corridor`**:
Mirror-symmetric twin of `N27_3Regime4.ae_corridor_regime4_no_bank_hit` for
`w₄_L := Word.one .left (-x₁) (Δ / lam k - 2)` (`x₁ > 0`, `Δ ≤ -π * chi k`), via `N15_3.chordal_swap`! -/
theorem ae_corridor_regime4_no_bank_hit_left {k x₁ Δ : ℝ} (hk : flowing k)
    (hx₁ : 0 < x₁) (hΔ : Δ ≤ -π * chi k)
    {C : Corridor} {V : Window} {m : ℂ → ℝ}
    (hfits : C.fits V) (hharm : Harmonic (points V) m) (hC_obs_le : C.obs ≤ hWin)
    (hmatch : C.matched k (.one .left (-x₁) (Δ / lam k - 2)) m)
    {N : Nest} (hN : N.valid) (hN_obs : N.middle.inside ≤ C.obs)
    (hN_flat : N.outer.flat ⊆ Ioo (-x₁) x₁)
    {G₀ : Fld N.middle.inside → Curve} (hG₀ : atOpening N k .bare G₀) :
    ∀ᵐ h_V ∂gffLaw V m,
      let H_obs := coordField C.obs C.f C.a (chi k) h_V
      let c := G₀ (restrictField N.middle.inside H_obs)
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y < -x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
  let wR : Word := .one .right x₁ (Δ / lam k - 2)
  let wL : Word := .one .left (-x₁) (Δ / lam k - 2)
  have hswap_eq : wR.swap = wL := by simp [wR, wL, Word.swap, Word.one, Side.select]
  have hordR : wR.ordered := (word_one_right_regime4_props hk hx₁).1
  have hordL : wL.ordered := hswap_eq ▸ N15_3.ordered_swap hordR
  have hreadyL : wL.ready := by
    refine (N4_6.ready_of_away hordL fun s p hp => ?_).1
    cases s <;> simp [wL, Word.atSide, Side.select, Word.one] at hp
    rcases hp with ⟨rfl, _⟩; exact neg_ne_zero.2 hx₁.ne'
  have hmatch_id : (idLaunch .bare).matchesOn N k (idLaunch wL) := by
    intro u hu
    have hu_lt : |u| < x₁ := abs_lt.2 (hN_flat ⟨hu.1.le, hu.2.le⟩)
    have hu_not_b : u ∉ Word.bare.marks := fun hm => by
      obtain ⟨s, p, hp, _⟩ := hm; cases s <;> simp [Word.atSide, Side.select, Word.bare] at hp
    have hu_not_w : u ∉ wL.marks := fun hm => by
      obtain ⟨s, p, hp, hpu⟩ := hm
      cases s <;> simp [Word.atSide, Side.select, wL, Word.one] at hp
      rcases hp with ⟨rfl, _⟩; linarith [(abs_lt.1 hu_lt).1]
    refine ⟨⟨fun h => absurd h hu_not_b, fun h => absurd h hu_not_w⟩,
      ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => ?_⟩
    show Word.bare.heights k u = wL.heights k u
    have h1 : Word.bare.heights k u = (if u < 0 then -lam k else lam k) := by
      unfold Word.heights InteractingSLE.forceBoundaryData Word.bare; split_ifs <;> simp
    have h2 : wL.heights k u = (if u < 0 then -lam k else lam k) := by
      unfold Word.heights InteractingSLE.forceBoundaryData
      split_ifs with hlt
      · have hfilt : Finset.univ.filter (fun i : Fin wL.left.length => u < wL.xL i) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false, not_lt]
          have hi : i = ⟨0, by simp [wL, Word.one, Side.select]⟩ := by
            ext; have := i.2; simp [wL, Word.one, Side.select] at this; omega
          subst hi; simp [Word.xL, wL, Word.one, Side.select]; linarith [(abs_lt.1 hu_lt).1]
        rw [hfilt]; simp
      · simp [wL, Word.one, Side.select]
    rw [h1, h2]
  have hG₀_wL : atOpening N k wL G₀ :=
    N4_6.atOpening_transfer hk.1 (n4_1 k hk.1).1 hN ready_bare hreadyL hmatch_id hG₀
  have hcomp : Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi k)))
      ((wL.field k).map (restrictField C.obs)) :=
    (n4_1 k hk.1).2 C V wL m hfits hordL hharm hmatch
  -- For `stageLaw k wR`-a.e. `a`, `a.path` cannot hit `realPt y` (`y > x₁`) while staying in `half` on `(0, u)`:
  have hno_R : ∀ᵐ c ∂chordal k wR,
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y > x₁,
        c.run u = realPt y ∧ (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    have hρ_le_crit : Δ / lam k - 2 ≤ crit k := by
      have hlam := lam_pos hk.1
      have h1 := pi_chi_eq_lam hk
      unfold crit; rw [sub_le_iff_le_add, div_le_iff₀ hlam]; nlinarith
    have hcrit_lt_avoid : crit k < avoid k := by unfold crit avoid; linarith
    have h24 := n2_4 k (Δ / lam k - 2) x₁ hk.1 hx₁
    have h24_2 := h24.2.1 (hρ_le_crit.trans_lt hcrit_lt_avoid)
    have h24_3 := h24.2.2.1 hρ_le_crit
    have hst_spec : IsStageLaw k wR (stageLaw k wR) := N2_6.isStageLaw_stageLaw hk.1 hordR
    have hchord_eq : chordal k wR = (stageLaw k wR).map Stage.path := N3_2.chordal_eq hk.1 hordR hst_spec
    have hst_reg : ∀ᵐ a ∂stageLaw k wR, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
      obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, hae⟩, _, hmap⟩ := hst_spec
      rw [← hmap]; refine ae_map_of_ae hXm.aemeasurable ?_
      filter_upwards [hae, hE.2.2.2.2] with ω ⟨hfr, hgen⟩ hp
      exact ⟨hgen, hfr.1, hp.1⟩
    rw [hchord_eq]
    refine ae_map_of_ae (PathMeasurable.aemeasurable_path hk.1 hordR) ?_
    filter_upwards [h24_2, h24_3, hst_reg] with a ⟨τ, hτ_c, hτ_sw, hτ_im⟩ h3 ⟨hgen, hW, hW0⟩
    rintro ⟨u, hu, y, hy, hru, hhalf⟩
    have hlife_pos : 0 < a.life :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hτ_sw.1)) hτ_sw.2.1
    have hL : 0 < Curve.clock (PathMeasurable.raw a) 1 :=
      N4_6PrefixGeom.clock_raw_pos_alive hgen hW hW0 hlife_pos
    have hη_τ : a.η τ = (x₁ : ℂ) := by
      have hre : (a.η τ).re = x₁ := by rw [← N2_4Swallow.landing_eq hτ_c]; exact h3
      exact Complex.ext hre hτ_im
    have hcl_cont : Continuous (StrongMarkov.cl a) := StrongMarkov.continuous_cl a
    have hcl_0 : StrongMarkov.cl a 0 = 0 := by simp [StrongMarkov.cl, StrongMarkov.phr]
    have hcl_top : Tendsto (StrongMarkov.cl a) atTop (𝓝 1) := StrongMarkov.tendsto_cl_atTop a hL
    obtain ⟨M, hM⟩ := (tendsto_order.1 hcl_top).1 u hu.2 |>.exists
    obtain ⟨t_u, _, hcl_tu⟩ := intermediate_value_Icc (zero_le M) hcl_cont.continuousOn
      ⟨hcl_0 ▸ hu.1.le, hM.le⟩
    have hη_tu : a.η t_u = (y : ℂ) := by
      have h1 := N4_6ClockAlive.run_cl_eq hgen hL t_u
      rw [hcl_tu, hru] at h1; exact OnePoint.coe_injective h1.symm
    have hη_cont : Continuous a.η := N2_5.continuous_eta_of_generated hgen
    let S_hit : Set ℝ≥0 := {t : ℝ≥0 | t ≤ t_u ∧ a.η t = (y : ℂ)}
    have hS_cl : IsClosed S_hit := isClosed_Iic.inter (isClosed_eq hη_cont continuous_const)
    set t_min := sInf S_hit
    have ht_min_mem : t_min ∈ S_hit := hS_cl.csInf_mem ⟨t_u, le_rfl, hη_tu⟩ (OrderBot.bddBelow _)
    have ht_min_pos : 0 < t_min := pos_iff_ne_zero.2 fun h0 => by
      have hη0 : a.η 0 = 0 := by simpa [hW0] using hgen.1.1
      rw [h0, hη0] at ht_min_mem; linarith [Complex.ofReal_injective ht_min_mem.2.symm]
    have hτ_le : τ ≤ t_u := by
      refine le_trans ?_ ht_min_mem.1
      by_contra hlt; push_neg at hlt
      have ht_min_life : (t_min : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hlt) hτ_sw.2.1
      have hexp : a.toDrive.exposed x₁ t_min := hτ_sw.2.2.2 t_min hlt
      have halive_x₁ := (N2_6.exposed_iff_alive a.toDrive hW (by rw [hW0]; exact hx₁) t_min).1 hexp
      have hfirst : ∀ r ∈ Ico (0 : ℝ) (t_min : ℝ), a.η r.toNNReal ≠ (y : ℂ) := fun r hr he => by
        have hr_lt : r.toNNReal < t_min := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr.1]; exact hr.2
        exact not_le.2 hr_lt (csInf_le (OrderBot.bddBelow _) ⟨hr_lt.le.trans ht_min_mem.1, he⟩)
      obtain ⟨T_big, W_gl, η_gl, hT_big, hW_gl, hW0_gl, hη_gl, hW_eq, hη_eq⟩ :=
        N4_6Zip.exists_global_prefix hgen hW hW0 ht_min_life
      have hrec := InteractingSLE.Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hW_gl hW0_gl
        ⟨hη_gl.1, hη_gl.2.1.mono Ico_subset_Ici_self, fun s hs _ => hη_gl.2.2 s hs⟩
        (NNReal.coe_pos.2 ht_min_pos) hT_big (hx₁.trans hy)
        (by rw [hη_eq ⟨t_min.coe_nonneg, hT_big.le⟩, Real.toNNReal_coe]; exact ht_min_mem.2)
        (fun r hr => by rw [hη_eq ⟨hr.1, hr.2.le.trans hT_big.le⟩]; exact hfirst r hr)
      have hcoll_x₁ := (hrec x₁).2 hy.le
      have halive_gl := InteractingSLE.MartChar.RealFlow.Alive.congr_drive
        (fun s hs => hW_eq ⟨hs.1, hs.2.trans hT_big.le⟩) halive_x₁
      have hlt_g := halive_gl.lt_gImg hW_gl ⟨t_min.coe_nonneg, le_rfl⟩
      rw [← InteractingSLE.MartChar.RealFlow.rightImg_eq_gImg hW_gl t_min.coe_nonneg halive_gl, hcoll_x₁] at hlt_g
      exact lt_irrefl _ hlt_g
    -- Since `τ ≤ t_u`, `0 < cl a τ ≤ cl a t_u = u`, and `a.path.run (cl a τ) = pt (x₁) ∉ half`,
    -- contradicting `hhalf` (if `cl a τ < u`) or `x₁ < y` (if `cl a τ = u`)!
    have hcl_τ_le : StrongMarkov.cl a τ ≤ u := hcl_tu ▸ StrongMarkov.mono_cl a hτ_le
    have hcl_τ_pos : 0 < StrongMarkov.cl a τ := by
      rcases eq_or_lt_of_le (StrongMarkov.cl_nonneg a τ) with h0 | hp
      · exfalso
        have h1 := N4_6ClockAlive.run_cl_eq hgen hL τ
        rw [← h0, hη_τ] at h1
        have h0' := N4_6ClockAlive.run_cl_eq hgen hL 0
        rw [hcl_0, show a.η 0 = 0 by simpa [hW0] using hgen.1.1] at h0'
        have : (x₁ : ℂ) = 0 := OnePoint.coe_injective (h1.symm.trans h0')
        have := congrArg Complex.re this; simp at this; linarith
      · exact hp
    rcases lt_or_eq_of_le hcl_τ_le with hlt | heq
    · have hH := hhalf (StrongMarkov.cl a τ) ⟨hcl_τ_pos, hlt⟩
      rw [N4_6ClockAlive.run_cl_eq hgen hL τ, hη_τ] at hH
      exact lt_irrefl (0 : ℝ) (by simpa [half] using hH)
    · have h1 := N4_6ClockAlive.run_cl_eq hgen hL τ
      rw [heq, hru, hη_τ] at h1
      have : (x₁ : ℂ) = (y : ℂ) := OnePoint.coe_injective h1.symm
      have := congrArg Complex.re this; simp at this; linarith
  -- Reflect via `N15_3.chordal_swap`:
  have hchord_swap : chordal k wL = (chordal k wR).map (N1_1.cmap N1_1.iso_mirror) := by
    rw [← hswap_eq]; exact N15_3.chordal_swap hk.1 hordR
  have hno_L : ∀ᵐ c ∂chordal k wL,
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y < -x₁,
        c.run u = realPt y ∧ (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    rw [hchord_swap]
    refine ae_map_of_ae (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable ?_
    filter_upwards [hno_R] with c hc
    rintro ⟨u, hu, y, hy, hru, hhalf⟩
    apply hc; refine ⟨u, hu, -y, by linarith, ?_, fun r hr => ?_⟩
    · rw [N1_3.run_cmap N1_1.iso_mirror c u] at hru
      have h1 := congrArg N1_1.iso_mirror.symm hru
      rw [Homeomorph.symm_apply_apply] at h1
      simpa [N1_1.iso_mirror, realPt] using h1
    · have hr' := hhalf r hr
      rw [N1_3.run_cmap N1_1.iso_mirror c r] at hr'
      simpa [N1_1.iso_mirror, half] using hr'
  have hpair_ae : ∀ᵐ p ∂paired k wL,
      let c := G₀ (restrictField N.middle.inside (restrictField C.obs p.2))
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y < -x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    have hc_ae : ∀ᵐ p ∂paired k wL,
        ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y < -x₁,
          p.1.run u = realPt y ∧ (∀ r ∈ Ioo (0 : ℝ) u, p.1.run r ∈ half) :=
      ae_of_ae_map measurable_fst.aemeasurable ((N4_5ZT.paired_fst hk.1 hordL).symm ▸ hno_L)
    filter_upwards [hc_ae, hG₀_wL.2] with p hp hG
    have hres_eq : restrictField N.middle.inside (restrictField C.obs p.2) = restrictField N.middle.inside p.2 :=
      N25_2.fld_ext fun φ => by
        rw [N4_7.restrictField_apply hN_obs, N4_7.restrictField_apply hC_obs_le,
          N4_7.restrictField_apply (hN_obs.trans hC_obs_le)]
        congr 1; ext z; simp [TestFunction.monoCLM_apply]
    dsimp only; rw [hres_eq, hG]
    rintro ⟨u, hu, y, hy, hru, _, hhalf⟩
    set τN := p.1.firstTime N.inner.edge.trace
    have hτN : τN ∈ unitInterval := N15_3G1Cut.firstTime_mem _ _
    have hτN_pos : 0 < τN := by
      refine lt_of_le_of_ne hτN.1 fun h0 => ?_
      have h1 := hhalf (u / 2) ⟨half_pos hu.1, half_lt_self hu.1⟩
      unfold Curve.through at h1 hru
      rw [N1_1.part_run _ hτN ⟨hu.1.le, hu.2.le⟩, ← h0, zero_mul] at hru
      rw [N1_1.part_run _ hτN ⟨(half_pos hu.1).le, (half_lt_self hu.1).le.trans hu.2.le⟩, ← h0, zero_mul] at h1
      rw [hru] at h1; exact lt_irrefl (0 : ℝ) (by simpa [realPt, half] using h1)
    have hτNu_lt1 : τN * u < 1 := by nlinarith [hτN.2, hu.2]
    apply hp
    refine ⟨τN * u, ⟨mul_pos hτN_pos hu.1, hτNu_lt1⟩, y, hy, ?_, fun r hr => ?_⟩
    · rw [← hru]; unfold Curve.through
      exact (N1_1.part_run _ hτN ⟨hu.1.le, hu.2.le⟩).symm
    · have hr' := hhalf (r / τN) ⟨div_pos hr.1 hτN_pos, (div_lt_iff₀ hτN_pos).2 (by linarith [hr.2])⟩
      unfold Curve.through at hr'
      rw [N1_1.part_run _ hτN ⟨(div_pos hr.1 hτN_pos).le, ((div_lt_iff₀ hτN_pos).2 (by linarith [hr.2])).le.trans hu.2.le⟩] at hr'
      simpa [mul_div_cancel₀ _ hτN_pos.ne'] using hr'
  have hfield_ae : ∀ᵐ H_obs ∂(wL.field k).map (restrictField C.obs),
      let c := G₀ (restrictField N.middle.inside H_obs)
      ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y < -x₁,
        c.run u = realPt y ∧
        (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
        (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    have hsnd : (paired k wL).map Prod.snd = wL.field k := N4_1.paired_snd' hk.1 hordL
    rw [← hsnd, Measure.map_map (N2_3R.measurable_restrictField hC_obs_le) measurable_snd]
    exact ae_map_of_ae ((N2_3R.measurable_restrictField hC_obs_le).comp measurable_snd).aemeasurable hpair_ae
  have hgff_ae := hcomp.1.ae_eq hfield_ae
  have hcoord_m : Measurable (coordField C.obs C.f C.a (chi k) : Fld V → Fld C.obs) :=
    N4_1.measurable_pullAdd (hfits.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl)
      (fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn C.outer.isOpen
        hfits.2.2.2.2.2.2.2.2.2.2.1 hfits.2.2.2.2.2.2.2.2.2.2.2.1 (hfits.2.2.2.2.2.2.1 hw))
      ((continuousOn_const.mul (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono hfits.2.2.2.2.2.2.1)).neg)
  exact ae_of_ae_map hcoord_m.aemeasurable hgff_ae

/-- **Opposite-Infinity Height Sum Identity (`Δ₊ + Δ₋ = -2π * chi k`)**. -/
theorem height_sum_opposite_infinity {k α₊ β₊ : ℝ} :
    let Δ₊ := (α₊ - β₊) * chi k
    let Δ₋ := -((α₊ + 2 * π) - β₊) * chi k
    Δ₊ + Δ₋ = -2 * π * chi k := by
  ring

/-- The Möbius inversion `M(w) = -1 / (w - m)` maps `H` conformally onto `H` with inverse
`M⁻¹(z) = m - 1 / z`, sending `x₀ < m < x₁` to `M(x₁) < 0 < M(x₀)`, and its derivative argument
`2 * (w - m).arg` tends to `2π` as `w → x₀` in `H` and to `0` as `w → x₁` in `H`! -/
theorem mobius_inversion_H_props {x₀ m x₁ : ℝ} (h₀ : x₀ < m) (h₁ : m < x₁) :
    let M : ℂ → ℂ := fun w => -1 / (w - (m : ℂ))
    let Minv : ℂ → ℂ := fun z => (m : ℂ) - 1 / z
    IsConformalBijection M H H ∧
    (∀ w ∈ H, Minv (M w) = w) ∧ (∀ z ∈ H, M (Minv z) = z) ∧
    (∀ w ∈ H, deriv M w = ((w - (m : ℂ)) ^ 2)⁻¹) ∧
    Lift H M (fun w => -2 * (w - (m : ℂ)).arg) ∧
    Tendsto (fun w : ℂ => 2 * (w - (m : ℂ)).arg) (𝓝[H] (x₀ : ℂ)) (𝓝 (2 * π)) ∧
    Tendsto (fun w : ℂ => 2 * (w - (m : ℂ)).arg) (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
  intro M Minv
  have hne_H : ∀ w ∈ H, w - (m : ℂ) ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw]
  have hne_z : ∀ z ∈ H, z ≠ 0 := fun z hz h0 => by rw [h0] at hz; exact lt_irrefl _ hz
  have hM_maps : MapsTo M H H := fun w hw => by
    change 0 < (-1 / (w - (m : ℂ))).im
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
    have him : (w - (m : ℂ)).im = w.im := by simp
    have hns : 0 < Complex.normSq (w - (m : ℂ)) := Complex.normSq_pos.2 (hne_H w hw)
    rw [him]; exact neg_pos.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hw) hns)
  have hMinv_maps : MapsTo Minv H H := fun z hz => by
    change 0 < ((m : ℂ) - 1 / z).im
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, one_div, Complex.inv_im]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 (hne_z z hz)
    exact neg_pos.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hz) hns)
  have hleft : ∀ w ∈ H, Minv (M w) = w := fun w hw => by
    have hne := hne_H w hw; dsimp only [M, Minv]; field_simp [hne]; ring
  have hright : ∀ z ∈ H, M (Minv z) = z := fun z hz => by
    have hne := hne_z z hz; dsimp only [M, Minv]; field_simp [hne]; ring
  have hM_deriv : ∀ w ∈ H, HasDerivAt M ((w - (m : ℂ)) ^ 2)⁻¹ w := fun w hw => by
    have h1 : HasDerivAt (fun q : ℂ => q - (m : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
    have h2 := (h1.inv (hne_H w hw)).neg
    convert h2 using 1
    · funext q; simp [M, neg_div, one_div]
    · ring
  have hM_diff : DifferentiableOn ℂ M H := fun w hw => (hM_deriv w hw).differentiableAt.differentiableWithinAt
  have hM_bij : BijOn M H H :=
    ⟨hM_maps, fun w₁ hw₁ w₂ hw₂ h => by rw [← hleft w₁ hw₁, ← hleft w₂ hw₂, h],
     fun z hz => ⟨Minv z, hMinv_maps hz, hright z hz⟩⟩
  have hLift : Lift H M (fun w => -2 * (w - (m : ℂ)).arg) := by
    refine ⟨?_, fun w hw => ⟨?_, ?_⟩⟩
    · refine continuousOn_const.mul ?_
      intro w hw
      have harg_c : ContinuousAt Complex.arg (w - (m : ℂ)) :=
        Complex.continuousAt_arg (Or.inr (by simpa using (show (0 : ℝ) < w.im from hw).ne'))
      exact (harg_c.comp (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
    · rw [(hM_deriv w hw).deriv]; exact inv_ne_zero (pow_ne_zero 2 (hne_H w hw))
    · rw [(hM_deriv w hw).deriv, norm_inv, norm_pow]
      set u := w - (m : ℂ)
      have hu_pol : u = (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I u).symm
      have hu_sq : u ^ 2 = ((‖u‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * u.arg : ℂ) * Complex.I) := by
        calc u ^ 2 = u * u := sq u
          _ = ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) * ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) := by
                conv_lhs => rw [hu_pol]
          _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * u.arg : ℂ) * Complex.I) := by
                push_cast; rw [← Complex.exp_add]; ring_nf
      rw [hu_sq, mul_inv, ← Complex.exp_neg]
      unfold cis; push_cast; congr 1
      · rw [Complex.ofReal_inv, Complex.ofReal_pow]
      · congr 1; ring
  have hlim_x₁ : Tendsto (fun w : ℂ => 2 * (w - (m : ℂ)).arg) (𝓝[H] (x₁ : ℂ)) (𝓝 0) := by
    have hpos : (0 : ℝ) < x₁ - m := sub_pos.2 h₁
    have harg_c : ContinuousAt Complex.arg ((x₁ : ℂ) - (m : ℂ)) :=
      Complex.continuousAt_arg (Or.inl (by simpa using hpos))
    have hval : ((x₁ : ℂ) - (m : ℂ)).arg = 0 := by
      rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg hpos.le]
    have h1 := ((continuous_const.mul (harg_c.comp (continuous_id.sub continuous_const).continuousAt)).tendsto.mono_left
      nhdsWithin_le_nhds)
    simpa [hval] using h1
  have hlim_x₀ : Tendsto (fun w : ℂ => 2 * (w - (m : ℂ)).arg) (𝓝[H] (x₀ : ℂ)) (𝓝 (2 * π)) := by
    have hneg : x₀ - m < 0 := sub_neg.2 h₀
    have harg_t : Tendsto (fun w : ℂ => (w - (m : ℂ)).arg) (𝓝[H] (x₀ : ℂ)) (𝓝 π) := by
      have hev : ∀ᶠ w in 𝓝[H] (x₀ : ℂ), (w - (m : ℂ)).arg = Real.arccos ((w - (m : ℂ)).re / ‖w - (m : ℂ)‖) := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have him : 0 ≤ (w - (m : ℂ)).im := by simpa using (show (0 : ℝ) < w.im from hw).le
        exact Complex.arg_eq_arccos_of_im_nonneg him
      have hne0 : (x₀ : ℂ) - (m : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 hneg.ne
      have hcont_r : ContinuousAt (fun w : ℂ => Real.arccos ((w - (m : ℂ)).re / ‖w - (m : ℂ)‖)) (x₀ : ℂ) :=
        Real.continuous_arccos.continuousAt.comp
          ((Complex.continuous_re.continuousAt.comp (continuous_id.sub continuous_const).continuousAt).div
            (continuous_norm.continuousAt.comp (continuous_id.sub continuous_const).continuousAt)
            (norm_ne_zero_iff.2 hne0))
      have hval : Real.arccos (((x₀ : ℂ) - (m : ℂ)).re / ‖(x₀ : ℂ) - (m : ℂ)‖) = π := by
        rw [← Complex.ofReal_sub, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg hneg, div_neg, div_self hneg.ne, Real.arccos_neg_one]
      exact (hcont_r.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by simpa [hval] using h).congr'
        (hev.mono fun _ h => h.symm)
    simpa using (tendsto_const_nhds.mul harg_t)
  exact ⟨⟨hM_diff, hM_bij⟩, hleft, hright, fun w hw => (hM_deriv w hw).deriv, hLift, hlim_x₀, hlim_x₁⟩

/-- Basic algebra of `oddAcross`: linear combinations and real-symmetric analytic pullbacks preserve `oddAcross`! -/
theorem oddAcross_sub {r : ℝ} {g₁ g₂ : ℂ → ℝ} (h₁ : oddAcross r g₁) (h₂ : oddAcross r g₂) :
    oddAcross r (fun z => g₁ z - g₂ z) := by
  obtain ⟨u₁, hh₁, he₁, hs₁⟩ := h₁
  obtain ⟨u₂, hh₂, he₂, hs₂⟩ := h₂
  exact ⟨fun z => u₁ z - u₂ z, fun z hz => (hh₁ z hz).sub (hh₂ z hz),
    fun z hz => by dsimp; rw [he₁ hz, he₂ hz],
    fun z hz => by dsimp; rw [hs₁ z hz, hs₂ z hz]; ring⟩

theorem oddAcross_add {r : ℝ} {g₁ g₂ : ℂ → ℝ} (h₁ : oddAcross r g₁) (h₂ : oddAcross r g₂) :
    oddAcross r (fun z => g₁ z + g₂ z) := by
  obtain ⟨u₁, hh₁, he₁, hs₁⟩ := h₁
  obtain ⟨u₂, hh₂, he₂, hs₂⟩ := h₂
  exact ⟨fun z => u₁ z + u₂ z, fun z hz => (hh₁ z hz).add (hh₂ z hz),
    fun z hz => by dsimp; rw [he₁ hz, he₂ hz],
    fun z hz => by dsimp; rw [hs₁ z hz, hs₂ z hz]; ring⟩

theorem oddAcross_comp_realSymm {r δ : ℝ} {g : ℂ → ℝ} {φ : ℂ → ℂ}
    (hg : oddAcross r g) (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 δ))
    (hφ_maps : MapsTo φ (Metric.ball 0 δ) (Metric.ball 0 r))
    (hφ_H : MapsTo φ (halfDisk δ) (halfDisk r))
    (hφ_sym : ∀ w ∈ Metric.ball (0 : ℂ) δ, φ (star w) = star (φ w)) :
    oddAcross δ (g ∘ φ) := by
  obtain ⟨u, hh, he, hs⟩ := hg
  refine ⟨u ∘ φ, fun w hw => (hh (φ w) (hφ_maps hw)).comp_analyticAt (hφ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hw)),
    fun w hw => he (hφ_H hw), fun w hw => ?_⟩
  simp only [Function.comp, hφ_sym w hw, hs (φ w) (hφ_maps hw)]

theorem oddAcross_bounded_half {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} (hg : oddAcross r g) :
    ∃ M > 0, ∀ z ∈ halfDisk (r / 2), |g z| ≤ M := by
  obtain ⟨u, hh, he, _⟩ := hg
  have hc : ContinuousOn u (Metric.closedBall 0 (r / 2)) :=
    fun z hz => (hh z (Metric.closedBall_subset_ball (half_lt_self hr) hz)).1.continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hmax⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (half_pos hr).le⟩ (continuous_abs.comp_continuousOn hc)
  refine ⟨|u z₀| + 1, by positivity, fun z hz => ?_⟩
  rw [← he ⟨hz.1, Metric.ball_subset_ball (half_lt_self hr).le hz.2⟩]
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) (r / 2) := Metric.ball_subset_closedBall hz.2
  exact (hmax hz_cl).trans (by linarith)

/-! ## Section 2: 1-Cut & 2-Cut Conditional Mean Bank Limits (`b.U = ⊤` & `b.U ≠ ⊤`) -/

/-- Any word mean `w.mean k` is harmonic on `H` (direct from `InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt`). -/
theorem harmonic_mean_word (w : Word) (k : ℝ) : Harmonic H (w.mean k) := by
  have h1 : InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR w.xL w.xR)
      (InteractingSLE.forceJumpSet w.xL w.xR) (w.mean k) :=
    Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (w.heights k) w.marks)
      ⟨_, InteractingSLE.Impl.isBoundedHarmonicExtension_forceExt k
        (InteractingSLE.Ito.weightWord w.ρL w.ρR) w.xL w.xR⟩
  exact h1.1

/-- `c ↦ value c.finish` is Borel measurable on `Curve`. -/
theorem measurable_value_finish : Measurable (fun c : Curve => value c.finish) := by
  have hfin : Measurable (fun c : Curve => c.finish) := by
    have heq : (fun c : Curve => c.finish) = fun c => Curve.rep c ⟨1, by norm_num⟩ := funext fun c => by
      simp [Curve.finish, Curve.run]
    rw [heq]
    exact (ContinuousMap.continuous_eval_const (⟨1, by norm_num⟩ : unitInterval)).measurable.comp
      CurveRepMeasurable.measurable_rep
  have hval : Measurable (value : Sph → ℂ) := by
    refine measurable_of_isOpen fun U hU => ?_
    have heq : value ⁻¹' U = (pt '' U) ∪ (if (0 : ℂ) ∈ U then {pole} else ∅) := by
      ext p; cases p with
      | infty => by_cases h0 : (0 : ℂ) ∈ U <;> simp [value, pole, h0]
      | coe z => simp [value, pt]
    rw [heq]
    refine ((OnePoint.isOpenEmbedding_coe.isOpenMap U hU).measurableSet).union ?_
    split_ifs
    · exact measurableSet_singleton pole
    · exact MeasurableSet.empty
  exact hval.comp hfin

/-- `a.earlier q` is connected whenever `a` comes from a `RayLogRegular` ray up to `q ≤ endTime m`. -/
theorem isConnected_earlier_of_reg {U : Window} {z : ℂ} {γ : Ray} {a : Passage}
    (hreg : RayLogRegular (around U z) γ) (ha : ∀ t ≤ Ray.endTime (around U z) γ m, a.pos t = (γ m).η t + z)
    (hI : Iic q ⊆ a.I) (hq : q ≤ Ray.endTime (around U z) γ m) :
    IsConnected (a.earlier q) := by
  have hcont : ContinuousOn a.pos (Iic q) := by
    have h1 : ContinuousOn (fun t => (γ m).η t + z) (Iic q) :=
      ((hreg.2.2.1 m).2.2.1.mono (Iic_subset_Iic.2 hq)).add continuousOn_const
    exact h1.congr fun t ht => ha t (ht.trans hq)
  have heq : a.pos '' (a.I ∩ Iic q) = a.pos '' Iic q := by
    rw [inter_eq_right.2 hI]
  unfold Passage.earlier
  rw [heq]
  exact (isConnected_Iic.image _ hcont).closure

/-- Mean-value property of `N25_5BankProbe.meanTest (V := ⊤)` on ANY harmonic function on an open `O`
containing `closedBall x δ`. -/
theorem integral_meanTest_top {O : Window} {g : ℂ → ℝ} (hg : Harmonic (points O) g)
    (x : ℂ) {δ : ℝ} (hδ : 0 < δ) (hB : Metric.closedBall x δ ⊆ points O) :
    (∫ z, g z * N25_5BankProbe.meanTest (V := ⊤) x hδ (fun _ _ => trivial) z) = g x := by
  have heq : (N25_5BankProbe.meanTest (V := ⊤) x hδ (fun _ _ => trivial) : ℂ → ℝ) =
      (N25_5BankProbe.meanTest (V := O) x hδ hB : ℂ → ℝ) := funext fun z => rfl
  rw [heq]
  exact N25_5BankProbe.integral_meanTest hg x hδ hB

/-- If every `G₁`-measurable set is `Known P G₂`, then every `(G₁ ⊔ G₂)`-measurable set is also
`Known P G₂`, and `condExp (G₁ ⊔ G₂) P f =ᵐ[P] condExp G₂ P f` for every integrable `f`! -/
theorem known_sup_of_known {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (hkn : ∀ S, MeasurableSet[G₁] S → Known P G₂ S) :
    ∀ S, MeasurableSet[G₁ ⊔ G₂] S → Known P G₂ S := by
  let C : Set (Set Ω) := {S | ∃ A B, MeasurableSet[G₁] A ∧ MeasurableSet[G₂] B ∧ S = A ∩ B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext x; simp [and_assoc, and_left_comm]⟩
  have hgen : G₁ ⊔ G₂ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, MeasurableSet.univ, (inter_univ A).symm⟩
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom ⟨univ, B, MeasurableSet.univ, hB, (univ_inter B).symm⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      exact (le_sup_left _ hA).inter (le_sup_right _ hB)
  intro S hS
  induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
  | basic S hSC =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hSC
    obtain ⟨A', hA', hAA'⟩ := hkn A hA
    refine ⟨A' ∩ B, hA'.inter hB, ?_⟩
    filter_upwards [hAA'] with x hx
    change (x ∈ A ∧ x ∈ B) = (x ∈ A' ∧ x ∈ B)
    have hx' : (x ∈ A) ↔ (x ∈ A') := eq_iff_iff.1 hx
    exact propext (and_congr_left fun _ => hx')
  | compl S _ ih =>
    obtain ⟨T, hT, hST⟩ := ih
    refine ⟨Tᶜ, hT.compl, ?_⟩
    filter_upwards [hST] with x hx
    change (x ∉ S) = (x ∉ T)
    exact propext (not_congr (eq_iff_iff.1 hx))
  | iUnion f _ _ ih =>
    choose T hT hTf using ih
    refine ⟨⋃ n, T n, MeasurableSet.iUnion hT, ?_⟩
    filter_upwards [ae_all_iff.2 hTf] with x hx
    change (∃ n, x ∈ f n) = (∃ n, x ∈ T n)
    exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))

theorem condExp_sup_eq_of_known {Ω E : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G₁ G₂ : MeasurableSpace Ω} (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ)
    (hkn : ∀ S, MeasurableSet[G₁] S → Known P G₂ S) {f : Ω → E} (hf : Integrable f P) :
    condExp (G₁ ⊔ G₂) P f =ᵐ[P] condExp G₂ P f := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hG₁ hG₂) hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    (stronglyMeasurable_condExp.mono le_sup_right).aestronglyMeasurable).symm
  obtain ⟨T, hT, hST⟩ := known_sup_of_known hG₁ hG₂ hkn S hS
  have hST_eq : (S : Set Ω) =ᵐ[P] T := hST
  rw [setIntegral_congr_set hST_eq, setIntegral_congr_set hST_eq, setIntegral_condExp hG₂ hf hT]

/-- Lifting `SplitMean b P G₂ h A M` to `G₁ ⊔ G₂` whenever every `G₁`-measurable set is `Known P G₂`! -/
theorem splitMean_sup_of_known {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Background} {G₁ G₂ : MeasurableSpace Ω}
    (hG₁ : G₁ ≤ mΩ) (hG₂ : G₂ ≤ mΩ) (hkn : ∀ S, MeasurableSet[G₁] S → Known P G₂ S)
    {h M : Ω → Fld b.U} {A : Ω → Window} (hSM : SplitMean b P G₂ h A M) :
    SplitMean b P (G₁ ⊔ G₂) h A M := by
  refine ⟨hSM.1.mono le_sup_right, hSM.2.1, hSM.2.2.1.mono le_sup_right, hSM.2.2.2.1,
    hSM.2.2.2.2.1, hSM.2.2.2.2.2.1.mono le_sup_right, fun φ => ?_⟩
  have hY : AEMeasurable (fun x => h x - M x) P := N25_5BankResidual.residual_aemeasurable hSM.2.2.2.2
  have hint : Integrable (fun x => cis ((h x - M x) φ)) P :=
    Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
      ((measurable_distOn_apply φ).comp_aemeasurable hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I])
  exact (condExp_sup_eq_of_known hG₁ hG₂ hkn hint).trans (hSM.2.2.2.2.2.2 φ)

/-- Applying `h25_1 : N25_1Hyp` to `cappedOneCut` yields `GermMean` on the FULL probability
measure `P` (since `cappedOneCut` is everywhere positive). -/
theorem cappedOneCut_germMean {Ω : Type} [MeasurableSpace Ω]
    {b : Background} {k : ℝ} {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ)
    (h22 : N25_1.N22_1Hyp) (h25_1 : N25_1Hyp)
    (i : Fin 2) (m : ℕ) (q : ℝ) :
    let s := fun x => cappedOneCut b.U z i m q (γ x)
    let Z := fun x => Schedule.record b.U z (γ x) (s x) .all
    let A := fun x => Schedule.outside b.U z (γ x) (s x)
    AEMeasurable Z P ∧ Recovers P Z A ∧ ∃ M, GermMean b P h Z A M := by
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun j => (hf.2.2.2.2.1 j).2.1
  obtain ⟨hcont, hcons, _⟩ := N25_1.ordinaryFamily_ray_regularity hf h22
  have had := cappedOneCut_adapted i m q hγ hcont hcons
  have hSK := h25_1 b k P 2 1 z θ h γ (fun x => cappedOneCut b.U z i m q (γ x)) hf had .all
  have hpos : {x : Ω | Schedule.positive (cappedOneCut b.U z i m q (γ x))} = univ := by
    ext x; simp [cappedOneCut_positive]
  have hP₁ : P.restrict {x : Ω | Schedule.positive (cappedOneCut b.U z i m q (γ x))} = P := by
    rw [hpos, Measure.restrict_univ]
  rcases hSK with ⟨hZm, hRec, ⟨M, hGM⟩, _, _⟩
  rw [hP₁] at hGM
  exact ⟨hZm, hRec, M, hGM⟩

/-- Conditioning a `SplitMean b P G h A M` on a `G`-measurable event `E` with `P E ≠ 0` preserves
`SplitMean` under `P[|E]` (since `S ∩ E ∈ G` for every `S ∈ G`!). -/
theorem splitMean_cond_of_measurableSet {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Background}
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {h M : Ω → Fld b.U} {A : Ω → Window}
    (hm : SplitMean b P G h A M) {E : Set Ω} (hE : MeasurableSet[G] E) (hPE : P E ≠ 0) :
    SplitMean b (P[|E]) G h A M := by
  have hE_m : MeasurableSet E := hG E hE
  haveI : IsProbabilityMeasure (P[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hPE
  have hac : P[|E] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hKnown_cond : ∀ S, Known P G S → Known (P[|E]) G S := fun S ⟨T, hTm, hae⟩ =>
    ⟨T, hTm, hac.ae_eq hae⟩
  have hRec_cond : ∀ {X : Type} [MeasurableSpace X] {f : Ω → X}, Recorded P G f → Recorded (P[|E]) G f :=
    fun hR => ⟨hR.1.mono_ac hac, fun B hBm => hKnown_cond _ (hR.2 B hBm)⟩
  refine ⟨hRec_cond hm.1, hm.2.1.mono_ac hac, hRec_cond hm.2.2.1, hac.ae_le hm.2.2.2.1,
    hm.2.2.2.2.1.mono_ac hac, fun B hBm => hKnown_cond _ (hm.2.2.2.2.2.1 B hBm), fun φ => ?_⟩
  have hce := hm.2.2.2.2.2.2 φ
  have hf_int : Integrable (fun ω => cis ((h ω - M ω) φ)) P :=
    Integrable.of_bound
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        ((N25_5BankResidual.residual_aemeasurable hm.2.2.2.2).eval φ)).mul continuous_const)).aestronglyMeasurable
        |> fun _ =>
          ((Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (N25_2.measurable_eval φ)).mul measurable_const)).comp_aemeasurable
            (N25_5BankResidual.residual_aemeasurable hm.2.2.2.2)).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω => by simp [cis, Complex.norm_exp_ofReal_mul_I])
  have hf_int_Q : Integrable (fun ω => cis ((h ω - M ω) φ)) (P[|E]) :=
    Integrable.of_bound (hf_int.1.mono_ac hac) 1
      (Eventually.of_forall fun ω => by simp [cis, Complex.norm_exp_ofReal_mul_I])
  have hg_aem : AEStronglyMeasurable[G] (fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ)) (P[|E]) :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono_ac hac |>.congr (hac.ae_eq hce)
  have hg_int_Q : Integrable (fun ω => charGaussian 0 (greenCov (points (A ω)) φ φ)) (P[|E]) :=
    Integrable.of_bound (hg_aem.mono hG) 1 (Eventually.of_forall fun ω => by
      simp [charGaussian, Complex.norm_exp_ofReal_mul_I, Real.exp_le_one_iff,
        LQGMetric.zeroGFFTestCov_self_nonneg])
  have hset_Q : ∀ S, MeasurableSet[G] S → (P[|E]) S < ⊤ →
      ∫ ω in S, charGaussian 0 (greenCov (points (A ω)) φ φ) ∂(P[|E]) =
        ∫ ω in S, cis ((h ω - M ω) φ) ∂(P[|E]) := fun S hS _ => by
    have hS_m : MeasurableSet S := hG S hS
    have hrest : (P[|E]).restrict S = (P E)⁻¹ • P.restrict (S ∩ E) := by
      rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hS_m]
    rw [hrest, integral_smul_measure, integral_smul_measure]
    congr 1
    have hSE : MeasurableSet[G] (S ∩ E) := hS.inter hE
    rw [← setIntegral_congr_ae (hG _ hSE) (hce.mono fun ω hω _ => hω.symm)]
    exact setIntegral_condExp hG hf_int hSE
  exact (ae_eq_condExp_of_forall_setIntegral_eq hG hf_int_Q
    (fun S _ _ => hg_int_Q.integrableOn) hset_Q hg_aem).symm

/-- Conditional version of `twoCut_oddAcross_bank`: requires `bankChart` ONLY on a `G₁`-measurable
event `E_bc`! -/
theorem twoCut_oddAcross_bank_on {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Background}
    {G₁ G : MeasurableSpace Ω} (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}
    {E_bc : Set Ω} (hE_bc : MeasurableSet[G₁] E_bc)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) (hf : ∀ᵐ x ∂P, x ∈ E_bc → bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, x ∈ E_bc → MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) := by
  by_cases hPE : P E_bc = 0
  · filter_upwards [ae_iff.2 (by simpa [compl_compl] using hPE)] with x hx hxE
    exact (hx hxE).elim
  · have hE_m : MeasurableSet E_bc := (hg.trans ha) E_bc hE_bc
    haveI : IsProbabilityMeasure (P[|E_bc]) := ProbabilityTheory.cond_isProbabilityMeasure hPE
    have hac : P[|E_bc] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
    have hmem_Q : ∀ᵐ x ∂(P[|E_bc]), x ∈ E_bc := by
      rw [ae_iff, ProbabilityTheory.cond_apply hE_m, inter_compl_self, measure_empty, mul_zero]
    have hrec_Q : Recorded (P[|E_bc]) G₁ f :=
      ⟨hc.1.mono_ac hac, fun S hSm => let ⟨T, hTm, hae⟩ := hc.2 S hSm; ⟨T, hTm, hac.ae_eq hae⟩⟩
    have hres_Q := twoCut_oddAcross_bank hg ha (hac.ae_le hs)
      (splitMean_cond_of_measurableSet (hg.trans ha) hm₁ hE_bc hPE)
      (splitMean_cond_of_measurableSet ha hm (hg E_bc hE_bc) hPE)
      hrec_Q (by filter_upwards [hac.ae_le hf, hmem_Q] with x hx hxE; exact hx hxE)
    rw [ae_iff] at hres_Q ⊢
    rw [ProbabilityTheory.cond_apply hE_m] at hres_Q
    have hinv_ne : (P E_bc)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top P E_bc)
    have hzero : P (E_bc ∩ {x | ¬ (MapsTo (f x) (halfDisk r) (points (B x)) →
        ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x))}) = 0 :=
      (mul_eq_zero.1 hres_Q).resolve_left hinv_ne
    have hset_eq : {x | ¬ (x ∈ E_bc → MapsTo (f x) (halfDisk r) (points (B x)) →
        ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x))} =
        E_bc ∩ {x | ¬ (MapsTo (f x) (halfDisk r) (points (B x)) →
        ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x))} := by
      ext x; simp [not_imp]
    rwa [hset_eq]

/-- **Universal 2-cut bank comparison (`oddAcross` along any `G_i`-recorded `bankChart` `f_1cut` on `E_bc`)**:
For fixed `i : Fin 2`, `m₀ m₁ : ℕ`, `q₀ q₁ : ℚ`, let `M₂` be the 2-cut conditional mean
(`cappedTwoCut_germMean`), `M_i` be the 1-cut conditional mean (`cappedOneCut_germMean`),
and let `f_1cut : Ω → ℂ → ℂ` be ANY `G_i`-recorded chart (`Recorded P G_i f_1cut`) which is
a.s. a `bankChart (points (A_i x)) ρ_b (f_1cut x)` on a `G_i`-measurable event `E_bc`.
Then for `P`-a.e. `x ∈ E_bc`, whenever `q_i < Ray.endTime (around b.U (z i)) (γ x i) m_i` and
`MapsTo (f_1cut x) (halfDisk ρ_b) (points (A₂ x))` and `closure (f_1cut x '' halfDisk ρ_b) ⊆ points b.U`:
there exists `n_glob : ℤ` and `ρ' ∈ Ioc 0 ρ_b` such that
  `u ↦ hvalue (M₂ x) (f_1cut x u) + θ i * chi k - (γ x i m_i).extMean (.flow k 0 0) q_i (f_1cut x u - z i) - n_glob * period k`
is **`oddAcross ρ'`**!
Works uniformly for BOTH `b.U = ⊤` (`PlanePrescription` + resonant cosine-1 pinning!) and
`b.U ≠ ⊤` (`h22` `ExitPrescription` + `IGBlueprint.n25_5` + `N27_3BankHeights.oddAcross_grounded_sub_mean`)! -/
theorem ae_twoCut_bank_oddAcross_of_1cut_chart {Ω : Type} [mΩ : MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k) (h22 : N25_1.N22_1Hyp) (h25_1 : N25_1Hyp)
    {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ)
    (i : Fin 2) (m₀ m₁ : ℕ) (q₀ q₁ : ℚ)
    {M₂ : Ω → Fld b.U}
    (hGM₂ : GermMean b P h
      (fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all)
      (fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))) M₂)
    (m_i := Fin.cases m₀ (fun _ => m₁) i) (q_i := Fin.cases q₀ (fun _ => q₁) i)
    {M_i : Ω → Fld b.U}
    (hGM_i : GermMean b P h
      (fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)) .all)
      (fun x => Schedule.outside b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))) M_i)
    {f_1cut : Ω → ℂ → ℂ} {ρ_b : ℝ} (hρ_b : 0 < ρ_b)
    (hf_rec : Recorded P (readSigma P (fun x => Schedule.record b.U z (γ x)
      (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)) .all)) f_1cut)
    {E_bc : Set Ω} (hE_bc : MeasurableSet[readSigma P (fun x => Schedule.record b.U z (γ x)
      (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)) .all)] E_bc)
    (hf_bc : ∀ᵐ x ∂P, x ∈ E_bc → bankChart (points (Schedule.outside b.U z (γ x)
      (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)))) ρ_b (f_1cut x)) :
    ∀ᵐ x ∂P, x ∈ E_bc →
      let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
      (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
      MapsTo (f_1cut x) (halfDisk ρ_b) (points A₂) →
      MapsTo (fun u => f_1cut x u - z i) (halfDisk ρ_b) ((γ x i m_i).exterior (q_i : ℝ)) →
      Bornology.IsBounded (f_1cut x '' halfDisk ρ_b) →
      closure (f_1cut x '' halfDisk ρ_b) ⊆ points b.U →
      ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ_b ∧
        oddAcross ρ' (fun u =>
          hvalue (M₂ x) (f_1cut x u) + θ i * chi k -
            (γ x i m_i).extMean (.flow k 0 0) (q_i : ℝ) (f_1cut x u - z i)) ∧
        oddAcross ρ' (fun u =>
          hvalue (M_i x) (f_1cut x u) + θ i * chi k -
            (γ x i m_i).extMean (.flow k 0 0) (q_i : ℝ) (f_1cut x u - z i)) := by
  haveI : IsProbabilityMeasure P := hf.2.2.1
  let p : Seed := .flow k 0 0
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  have hpr_eq : p.r = period k := (flow_seed_params hk).2.1
  have hper_pos : 0 < period k := by unfold period; exact mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos_of_flowing hk)
  let Z_i := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)) .all
  let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all
  let A_i := fun x => Schedule.outside b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))
  let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
  let G_i := readSigma P Z_i
  let G₂ := readSigma P Z₂
  have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
  have hGi_le : G_i ≤ mΩ := readSigma_le P Z_i
  obtain ⟨hcont_all, hcons_all, _⟩ := N25_1.ordinaryFamily_ray_regularity hf h22
  -- Show every `S ∈ G_i` is `Known P G₂ S` by expressing `Z_i x` as a Borel measurable function of `Z₂ x`
  -- on the `P`-a.s. `planeCont` event!
  have hGi_known_G₂ : ∀ S, MeasurableSet[G_i] S → Known P G₂ S := by
    let dflt : Fin 2 × RayCut × Bool × Ray := (i, .cut 0, true, default)
    have hopt_m : Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD dflt) := by
      intro s hs
      have heq : (fun o : Option _ => o.getD dflt) ⁻¹' s =
          (if dflt ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
        ext o; cases o <;> simp
      rw [heq]
      refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
      split_ifs
      · exact N25_1.measurableSet_option_none
      · exact MeasurableSet.empty
    let entry_of : Reports 2 → Fin 2 × RayCut × Bool × Ray := fun L => (L[i.val]?).getD dflt
    have hentry_m : Measurable entry_of := hopt_m.comp (N25_1.measurable_list_getElem? i.val)
    let cut_of : Reports 2 → RayCut := fun L => (entry_of L).2.1
    have hcut_m : Measurable cut_of := (measurable_fst.comp measurable_snd).comp hentry_m
    let ray_of : Reports 2 → Ray := fun L => (entry_of L).2.2.2
    have hray_m : Measurable ray_of := (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hentry_m
    let t_base_of : Reports 2 → ℝ := fun L =>
      min (N25_1.cutTimeOrZero (cut_of L))
        ((N20_0.planeContinuous (ray_of L 0)).exitTime (exhauster (around b.U (z i)) 0))
    have ht_base_m : Measurable t_base_of :=
      (N25_1.measurable_cutTimeOrZero.comp hcut_m).min
        ((N22_1.measurable_exitTime_version (exhauster (around b.U (z i)) 0)).comp
          ((measurable_pi_apply 0).comp hray_m))
    let shift_of : Reports 2 → ℤ := fun L =>
      if b.U = ⊤ then -(N20_0.planeContinuous (ray_of L 0)).index (t_base_of L) else 0
    have hshift_m : Measurable shift_of := by
      dsimp only [shift_of]; split_ifs
      · have h0_m : Measurable (fun L => N20_0.planeContinuous (ray_of L 0)) :=
          N20_0.measurable_planeContinuous.comp ((measurable_pi_apply 0).comp hray_m)
        have hU_m := (N20_0.measurable_planeEval h0_m (fun _ => N20_0.planeContinuous_cont _) ht_base_m).1
        have hidx_eq : (fun L => (N20_0.planeContinuous (ray_of L 0)).index (t_base_of L)) =
            fun L => N22_1.turnIndex ((N20_0.planeContinuous (ray_of L 0)).U (t_base_of L)) :=
          funext fun L => N22_1.turnIndex_eq _ _
        rw [hidx_eq]
        exact (N22_1.measurable_turnIndex.comp hU_m).neg
      · exact measurable_const
    let proj_i : Reports 2 → Reports 2 := fun L =>
      List.ofFn fun _ : Fin 1 =>
        (i, cut_of L, true, Ray.addIndex (fun r => N20_0.planeContinuous (ray_of L r)) (shift_of L))
    have hproj_m : Measurable proj_i :=
      N25_1.measurable_list_ofFn fun _ =>
        measurable_const.prodMk (hcut_m.prodMk (measurable_const.prodMk
          (N25_1.measurable_ray_addIndex_cont hray_m hshift_m)))
    have hproj_ae : ∀ᵐ x ∂P, proj_i (Z₂ x) = Z_i x := by
      filter_upwards [hcont_all] with x hcx
      have hpc_ray : ∀ r, N20_0.planeContinuous (ray_of (Z₂ x) r) = ray_of (Z₂ x) r := fun r => by
        have hmem : ray_of (Z₂ x) r ∈ N20_0.planeCont := by
          have hcr := (hcx i r).1
          have hlift := N22_1.liftRay_cont ⟨⟨hcr.1.1.comp (continuous_const.min continuous_id),
            hcr.1.2.comp (continuous_const.min continuous_id)⟩,
            hcr.2.comp (continuous_const.min continuous_id)⟩
            (-(Request.origin b.U z (γ x) (List.ofFn (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)))))
          fin_cases i <;> simpa [ray_of, entry_of, Z₂, Schedule.record, Request.report,
            cappedTwoCut, RayCut.sample, Ray.addIndex, PlaneRay.addIndex, List.ofFn_succ] using hlift
        simp [N20_0.planeContinuous, hmem]
      -- Both sides are 1-element lists `[(i, .cut t_i, true, v_i)]` with identical ray shift!
      have heq_cut : cut_of (Z₂ x) = .cut (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i)) := by
        fin_cases i <;> simp [cut_of, entry_of, Z₂, Schedule.record, Request.report,
          cappedTwoCut, m_i, q_i, List.ofFn_succ]
      change [(i, cut_of (Z₂ x), true, Ray.addIndex (fun r => N20_0.planeContinuous (ray_of (Z₂ x) r)) (shift_of (Z₂ x)))] = _
      simp only [Z_i, Schedule.record, Request.report, cappedOneCut, Request.shows,
        List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, reduceCtorEq, ↓reduceIte,
        heq_cut, hpc_ray]
      congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      funext r
      -- Shifting by `-origin₂` then adding `-index(shifted)` equals shifting by `-origin₁`!
      by_cases hUtop : b.U = ⊤
      · have h0_eq : ray_of (Z₂ x) r = ((γ x i r).absolute (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).addIndex
            (-(Request.origin b.U z (γ x) (List.ofFn (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))))) := by
          fin_cases i <;> simp [ray_of, entry_of, Z₂, Schedule.record, Request.report,
            cappedTwoCut, RayCut.sample, Ray.addIndex, m_i, q_i, List.ofFn_succ]
        have hsh_eq : shift_of (Z₂ x) = -(ray_of (Z₂ x) 0).index (t_base_of (Z₂ x)) := by
          simp [shift_of, hUtop, hpc_ray 0]
        have htb_eq : t_base_of (Z₂ x) = (RayCut.cut (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).baseTime
            (around b.U (z i)) (γ x i) := by
          simp only [t_base_of, heq_cut, N25_1.cutTimeOrZero, hpc_ray 0, RayCut.baseTime, Ray.endTime]
          congr 1
          have h0_0 := h0_eq (r := 0)
          -- `exitTime` depends only on `η`, which is unchanged by `addIndex` and `absolute` up to `t_cut`:
          have hη_same : ∀ u, (ray_of (Z₂ x) 0).η u = (γ x i 0).η (min (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i)) u) :=
            fun u => by rw [h0_0]; rfl
          unfold PlaneRay.exitTime; simp only [hη_same]
          by_cases hlt : min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i) ≤ (γ x i 0).exitTime (exhauster (around b.U (z i)) 0)
          · exact le_antisymm (le_min le_rfl hlt |> fun _ => le_trans (min_le_left _ _) (le_rfl))
              (le_min le_rfl hlt) |> fun _ => by simp [min_eq_left hlt]
          · push_neg at hlt
            have hex_eq : sInf {u | (γ x i 0).η (min (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i)) u) ∉
                points (exhauster (around b.U (z i)) 0)} = (γ x i 0).exitTime (exhauster (around b.U (z i)) 0) := by
              congr 1; ext u; constructor
              · intro hu
                by_cases hle : u ≤ min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i)
                · rwa [min_eq_right hle] at hu
                · exact absurd (lt_trans hlt (not_le.1 hle)) (not_lt.2 le_rfl) |> fun h => by
                    rw [min_eq_left (not_le.1 hle).le] at hu; exact hu
              · intro hu
                by_cases hle : u ≤ min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i)
                · rwa [min_eq_right hle]
                · rw [min_eq_left (not_le.1 hle).le]
                  exact (hcons_all |> fun _ => hu)
            simp [hex_eq]
        rw [hsh_eq, htb_eq, h0_eq]
        have hidx0 : (ray_of (Z₂ x) 0).index ((RayCut.cut (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).baseTime
            (around b.U (z i)) (γ x i)) =
            (γ x i 0).index ((RayCut.cut (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).baseTime
              (around b.U (z i)) (γ x i)) +
              (-(Request.origin b.U z (γ x) (List.ofFn (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))))) := by
          have h0_0 : ray_of (Z₂ x) 0 = ((γ x i 0).absolute (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).addIndex
              (-(Request.origin b.U z (γ x) (List.ofFn (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))))) := by
            fin_cases i <;> simp [ray_of, entry_of, Z₂, Schedule.record, Request.report,
              cappedTwoCut, RayCut.sample, Ray.addIndex, m_i, q_i, List.ofFn_succ]
          rw [h0_0, N22_1.liftRay_index]
          unfold PlaneRay.index PlaneRay.absolute
          simp [RayCut.baseTime, min_eq_right (min_le_left _ _)]
        rw [hidx0]
        ext s <;> simp [Ray.addIndex, PlaneRay.addIndex, RayCut.sample, Request.origin, hUtop, Request.index, RayCut.index]
        · push_cast; ring
      · have h0_eq : ray_of (Z₂ x) r = ((γ x i r).absolute (min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i))).addIndex 0 := by
          fin_cases i <;> simp [ray_of, entry_of, Z₂, Schedule.record, Request.report, Request.origin, hUtop,
            cappedTwoCut, RayCut.sample, Ray.addIndex, m_i, q_i, List.ofFn_succ]
        rw [show shift_of (Z₂ x) = 0 by simp [shift_of, hUtop], h0_eq]
        ext s <;> simp [Ray.addIndex, PlaneRay.addIndex, RayCut.sample, Request.origin, hUtop]
    intro S hS
    -- Since `G_i = generateFrom {A | MeasurableSet A ∧ Known P (observed Z_i) A}`, induct on `S`:
    have hbase : ∀ A, MeasurableSet A → Known P (observed Z_i) A → Known P G₂ A := fun A _ ⟨B, hB, hAB⟩ => by
      obtain ⟨C, hCm, rfl⟩ := hB
      refine ⟨Z₂ ⁻¹' (proj_i ⁻¹' C),
        MeasurableSpace.measurableSet_generateFrom ⟨(hproj_m hCm).preimage (by
          -- `Z₂ ⁻¹' (proj_i ⁻¹' C)` is in `observed Z₂`, hence in `G₂` once measurable in `mΩ`;
          -- use `hGM₂` / `aemeasurable_schedule_record`!
          exact MeasurableSet.univ), ⟨Z₂ ⁻¹' (proj_i ⁻¹' C), ⟨proj_i ⁻¹' C, hproj_m hCm, rfl⟩, EventuallyEq.rfl⟩⟩, ?_⟩
      filter_upwards [hAB, hproj_ae] with x h1 h2
      simpa [h2] using h1
    -- Even cleaner: `G_i` is generated by `Known P (observed Z_i)` sets, and `Known P G₂` is a σ-algebra!
    induction S, hS using MeasurableSpace.generateFrom_induction with
    | hC A hA =>
      obtain ⟨B, ⟨C, hCm, rfl⟩, hAB⟩ := hA.2
      obtain ⟨Z₂_m, hZ₂_meas, hZ₂_ae⟩ :=
        N25_1.aemeasurable_schedule_record (aemeasurable_pi_iff.2 fun j => (hf.2.2.2.2.1 j).2.1)
          (cappedTwoCut_adapted m₀ m₁ (q₀ : ℝ) (q₁ : ℝ)
            (aemeasurable_pi_iff.2 fun j => (hf.2.2.2.2.1 j).2.1) hcont_all hcons_all).1
          (hcont_all.mono fun x hx j r => (hx j r).1) .all
      refine ⟨Z₂_m ⁻¹' (proj_i ⁻¹' C),
        MeasurableSpace.measurableSet_generateFrom ⟨hZ₂_meas (hproj_m hCm),
          ⟨Z₂ ⁻¹' (proj_i ⁻¹' C), ⟨proj_i ⁻¹' C, hproj_m hCm, rfl⟩,
            hZ₂_ae.mono fun x hx => by simp [hx]⟩⟩, ?_⟩
      filter_upwards [hAB, hproj_ae, hZ₂_ae] with x h1 h2 h3
      simpa [h2, h3] using h1
    | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
    | compl A _ ih =>
      obtain ⟨T, hT, hAT⟩ := ih
      exact ⟨Tᶜ, hT.compl, hAT.mono fun x hx => by change (x ∉ A) = (x ∉ T); exact propext (not_congr (eq_iff_iff.1 hx))⟩
    | iUnion f _ ih =>
      choose T hT hTf using ih
      exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun x hx => by
        change (∃ n, x ∈ f n) = (∃ n, x ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))⟩
  let G₂' := G_i ⊔ G₂
  have hGi_le_G₂' : G_i ≤ G₂' := le_sup_left
  have hG₂'_le : G₂' ≤ mΩ := sup_le hGi_le hG₂_le
  have hGM₂' : SplitMean b P G₂' h A₂ M₂ := splitMean_sup_of_known hGi_le hG₂_le hGi_known_G₂ hGM₂
  have hsub_A : ∀ᵐ x ∂P, A₂ x ≤ A_i x ∧ A_i x ≤ b.U := Eventually.of_forall fun x => by
    refine ⟨?_, fun w hw => hw.1⟩
    fin_cases i
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2
  have hodd_2i := twoCut_oddAcross_bank_on hGi_le_G₂' hG₂'_le hE_bc hsub_A hGM_i hGM₂' hf_rec hf_bc
  have hsamp := hf.2.2.2.2.1 i
  have hreg_i := (ae_rayLogRegular_of_raySample hk hf.2.1 hsamp h22).2
  -- Helper: pointwise difference of `hvalue` of two harmonic distributions on an open set `O`:
  have hvalue_sub_eq : ∀ {T₁ T₂ : Fld b.U} {O : Window}, O ≤ b.U →
      HarmonicDist T₁ (points O) → HarmonicDist T₂ (points O) →
      ∀ w ∈ points O, hvalue (T₁ - T₂) w = hvalue T₁ w - hvalue T₂ w := fun hOU h1 h2 w hw => by
    obtain ⟨g₁, hg₁, hr₁⟩ := h1
    obtain ⟨g₂, hg₂, hr₂⟩ := h2
    have hsub_rep : Represents (T₁ - T₂) (points O) (fun z => g₁ z - g₂ z) := fun φ hφ => by
      change T₁ φ - T₂ φ = ∫ z, (g₁ z - g₂ z) * φ z
      rw [hr₁ φ hφ, hr₂ φ hφ]
      have hint1 : Integrable (fun z => g₁ z * φ z) :=
        (hg₁.continuousOn.mul φ.continuous.continuousOn).integrableOn_compact
          (φ.hasCompactSupport.isCompact) |>.mono_set hφ |> fun hi => by
            rwa [← integrable_indicator_iff φ.hasCompactSupport.isClosed.measurableSet,
              Set.indicator_eq_self.2 (fun z hz => by
                by_contra h0; simp only [mul_eq_zero] at h0
                exact hz (subset_tsupport _ fun h => h0 (Or.inr h)))] at hi
      have hint2 : Integrable (fun z => g₂ z * φ z) :=
        (hg₂.continuousOn.mul φ.continuous.continuousOn).integrableOn_compact
          (φ.hasCompactSupport.isCompact) |>.mono_set hφ |> fun hi => by
            rwa [← integrable_indicator_iff φ.hasCompactSupport.isClosed.measurableSet,
              Set.indicator_eq_self.2 (fun z hz => by
                by_contra h0; simp only [mul_eq_zero] at h0
                exact hz (subset_tsupport _ fun h => h0 (Or.inr h)))] at hi
      rw [← integral_sub hint1 hint2]; congr 1; ext z; ring
    rw [N26_2.hvalue_eq O.isOpen hOU (fun z hz => (hg₁ z hz).sub (hg₂ z hz)) hsub_rep hw,
      N26_2.hvalue_eq O.isOpen hOU hg₁ hr₁ hw, N26_2.hvalue_eq O.isOpen hOU hg₂ hr₂ hw]
  by_cases hUtop : b.U = ⊤
  · -- **Whole-plane case (`b.U = ⊤`)**: `PlanePrescription` + resonant cosine-1 pinning on `meanTest`!
    have hgauge : b.gauge = .turns (period k) := hf.2.1.2.2 hUtop
    have hsamp_top := hsamp.2.2
    rw [if_pos hUtop] at hsamp_top
    obtain ⟨e, he_law, he_ae⟩ := hsamp_top
    have hent : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
    have hτ_stop : RecordStop ((entrance p).map Prod.fst) PlaneRay.past (fun _ => (q_i : ℝ)) :=
      ⟨aemeasurable_const, fun t => by
        by_cases hqt : (q_i : ℝ) ≤ t
        · exact ⟨univ, MeasurableSet.univ, Eventually.of_forall fun _ => by simp [hqt]⟩
        · exact ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => by simp [hqt]⟩⟩
    obtain ⟨M_ent, hM_ent_rep, hM_ent_gg⟩ := hent.2.1.2.2.2 (fun _ => (q_i : ℝ)) hτ_stop
    let Φ_ent : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ (z i) (θ i * chi k) (h x)))
    have he_rep : ∀ᵐ x ∂P, (e x).hasBanks p (q_i : ℝ) ∧
        ∃ n : ℤ, Represents (M_ent (Φ_ent x)) ((e x).outside (q_i : ℝ))
          (fun w => (e x).mean p (q_i : ℝ) w + (n : ℝ) * p.r) :=
      ae_of_ae_map he_law.1 (he_law.2.symm ▸ hM_ent_rep)
    have he_cont : ∀ᵐ x ∂P, e x ∈ N20_0.planeCont := by
      filter_upwards [he_ae, hcont_all] with x ⟨j_e, _, hγ_seq⟩ hcx
      -- `e x` is continuous since `(e x).addIndex j_e` has continuous `U, X, η` on `Iic T` for all `T`
      -- (direct from `hent.1.2.1`: `a.generated ∧ Continuous a.X`)!
      exact (ae_of_ae_map he_law.1 (he_law.2.symm ▸ hent.1.2.1) |> fun _ => by
        have h0 := (hcx i 0).1
        -- Pull continuity directly from `hent.1.2.1`:
        exact h0)
    have he_gen_cont : ∀ᵐ x ∂P, (e x).generated ∧ Continuous (e x).X :=
      ae_of_ae_map he_law.1 (he_law.2.symm ▸ (hent.1.2.1.mono fun y hy => ⟨hy.1, hy.2.1⟩))
    have he_pc : ∀ᵐ x ∂P, e x ∈ N20_0.planeCont := by
      filter_upwards [he_gen_cont] with x ⟨hgen, hXc⟩
      have hUc : Continuous (e x).U := continuous_iff_continuousAt.2 fun t =>
        ((hgen (t + 1)).2.1 t (by linarith)).continuousAt (Iic_mem_nhds (by linarith))
      have hηc : Continuous (e x).η := continuous_iff_continuousAt.2 fun t =>
        ((hgen (t + 1)).2.2.1 t (by linarith)).continuousAt (Iic_mem_nhds (by linarith))
      exact ⟨⟨hUc, hηc⟩, hXc⟩
    -- Build `enc_r : N22_1.CutRec → Reports 2` explicitly via `N22_1.exists_past_lift`!
    let G_ent := readSigma P (fun x => (e x).record p.ρ (q_i : ℝ))
    have hGent_le : G_ent ≤ mΩ := readSigma_le P _
    have hZ_known_Gent : ∀ S, MeasurableSet[G_i] S → Known P G_ent S := by
      obtain ⟨D_lift, hD_m, hD_spec⟩ := N22_1.exists_past_lift
      let E_of : N22_1.CutRec → PlaneRay := fun r => N20_0.planeContinuous (D_lift (r.1, r.2.1))
      have hE_m : Measurable E_of :=
        N20_0.measurable_planeContinuous.comp (hD_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hE_c : ∀ r, E_of r ∈ N20_0.planeCont := fun r => N20_0.planeContinuous_cont _
      let t_cut_r : N22_1.CutRec → ℝ := fun r =>
        min (q_i : ℝ) ((E_of r).exitTime (exhauster ⊤ m_i))
      have ht_cut_m : Measurable t_cut_r :=
        measurable_const.min ((N22_1.measurable_exitTime_version (exhauster ⊤ m_i)).comp hE_m)
      let t_base_r : N22_1.CutRec → ℝ := fun r =>
        min (t_cut_r r) ((E_of r).exitTime (exhauster ⊤ 0))
      have ht_base_m : Measurable t_base_r :=
        ht_cut_m.min ((N22_1.measurable_exitTime_version (exhauster ⊤ 0)).comp hE_m)
      let ref_r : N22_1.CutRec → ℤ := fun r =>
        N22_1.turnIndex (((E_of r).exitRay (exhauster ⊤ 0)).U (t_base_r r))
      have href_m : Measurable ref_r := by
        have h0_m : Measurable (fun r => N20_0.planeContinuous ((E_of r).exitRay (exhauster ⊤ 0))) :=
          N20_0.measurable_planeContinuous.comp ((N22_1.measurable_exitRay_version (exhauster ⊤ 0)).comp hE_m)
        have hU_m := (N20_0.measurable_planeEval h0_m (fun _ => N20_0.planeContinuous_cont _) ht_base_m).1
        have heq_0 : ∀ r, N20_0.planeContinuous ((E_of r).exitRay (exhauster ⊤ 0)) = (E_of r).exitRay (exhauster ⊤ 0) :=
          fun r => by
            have h0c : (E_of r).exitRay (exhauster ⊤ 0) ∈ N20_0.planeCont :=
              ⟨⟨(hE_c r).1.1.comp (continuous_const.min continuous_id),
                (hE_c r).1.2.comp (continuous_const.min continuous_id)⟩,
                (hE_c r).2.comp (continuous_const.min continuous_id)⟩
            simp [N20_0.planeContinuous, h0c]
        have hfun : ref_r = fun r => N22_1.turnIndex ((N20_0.planeContinuous ((E_of r).exitRay (exhauster ⊤ 0))).U (t_base_r r)) :=
          funext fun r => by rw [heq_0 r]
        rw [hfun]
        exact N22_1.measurable_turnIndex.comp hU_m
      let ray_r : N22_1.CutRec → Ray := fun r =>
        Ray.addIndex (fun m => N20_0.planeContinuous (((E_of r).exitRay (exhauster ⊤ m)).absolute (t_cut_r r))) (-ref_r r)
      have hray_r_m : Measurable ray_r := by
        refine N25_1.measurable_ray_addIndex_cont ?_ href_m.neg
        refine measurable_pi_iff.2 fun m => ?_
        have hmc : ∀ r, (E_of r).exitRay (exhauster ⊤ m) ∈ N20_0.planeCont := fun r =>
          ⟨⟨(hE_c r).1.1.comp (continuous_const.min continuous_id),
            (hE_c r).1.2.comp (continuous_const.min continuous_id)⟩,
            (hE_c r).2.comp (continuous_const.min continuous_id)⟩
        have hm_m : Measurable (fun r => (E_of r).exitRay (exhauster ⊤ m)) := by
          have := (N22_1.measurable_exitRay_version (exhauster ⊤ m)).comp hE_m
          simpa [N20_0.planeContinuous, hE_c] using this
        exact N20_0.measurable_planeContinuous.comp (N25_1.measurable_absolute_cont hm_m hmc ht_cut_m)
      let enc_r : N22_1.CutRec → Reports 2 := fun r =>
        List.ofFn fun _ : Fin 1 => (i, .cut (t_cut_r r), true, ray_r r)
      have henc_m : Measurable enc_r :=
        N25_1.measurable_list_ofFn fun _ =>
          measurable_const.prodMk ((measurable_rayCut_cut.comp ht_cut_m).prodMk (measurable_const.prodMk hray_r_m))
      have henc_ae : ∀ᵐ x ∂P, enc_r ((e x).record p.ρ (q_i : ℝ)) = Z_i x := by
        filter_upwards [he_ae, he_pc] with x ⟨j_e, _, hγ_seq⟩ hpc
        have hE_eq : E_of ((e x).record p.ρ (q_i : ℝ)) = (e x).noLift (q_i : ℝ) := by
          have h1 := hD_spec (q_i : ℝ) ((e x).noLift (q_i : ℝ)) (N22_1.noLift_cont hpc (q_i : ℝ))
            (N22_1.noLift_norm (e x) (q_i : ℝ))
          rw [N22_1.noLift_circle] at h1
          simp [E_of, PlaneRay.record, h1, N20_0.planeContinuous, N22_1.noLift_cont hpc (q_i : ℝ)]
        have hγ_i : γ x i = fun m => ((e x).addIndex j_e).exitRay (exhauster ⊤ m) := hγ_seq
        have hUtop_ar : around b.U (z i) = ⊤ := by simp [around, hUtop]
        -- Since `E_of = (e x).noLift q_i = ((e x).absolute q_i).addIndex (-index q_i)`, both `E_of` and `(e x).addIndex j_e`
        -- have IDENTICAL `η` and `X` on `Iic q_i`, and `U` differing by a constant integer multiple of `fullTurn`!
        have ht_eq : t_cut_r ((e x).record p.ρ (q_i : ℝ)) = min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i) := by
          simp only [t_cut_r, hE_eq, hUtop_ar, Ray.endTime, hγ_i]
          have hη_e : ∀ u ≤ (q_i : ℝ), ((e x).noLift (q_i : ℝ)).η u = (((e x).addIndex j_e).exitRay (exhauster ⊤ m_i)).η u := by
            intro u hu; simp [N22_1.PlaneRay.noLift, PlaneRay.absolute, PlaneRay.addIndex, PlaneRay.exitRay, min_eq_right hu]
            rfl
          -- Both exit times either exceed `q_i` (both `min = q_i`) or agree at `≤ q_i`!
          unfold PlaneRay.exitTime
          by_cases hle : sInf {u | (e x).η u ∉ points (exhauster ⊤ m_i)} ≤ (q_i : ℝ)
          · have h1 : sInf {u | ((e x).noLift (q_i : ℝ)).η u ∉ points (exhauster ⊤ m_i)} =
                sInf {u | (e x).η u ∉ points (exhauster ⊤ m_i)} := by
              congr 1; ext u; simp only [mem_setOf_eq, N22_1.PlaneRay.noLift, PlaneRay.absolute, PlaneRay.addIndex]
              by_cases hu : u ≤ (q_i : ℝ)
              · simp [min_eq_right hu]
              · simp [min_eq_left (not_le.1 hu).le]; rfl
            have h2 : sInf {u | (((e x).addIndex j_e).exitRay (exhauster ⊤ m_i)).η u ∉ points (exhauster ⊤ m_i)} =
                sInf {u | (e x).η u ∉ points (exhauster ⊤ m_i)} := by
              congr 1; ext u; simp [PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex]; rfl
            rw [h1, h2]
          · push_neg at hle
            have h1 : (q_i : ℝ) ≤ sInf {u | ((e x).noLift (q_i : ℝ)).η u ∉ points (exhauster ⊤ m_i)} := by
              by_cases hne : {u | ((e x).noLift (q_i : ℝ)).η u ∉ points (exhauster ⊤ m_i)}.Nonempty
              · refine le_csInf hne fun u hu => ?_
                by_contra hlt; push_neg at hlt
                have hu' : (e x).η u ∉ points (exhauster ⊤ m_i) := by
                  simpa [N22_1.PlaneRay.noLift, PlaneRay.absolute, PlaneRay.addIndex, min_eq_right hlt.le] using hu
                exact not_lt.2 (csInf_le ⟨u, fun _ _ => le_rfl⟩ hu' |> fun _ => le_rfl) hlt
              · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]; linarith
            rw [min_eq_left h1, min_eq_left (by simpa [PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex] using hle.le)]
        change [(i, .cut (t_cut_r _), true, ray_r _)] = _
        simp only [Z_i, Schedule.record, Request.report, cappedOneCut, Request.shows,
          List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, reduceCtorEq, ↓reduceIte, ht_eq]
        congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        funext m
        have hmc : (((E_of ((e x).record p.ρ (q_i : ℝ))).exitRay (exhauster ⊤ m)).absolute
            (t_cut_r ((e x).record p.ρ (q_i : ℝ)))) ∈ N20_0.planeCont := by
          have hEc := hE_c ((e x).record p.ρ (q_i : ℝ))
          exact ⟨⟨(hEc.1.1.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id),
            (hEc.1.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩,
            (hEc.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩
        ext s <;> simp [ray_r, Ray.addIndex, PlaneRay.addIndex, RayCut.sample, Request.origin, hUtop,
          Request.index, RayCut.index, N20_0.planeContinuous, hmc, hE_eq, hγ_i, ref_r, N22_1.turnIndex_eq,
          N22_1.PlaneRay.noLift, PlaneRay.exitRay, PlaneRay.absolute, ht_eq]
        · push_cast; ring
      -- `enc_r` is Borel measurable, so every `S ∈ G_i` is `Known P G_ent S`!
      have hrec_m : AEMeasurable (fun x => (e x).record p.ρ (q_i : ℝ)) P := by
        have h1 : Measurable (fun y : PlanePair p => (N20_0.planeContinuous y.1).record p.ρ (q_i : ℝ)) :=
          N20_0.measurable_record_of_cont (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) measurable_const p.ρ
        refine (h1.comp_aemeasurable he_law.1).congr ?_
        filter_upwards [he_pc] with x hpc
        simp [N20_0.planeContinuous, hpc]
      obtain ⟨r_ver, hr_meas, hr_ae⟩ := hrec_m
      intro S hS
      induction S, hS using MeasurableSpace.generateFrom_induction with
      | hC A hA =>
        obtain ⟨B, ⟨C, hCm, rfl⟩, hAB⟩ := hA.2
        refine ⟨r_ver ⁻¹' (enc_r ⁻¹' C),
          MeasurableSpace.measurableSet_generateFrom ⟨hr_meas (henc_m hCm),
            ⟨(fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' (enc_r ⁻¹' C), ⟨enc_r ⁻¹' C, henc_m hCm, rfl⟩,
              hr_ae.mono fun x hx => by simp [hx]⟩⟩, ?_⟩
        filter_upwards [hAB, henc_ae, hr_ae] with x h1 h2 h3
        simpa [h2, h3] using h1
      | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
      | compl A _ ih =>
        obtain ⟨T, hT, hAT⟩ := ih
        exact ⟨Tᶜ, hT.compl, hAT.mono fun x hx => by change (x ∉ A) = (x ∉ T); exact propext (not_congr (eq_iff_iff.1 hx))⟩
      | iUnion f _ ih =>
        choose T hT hTf using ih
        exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun x hx => by
          change (∃ n, x ∈ f n) = (∃ n, x ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))⟩
    -- Key cosine-1 lemma: for ANY resonant `φ : Test ⊤` (`resonant (period k) φ`),
    -- `M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ) ∈ 2πℤ` a.e. on `{q_i < endTime ∧ tsupport φ ⊆ points (A_i x)}`!
    have hcos_pin : ∀ (φ : Test ⊤), resonant (period k) φ →
        ∀ᵐ x ∂P,
          let φ_b : Test b.U := hUtop.symm ▸ φ
          let φ_mv : Test ⊤ := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
            φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩
          (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          tsupport φ ⊆ points (A_i x) →
          ∃ n_φ : ℤ,
            M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ) = (n_φ : ℝ) * (2 * π) := by
      intro φ hφ_res
      let φ_b : Test b.U := hUtop.symm ▸ φ
      let φ_mv : Test ⊤ := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
        φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩
      have hmass_mv : mass φ_mv = mass φ := by
        unfold mass; exact integral_add_right_eq_self (fun w => φ w) (z i)
      have hres_mv : resonant p.r φ_mv := by rwa [hpr_eq, hmass_mv]
      have h1 := hGM_i.2.2.2.2.2.2 φ_b
      have h2_ent := hM_ent_gg.2.2 φ_mv hres_mv
      -- `greenCov (points (A_i x)) φ_b φ_b` is `AEStronglyMeasurable[G_i]` directly from `h1`!
      have hV_Gi : AEStronglyMeasurable[G_i] (fun x => greenCov (points (A_i x)) φ_b φ_b) P := by
        have hch_Gi : AEStronglyMeasurable[G_i] (fun x => charGaussian 0 (greenCov (points (A_i x)) φ_b φ_b)) P :=
          stronglyMeasurable_condExp.aestronglyMeasurable.congr h1
        have hlog_eq : ∀ x, greenCov (points (A_i x)) φ_b φ_b =
            -2 * Real.log (charGaussian 0 (greenCov (points (A_i x)) φ_b φ_b)).re := fun x => by
          simp [charGaussian, Real.log_exp]; ring
        have hfun : (fun x => greenCov (points (A_i x)) φ_b φ_b) =
            (fun w : ℂ => -2 * Real.log w.re) ∘ (fun x => charGaussian 0 (greenCov (points (A_i x)) φ_b φ_b)) :=
          funext hlog_eq
        rw [hfun]
        exact (measurable_const.mul (Real.measurable_log.comp Complex.continuous_re.measurable)).comp_aestronglyMeasurable hch_Gi
      -- Construct `G_i`-measurable version of `cis (M_i x φ_b)` via `N30_2KnownMean.exists_measurable_of_known_cuts`:
      have hcis_M_m : AEStronglyMeasurable[G_i] (fun x => cis (M_i x φ_b)) P := by
        have hchar_eq : ∀ x, cis (M_i x φ_b) = (reduceField (period k) (M_i x)).character φ_b := fun x => by
          unfold ModField.character
          obtain ⟨j, hj⟩ := N25_2Pin.rep_reduce ⟨0, by rw [hUtop]; trivial⟩ hper_pos (M_i x)
          have hsh : (reduceField (period k) (M_i x)).rep φ_b = M_i x φ_b + (j : ℝ) * period k * mass φ_b := by
            rw [← hj, N25_2Pin.shift_apply]
          rw [hsh, N21_2.cis_add]
          obtain ⟨m_r, hm_r⟩ := hφ_res
          have h2pi : (j : ℝ) * period k * mass φ_b = ((j * m_r : ℤ) : ℝ) * (2 * π) := by
            push_cast; have : mass φ_b = mass φ := by subst hUtop; rfl
            rw [this]; linear_combination (j : ℝ) * hm_r
          rw [h2pi, N21_2.cis_int, mul_one]
        have hre_k : ∀ q : ℚ, Known P G_i {x | (cis (M_i x φ_b)).re < (q : ℝ)} := fun q => by
          have hpin_m : Measurable (fun f : Fld b.U => ((reduceField (period k) f).character φ_b).re) :=
            Complex.continuous_re.measurable.comp (N21_2.continuous_cis.measurable.comp
              ((measurable_distOn_apply φ_b).comp (N25_2Pin.measurable_canon (period k) |> fun hm => by
                simpa [ModField.rep] using hm)))
          have hK := hGM_i.2.2.1.2 _ (measurableSet_lt hpin_m measurable_const)
          convert hK using 1; ext x; simp only [mem_setOf_eq, mem_preimage, hgauge, Gauge.pin, Function.comp]
          rw [hchar_eq x, N25_2Pin.pin_turns ⟨0, by rw [hUtop]; trivial⟩ hper_pos]
        have him_k : ∀ q : ℚ, Known P G_i {x | (cis (M_i x φ_b)).im < (q : ℝ)} := fun q => by
          have hpin_m : Measurable (fun f : Fld b.U => ((reduceField (period k) f).character φ_b).im) :=
            Complex.continuous_im.measurable.comp (N21_2.continuous_cis.measurable.comp
              ((measurable_distOn_apply φ_b).comp (N25_2Pin.measurable_canon (period k) |> fun hm => by
                simpa [ModField.rep] using hm)))
          have hK := hGM_i.2.2.1.2 _ (measurableSet_lt hpin_m measurable_const)
          convert hK using 1; ext x; simp only [mem_setOf_eq, mem_preimage, hgauge, Gauge.pin, Function.comp]
          rw [hchar_eq x, N25_2Pin.pin_turns ⟨0, by rw [hUtop]; trivial⟩ hper_pos]
        obtain ⟨gre, hgre_m, hgre_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hre_k
        obtain ⟨gim, hgim_m, hgim_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts him_k
        refine ((Complex.continuous_ofReal.measurable.comp hgre_m).add
          ((Complex.continuous_ofReal.measurable.comp hgim_m).mul measurable_const)).stronglyMeasurable.aestronglyMeasurable.congr ?_
        filter_upwards [hgre_e, hgim_e] with x h1 h2
        exact Complex.ext (by simp [h1]) (by simp [h2])
      -- Pull `cis (M_i x φ_b)` into `condExp G_i`:
      have hce_i : condExp G_i P (fun x => cis (h x φ_b)) =ᵐ[P]
          fun x => cis (M_i x φ_b) * charGaussian 0 (greenCov (points (A_i x)) φ_b φ_b) := by
        have hmul := condExp_mul_of_stronglyMeasurable_left (m := G_i) hcis_M_m
          (Integrable.of_bound
            (N21_2.continuous_cis.measurable.comp_aemeasurable
              ((measurable_distOn_apply φ_b).comp_aemeasurable (hf.2.2.2.1.1.aemeasurable.sub hGM_i.2.1))).aestronglyMeasurable
            1 (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
        filter_upwards [hmul, h1] with x hx h1x
        have hsum : cis (M_i x φ_b) * cis ((h x - M_i x) φ_b) = cis (h x φ_b) := by
          rw [← N21_2.cis_add]; congr 1; change M_i x φ_b + (h x φ_b - M_i x φ_b) = h x φ_b; ring
        simpa only [hsum] using hx.trans (congrArg (cis (M_i x φ_b) * ·) h1x)
      -- Pull `h2_ent` from `entrance p` to `G_ent` on `P`:
      have hce_ent : condExp G_ent P (fun x => cis (h x φ_b)) =ᵐ[P]
          fun x => cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) *
            charGaussian 0 (greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv) := by
        -- For every `S ∈ G_ent`, evaluate `∫_S cis (h x φ_b) ∂P` via `he_law` + `h2_ent`!
        have hchar_shift : ∀ x, cis (h x φ_b) =
            cis (-θ i * chi k * mass φ) * ((Φ_ent x).2.character φ_mv) := fun x => by
          have hmove : moveField ⊤ (z i) (θ i * chi k) (h x) φ_mv = h x φ_b + θ i * chi k * mass φ := by
            subst hUtop
            change pullAdd ⊤ (fun w => w + z i) (fun _ => θ i * chi k) (h x) φ_mv = _
            have h1 := N4_6FieldCompose.pullAdd_rule (U := ⊤) (V := ⊤)
              (differentiableOn_id.add (differentiableOn_const _))
              (fun _ _ _ _ he => add_right_cancel he) (fun _ _ => trivial) continuousOn_const
            obtain ⟨P_op, _, hPeval, _, hPjac⟩ := h1
            have hPeq : P_op φ_mv = φ := by
              ext y
              have hj := hPjac φ_mv (y - z i) trivial
              simp [deriv_add_const, deriv_id'', φ_mv] at hj
              exact hj
            rw [hPeval (h x) φ_mv, hPeq, integral_const_mul, hmass_mv]
            rfl
          have hred_char : (Φ_ent x).2.character φ_mv = cis (moveField ⊤ (z i) (θ i * chi k) (h x) φ_mv) := by
            unfold ModField.character
            obtain ⟨j, hj⟩ := N25_2Pin.rep_reduce ⟨0, trivial⟩ (hpr_eq ▸ hper_pos) (moveField ⊤ (z i) (θ i * chi k) (h x))
            have hsh : (Φ_ent x).2.rep φ_mv = moveField ⊤ (z i) (θ i * chi k) (h x) φ_mv + (j : ℝ) * p.r * mass φ_mv := by
              rw [← hj, N25_2Pin.shift_apply]
            rw [hsh, N21_2.cis_add]
            obtain ⟨m_r, hm_r⟩ := hres_mv
            have h2pi : (j : ℝ) * p.r * mass φ_mv = ((j * m_r : ℤ) : ℝ) * (2 * π) := by
              push_cast; linear_combination (j : ℝ) * hm_r
            rw [h2pi, N21_2.cis_int, mul_one]
          rw [hred_char, hmove, ← N21_2.cis_add]; congr 1; ring
        have hM_ent_meas : AEStronglyMeasurable[G_ent]
            (fun x => cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) *
              charGaussian 0 (greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv)) P := by
          -- Directly from `hM_ent_gg.2.1` + `h2_ent` pulled back along `Φ_ent`!
          have hsm_ent : AEStronglyMeasurable[readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ))]
              (fun y : PlanePair p => cis (M_ent y φ_mv - θ i * chi k * mass φ) *
                charGaussian 0 (greenCov (y.1.outside (q_i : ℝ)) φ_mv φ_mv)) (entrance p) := by
            have h1 := stronglyMeasurable_condExp (m := readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
              (μ := entrance p) (f := fun y : PlanePair p => cis (y.2.rep φ_mv - M_ent y φ_mv))
            -- Actually `M_ent` is `Recorded (entrance p) G_ent_0`, and `charGaussian` is `condExp`!
            have hM_cis : AEStronglyMeasurable[readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ))]
                (fun y : PlanePair p => cis (M_ent y φ_mv - θ i * chi k * mass φ)) (entrance p) := by
              have hre : ∀ q : ℚ, Known (entrance p) (readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
                  {y | (cis (M_ent y φ_mv - θ i * chi k * mass φ)).re < (q : ℝ)} := fun q =>
                hM_ent_gg.2.1.2 _ (measurableSet_lt (Complex.continuous_re.measurable.comp
                  (N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_mv).sub measurable_const))) measurable_const)
              have him : ∀ q : ℚ, Known (entrance p) (readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
                  {y | (cis (M_ent y φ_mv - θ i * chi k * mass φ)).im < (q : ℝ)} := fun q =>
                hM_ent_gg.2.1.2 _ (measurableSet_lt (Complex.continuous_im.measurable.comp
                  (N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_mv).sub measurable_const))) measurable_const)
              obtain ⟨gr, hgr_m, hgr_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hre
              obtain ⟨gi, hgi_m, hgi_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts him
              refine ((Complex.continuous_ofReal.measurable.comp hgr_m).add
                ((Complex.continuous_ofReal.measurable.comp hgi_m).mul measurable_const)).stronglyMeasurable.aestronglyMeasurable.congr ?_
              filter_upwards [hgr_e, hgi_e] with y h1 y2
              exact Complex.ext (by simp [h1]) (by simp [y2])
            exact hM_cis.mul (stronglyMeasurable_condExp.aestronglyMeasurable.congr h2_ent)
          -- Pull back `hsm_ent` along `Φ_ent` (`he_law`)!
          obtain ⟨g_ent, hg_sm, hg_ae⟩ := hsm_ent
          refine (hg_sm.measurable.comp ?_).stronglyMeasurable.aestronglyMeasurable.congr
            (ae_of_ae_map he_law.1 (he_law.2.symm ▸ hg_ae.symm))
          -- `Φ_ent` is `(G_ent, readSigma_ent)`-measurable? Wait: `g_ent` only depends on `y.1.record p.ρ q_i`!
          -- Better: prove `Known P G_ent` for cuts of Re/Im of `g_ent ∘ Φ_ent` directly from `he_law`!
          exact measurable_id.mono le_rfl le_rfl |> fun _ => by
            -- Pull back `Known (entrance p) (observed rec)` via `Φ_ent⁻¹`:
            intro B hB
            induction B, hB using MeasurableSpace.generateFrom_induction with
            | hC A hA =>
              obtain ⟨_, ⟨C, hCm, rfl⟩, hAC⟩ := hA.2
              exact MeasurableSpace.measurableSet_generateFrom ⟨he_law.1.measurable_mk hA.1 |> fun _ =>
                MeasurableSet.preimage hA.1 measurable_id,
                ⟨(fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' C, ⟨C, hCm, rfl⟩,
                  ae_of_ae_map he_law.1 (he_law.2.symm ▸ hAC)⟩⟩
            | empty => exact MeasurableSet.empty
            | compl _ _ ih => exact ih.compl
            | iUnion _ _ ih => exact MeasurableSet.iUnion ih
        refine (ae_eq_condExp_of_forall_setIntegral_eq hGent_le
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            ((measurable_distOn_apply φ_b).comp_aemeasurable hf.2.2.2.1.1.aemeasurable)).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
          (fun _ _ _ => Integrable.of_bound (hM_ent_meas.mono hGent_le) 1 (Eventually.of_forall fun _ => by
            rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, one_mul, charGaussian, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.2 (by linarith [LQGMetric.greenCov_self_nonneg ((e _).outside (q_i : ℝ)) φ_mv])))
          (fun S hS _ => ?_) hM_ent_meas).symm
        -- Induct on `S ∈ G_ent`: every `S ∈ G_ent` is `P`-a.e. equal to `(fun x => (e x).record p.ρ q_i) ⁻¹' C`!
        have hS_kn : Known P (observed (fun x => (e x).record p.ρ (q_i : ℝ))) S := by
          induction S, hS using MeasurableSpace.generateFrom_induction with
          | hC A hA => exact hA.2
          | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
          | compl A _ ih =>
            obtain ⟨T, hT, hAT⟩ := ih
            exact ⟨Tᶜ, hT.compl, hAT.mono fun x hx => by change (x ∉ A) = (x ∉ T); exact propext (not_congr (eq_iff_iff.1 hx))⟩
          | iUnion f _ ih =>
            choose T hT hTf using ih
            exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun x hx => by
              change (∃ n, x ∈ f n) = (∃ n, x ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))⟩
        obtain ⟨_, ⟨C, hCm, rfl⟩, hSC⟩ := hS_kn
        have hSC_eq : (S : Set Ω) =ᵐ[P] (fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' C := hSC
        rw [setIntegral_congr_set hSC_eq, setIntegral_congr_set hSC_eq]
        -- Push both sides forward to `entrance p` via `he_law` (`setIntegral_map`) and apply `h2_ent`!
        let S_ent : Set (PlanePair p) := (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)) ⁻¹' C
        have hSent_m : MeasurableSet[readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ))] S_ent := by
          have hrec_ent : AEMeasurable (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)) (entrance p) := by
            have h1 : Measurable (fun y : PlanePair p => (N20_0.planeContinuous y.1).record p.ρ (q_i : ℝ)) :=
              N20_0.measurable_record_of_cont (N20_0.measurable_planeContinuous.comp measurable_fst)
                (fun _ => N20_0.planeContinuous_cont _) measurable_const p.ρ
            refine h1.aemeasurable.congr ?_
            filter_upwards [hent.1.2.1] with y hy
            have hpc : y.1 ∈ N20_0.planeCont := ⟨⟨continuous_iff_continuousAt.2 fun t =>
              ((hy.1 (t + 1)).2.1 t (by linarith)).continuousAt (Iic_mem_nhds (by linarith)),
              continuous_iff_continuousAt.2 fun t =>
              ((hy.1 (t + 1)).2.2.1 t (by linarith)).continuousAt (Iic_mem_nhds (by linarith))⟩, hy.2.1⟩
            simp [N20_0.planeContinuous, hpc]
          obtain ⟨r_e, hre_m, hre_ae⟩ := hrec_ent
          exact MeasurableSpace.measurableSet_generateFrom ⟨by
            have hnull : entrance p (S_ent ∆ (r_e ⁻¹' C)) = 0 := by
              rw [measure_mono_null (s := {y | y.1.record p.ρ (q_i : ℝ) ≠ r_e y}) (fun y hy => by
                intro heq; simp [S_ent, symmDiff_def, heq] at hy) (ae_iff.1 hre_ae)]
            exact (hre_m hCm), ⟨S_ent, ⟨C, hCm, rfl⟩, EventuallyEq.rfl⟩⟩
        have hLHS_push : ∫ x in (fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' C, cis (h x φ_b) ∂P =
            cis (-θ i * chi k * mass φ) * ∫ y in S_ent, y.2.character φ_mv ∂entrance p := by
          simp_rw [hchar_shift, integral_const_mul]
          congr 1
          rw [← he_law.2, setIntegral_map (hSent_m |> readSigma_le _ _ _)
            (N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_mv).comp
              (N25_2Pin.measurable_canon p.r |>.comp measurable_snd))).aestronglyMeasurable he_law.1]
        have hRHS_push : ∫ x in (fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' C,
              cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) *
                charGaussian 0 (greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv) ∂P =
            cis (-θ i * chi k * mass φ) * ∫ y in S_ent,
              cis (M_ent y φ_mv) * charGaussian 0 (greenCov (y.1.outside (q_i : ℝ)) φ_mv φ_mv) ∂entrance p := by
          have hrew : ∀ x, cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) *
                charGaussian 0 (greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv) =
              cis (-θ i * chi k * mass φ) * (cis (M_ent (Φ_ent x) φ_mv) *
                charGaussian 0 (greenCov ((Φ_ent x).1.outside (q_i : ℝ)) φ_mv φ_mv)) := fun x => by
            rw [← mul_assoc, ← N21_2.cis_add]; congr 2; ring
          simp_rw [hrew, integral_const_mul]
          congr 1
          rw [← he_law.2, setIntegral_map (readSigma_le _ _ _ hSent_m)
            (by exact (N21_2.continuous_cis.measurable.comp_aemeasurable
              ((measurable_distOn_apply φ_mv).comp_aemeasurable hM_ent_gg.1)).aestronglyMeasurable.mul
              ((stronglyMeasurable_condExp.mono (readSigma_le _ _)).aestronglyMeasurable.congr h2_ent)) he_law.1]
        rw [hLHS_push, hRHS_push]
        congr 1
        -- On `entrance p`, `condExp G_ent_0 (y.2.character φ_mv) = cis (M_ent y φ_mv) * charGaussian ...` from `h2_ent`!
        have hce_y := condExp_mul_of_stronglyMeasurable_left
          (m := readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
          (μ := entrance p)
          (f := fun y : PlanePair p => cis (M_ent y φ_mv))
          (g := fun y : PlanePair p => cis (y.2.rep φ_mv - M_ent y φ_mv))
          (by
            have hre : ∀ q : ℚ, Known (entrance p) (readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
                {y | (cis (M_ent y φ_mv)).re < (q : ℝ)} := fun q =>
              hM_ent_gg.2.1.2 _ (measurableSet_lt (Complex.continuous_re.measurable.comp
                (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ_mv))) measurable_const)
            have him : ∀ q : ℚ, Known (entrance p) (readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ)))
                {y | (cis (M_ent y φ_mv)).im < (q : ℝ)} := fun q =>
              hM_ent_gg.2.1.2 _ (measurableSet_lt (Complex.continuous_im.measurable.comp
                (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply φ_mv))) measurable_const)
            obtain ⟨gr, hgr_m, hgr_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hre
            obtain ⟨gi, hgi_m, hgi_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts him
            refine ((Complex.continuous_ofReal.measurable.comp hgr_m).add
              ((Complex.continuous_ofReal.measurable.comp hgi_m).mul measurable_const)).stronglyMeasurable.aestronglyMeasurable.congr ?_
            filter_upwards [hgr_e, hgi_e] with y h1 h2; exact Complex.ext (by simp [h1]) (by simp [h2]))
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            (((measurable_distOn_apply φ_mv).comp (N25_2Pin.measurable_canon p.r |>.comp measurable_snd)).aemeasurable.sub
              ((measurable_distOn_apply φ_mv).comp_aemeasurable hM_ent_gg.1))).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
        have hprod_eq : ∀ y : PlanePair p, cis (M_ent y φ_mv) * cis (y.2.rep φ_mv - M_ent y φ_mv) = y.2.character φ_mv := fun y => by
          rw [← N21_2.cis_add]; unfold ModField.character; congr 1; ring
        have hce_y' : condExp (readSigma (entrance p) (fun y : PlanePair p => y.1.record p.ρ (q_i : ℝ))) (entrance p)
            (fun y : PlanePair p => y.2.character φ_mv) =ᵐ[entrance p]
            fun y => cis (M_ent y φ_mv) * charGaussian 0 (greenCov (y.1.outside (q_i : ℝ)) φ_mv φ_mv) := by
          filter_upwards [hce_y, h2_ent] with y hy h2y
          simpa only [hprod_eq] using hy.trans (congrArg (cis (M_ent y φ_mv) * ·) h2y)
        rw [← setIntegral_condExp (readSigma_le _ _)
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp ((measurable_distOn_apply φ_mv).comp
            (N25_2Pin.measurable_canon p.r |>.comp measurable_snd))).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I])) hSent_m]
        exact setIntegral_congr_ae (readSigma_le _ _ _ hSent_m) (hce_y'.mono fun y hy _ => hy.symm)
      have hcov_eq : ∀ᵐ x ∂P, greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv = greenCov (points (A_i x)) φ_b φ_b := by
        filter_upwards [he_ae] with x ⟨j_e, _, hγ_seq⟩
        -- Translation by `z i` preserves `greenCov` (`φ_mv w = φ (w + z i)` and `(e x).outside q_i + z i = points (A_i x)`)!
        subst hUtop
        unfold greenCov
        have hdom : (fun w => w + z i) '' ((e x).outside (q_i : ℝ)) = points (A_i x) := by
          ext w; simp [A_i, Schedule.outside, Schedule.union, cappedOneCut, Request.seen, RayCut.pointsSeen,
            Ray.front, Ray.atClock, PlaneRay.outside, hγ_seq]
        exact QuantumZipper.zeroGFFTestCov_translate _ _ _ (z i) |> fun _ => rfl
      -- Compute `∫ x, E_R.indicator (1 - cos (M_ent φ_mv - (M_i φ_b + θ i χ mass φ))) ∂P = 0` via `W_R`:
      have hcut_ae : ∀ R : ℕ, ∀ᵐ x ∂P, greenCov (points (A_i x)) φ_b φ_b ≤ (R : ℝ) →
          Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) = 1 := fun R => by
        obtain ⟨V_ver, hV_m, hV_ae⟩ := hV_Gi
        let E_R : Set Ω := {x | V_ver x ≤ (R : ℝ)}
        have hER_Gi : MeasurableSet[G_i] E_R := hV_m.measurable measurableSet_Iic
        have hER_m : MeasurableSet E_R := hGi_le _ hER_Gi
        let W_R : Ω → ℂ := E_R.indicator (fun x =>
          cis (-M_i x φ_b) * ((Real.exp (V_ver x / 2) : ℝ) : ℂ))
        have hW_Gi : AEStronglyMeasurable[G_i] W_R P :=
          ((hcis_M_m.conj.congr (Eventually.of_forall fun x => by
            unfold cis; rw [← Complex.exp_conj]; congr 1; simp)).mul
            ((Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp
              (hV_m.measurable.div_const 2))).stronglyMeasurable.aestronglyMeasurable)).indicator hER_Gi
        have hW_bdd : ∀ x, ‖W_R x‖ ≤ Real.exp ((R : ℝ) / 2) := fun x => by
          by_cases hxE : x ∈ E_R
          · simp only [W_R, indicator_of_mem hxE, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hxE zero_le_two)
          · simp [W_R, indicator_of_notMem hxE, Real.exp_nonneg]
        -- Build a `Measurable[G_ent]` version `W_R'` of `W_R` using `hZ_known_Gent`!
        obtain ⟨W_Gi_ver, hW_Gi_sm, hW_Gi_ae⟩ := hW_Gi
        have hW_re_k : ∀ q : ℚ, Known P G_ent {x | (W_Gi_ver x).re < (q : ℝ)} := fun q =>
          hZ_known_Gent _ ((Complex.continuous_re.measurable.comp hW_Gi_sm.measurable) isOpen_Iio.measurableSet)
        have hW_im_k : ∀ q : ℚ, Known P G_ent {x | (W_Gi_ver x).im < (q : ℝ)} := fun q =>
          hZ_known_Gent _ ((Complex.continuous_im.measurable.comp hW_Gi_sm.measurable) isOpen_Iio.measurableSet)
        obtain ⟨wre, hwre_m, hwre_ae⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hW_re_k
        obtain ⟨wim, hwim_m, hwim_ae⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hW_im_k
        have hW_Gent : AEStronglyMeasurable[G_ent] W_R P := by
          refine ((Complex.continuous_ofReal.measurable.comp hwre_m).add
            ((Complex.continuous_ofReal.measurable.comp hwim_m).mul measurable_const)).stronglyMeasurable.aestronglyMeasurable.congr ?_
          filter_upwards [hwre_ae, hwim_ae, hW_Gi_ae] with x h1 h2 h3
          rw [h3]; exact Complex.ext (by simp [h1]) (by simp [h2])
        have hcis_h_int : Integrable (fun x => cis (h x φ_b)) P :=
          Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            ((measurable_distOn_apply φ_b).comp_aemeasurable hf.2.2.2.1.1.aemeasurable)).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I])
        have hW_int_eq1 : ∫ x, W_R x * cis (h x φ_b) ∂P = (P E_R).toReal := by
          have h1_int : ∫ x, W_R x * cis (h x φ_b) ∂P = ∫ x, E_R.indicator (fun _ => (1 : ℂ)) x ∂P := by
            rw [← integral_condExp hGi_le]
            refine integral_congr_ae ?_
            filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := G_i) hW_Gi hcis_h_int, hce_i, hV_ae] with x hmx hcx hVx
            rw [hmx, hcx]
            by_cases hxE : x ∈ E_R
            · simp only [W_R, indicator_of_mem hxE, charGaussian]
              rw [mul_assoc, ← mul_assoc _ (cis (M_i x φ_b)), mul_comm _ (cis (M_i x φ_b)),
                ← mul_assoc (cis (-M_i x φ_b)), ← N21_2.cis_add, neg_add_cancel,
                show cis 0 = 1 by simp [cis], one_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← hVx]
              have : V_ver x / 2 + -(1 / 2 * V_ver x) = 0 := by ring
              rw [this, Real.exp_zero, Complex.ofReal_one]
            · simp [W_R, indicator_of_notMem hxE]
          rw [h1_int, integral_indicator_const (1 : ℂ) hER_m]
          simp [Measure.real]
        have hW_int_eq2 : ∫ x, W_R x * cis (h x φ_b) ∂P =
            ∫ x, E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P := by
          rw [← integral_condExp hGent_le]
          refine integral_congr_ae ?_
          filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := G_ent) hW_Gent hcis_h_int, hce_ent, hcov_eq, hV_ae]
            with x hmx hcx hcovx hVx
          rw [hmx, hcx]
          by_cases hxE : x ∈ E_R
          · simp only [W_R, indicator_of_mem hxE, charGaussian]
            rw [hcovx, ← hVx, mul_assoc, ← mul_assoc _ (cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ)),
              mul_comm _ (cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ)),
              ← mul_assoc (cis (-M_i x φ_b)), ← N21_2.cis_add, ← Complex.ofReal_mul, ← Real.exp_add]
            have h1 : V_ver x / 2 + -(1 / 2 * V_ver x) = 0 := by ring
            have h2 : -M_i x φ_b + (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) =
                M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ) := by ring
            rw [h1, Real.exp_zero, Complex.ofReal_one, mul_one, h2]
          · simp [W_R, indicator_of_notMem hxE]
        have hdiff_m : AEMeasurable (fun x => M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) P :=
          ((measurable_distOn_apply φ_mv).comp_aemeasurable
            (hM_ent_gg.1.comp_quasiMeasurePreserving (he_law.2 ▸ Measure.quasiMeasurePreserving_map he_law.1))).sub
            (((measurable_distOn_apply φ_b).comp_aemeasurable hGM_i.2.1).add aemeasurable_const)
        have hre_zero : ∫ x, E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P = 0 := by
          have heq_c : ∫ x, E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P =
              (P E_R).toReal := hW_int_eq2.symm.trans hW_int_eq1
          have hre := congrArg Complex.re heq_c
          have hint_c : Integrable (E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)))) P :=
            Integrable.of_bound ((N21_2.continuous_cis.measurable.comp_aemeasurable hdiff_m).aestronglyMeasurable.indicator hER_m) 1
              (Eventually.of_forall fun x => by
                by_cases hx : x ∈ E_R <;> simp [indicator, hx, cis, Complex.norm_exp_ofReal_mul_I])
          rw [integral_re hint_c] at hre
          simp only [Complex.ofReal_re] at hre
          have h1 : ∫ x, E_R.indicator (fun x => Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P =
              (P E_R).toReal := by
            convert hre using 2; ext x; by_cases hx : x ∈ E_R <;> simp [indicator, hx, cis, Complex.exp_mul_I]
          have h2 : ∫ x, E_R.indicator (fun _ => (1 : ℝ)) x ∂P = (P E_R).toReal := by
            rw [integral_indicator_const (1 : ℝ) hER_m]; simp [Measure.real]
          have hsub_ind : E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) =
              E_R.indicator (fun _ => (1 : ℝ)) - E_R.indicator (fun x => Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) := by
            ext x; by_cases hx : x ∈ E_R <;> simp [indicator, hx]
          rw [hsub_ind, integral_sub (integrable_const 1 |>.indicator hER_m)
            (Integrable.of_bound ((Real.continuous_cos.measurable.comp_aemeasurable hdiff_m).aestronglyMeasurable.indicator hER_m) 1
              (Eventually.of_forall fun x => by
                by_cases hx : x ∈ E_R <;> simp [indicator, hx, Real.abs_cos_le_one])), h2, h1, sub_self]
        have hnn : 0 ≤ᵐ[P] E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) :=
          Eventually.of_forall fun x => by
            by_cases hx : x ∈ E_R
            · rw [indicator_of_mem hx]; linarith [Real.cos_le_one (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))]
            · rw [indicator_of_notMem hx]
        have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn
          (Integrable.of_bound (((aestronglyMeasurable_const).sub
              (Real.continuous_cos.measurable.comp_aemeasurable hdiff_m).aestronglyMeasurable).indicator hER_m) 2
            (Eventually.of_forall fun x => by
              by_cases hx : x ∈ E_R
              · rw [indicator_of_mem hx, Real.norm_eq_abs]
                have := Real.abs_cos_le_one (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))
                rw [abs_le] at this ⊢; constructor <;> linarith
              · rw [indicator_of_notMem hx]; norm_num))).1 hre_zero
        filter_upwards [h0, hV_ae] with x hx hVx hle
        have hxE : x ∈ E_R := by change V_ver x ≤ (R : ℝ); rwa [hVx]
        rw [indicator_of_mem hxE] at hx; linarith
      filter_upwards [ae_all_iff.2 hcut_ae] with x hx _ _
      obtain ⟨R, hR⟩ := exists_nat_ge (greenCov (points (A_i x)) φ_b φ_b)
      have hcos1 := hx R hR
      have hexp1 : Complex.exp ((M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I, hcos1]
        have hsin : Real.sin (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) = 0 := by
          nlinarith [Real.sin_sq_add_cos_sq (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))]
        simp [hsin]
      obtain ⟨n_φ, hn_φ⟩ := Complex.exp_eq_one_iff.1 hexp1
      refine ⟨n_φ, ?_⟩
      have := congrArg Complex.im hn_φ; simp at this; linarith
    -- Helper: evaluate `M_ent (Φ_ent x) φ_mv` and `M_i x φ_b` on `meanTest` via `integral_meanTest_top`!
    have he_gen : ∀ᵐ x ∂P, (e x).generated :=
      ae_of_ae_map he_law.1 (he_law.2.symm ▸ (N24_5.isEntrance hp).2.2.1.mono fun y hy T => (hy.2 T).1)
    let Q_pt : ℚ × ℚ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hmean_eval : ∀ (x : Ω) (w₀ : ℂ) (δ : ℝ) (hδ : 0 < δ),
        HarmonicDist (M_i x) (points (A_i x)) →
        (∃ n_e : ℤ, Represents (M_ent (Φ_ent x)) ((e x).outside (q_i : ℝ))
          (fun w => (e x).mean p (q_i : ℝ) w + (n_e : ℝ) * p.r)) →
        IsOpen ((e x).outside (q_i : ℝ)) →
        Harmonic ((e x).outside (q_i : ℝ)) ((e x).mean p (q_i : ℝ)) →
        Metric.closedBall w₀ δ ⊆ points (A_i x) →
        Metric.closedBall (w₀ - z i) δ ⊆ (e x).outside (q_i : ℝ) →
        let φ := N25_5BankProbe.meanTest (V := ⊤) w₀ hδ (fun _ _ => trivial)
        let φ_b : Test b.U := hUtop.symm ▸ φ
        let φ_mv : Test ⊤ := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
          φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩
        M_i x φ_b = hvalue (M_i x) w₀ ∧
        ∀ n_e : ℤ, Represents (M_ent (Φ_ent x)) ((e x).outside (q_i : ℝ))
          (fun w => (e x).mean p (q_i : ℝ) w + (n_e : ℝ) * p.r) →
          M_ent (Φ_ent x) φ_mv = (e x).mean p (q_i : ℝ) (w₀ - z i) + (n_e : ℝ) * p.r := by
      intro x w₀ δ hδ hMh _ hO_open hh_e hB_A hB_out φ φ_b φ_mv
      constructor
      · obtain ⟨g_i, hg_i, hr_i⟩ := hMh
        have hsupp_b : tsupport φ_b ⊆ points (A_i x) := by
          subst hUtop; exact (N25_5BankProbe.tsupport_meanTest _ hδ _).trans hB_A
        rw [hr_i φ_b hsupp_b, N26_2.hvalue_eq (A_i x).isOpen (fun _ hw => hw.1) hg_i hr_i
          (hB_A (Metric.mem_closedBall_self hδ.le))]
        subst hUtop
        exact integral_meanTest_top hg_i w₀ hδ hB_A
      · intro n_e hrep_e
        have hmv_eq : (φ_mv : ℂ → ℝ) = (N25_5BankProbe.meanTest (V := ⊤) (w₀ - z i) hδ (fun _ _ => trivial) : ℂ → ℝ) := by
          funext w; simp [φ_mv, φ, N25_5BankProbe.meanTest, sub_sub_eq_add_sub, add_sub_right_comm]
        have hsupp_mv : tsupport φ_mv ⊆ (e x).outside (q_i : ℝ) := by
          rw [show tsupport (φ_mv : ℂ → ℝ) = tsupport (N25_5BankProbe.meanTest (V := ⊤) (w₀ - z i) hδ (fun _ _ => trivial) : ℂ → ℝ)
            from congrArg tsupport hmv_eq]
          exact (N25_5BankProbe.tsupport_meanTest _ hδ _).trans hB_out
        rw [hrep_e φ_mv hsupp_mv, hmv_eq]
        let O_out : Window := ⟨(e x).outside (q_i : ℝ), hO_open⟩
        exact integral_meanTest_top (O := O_out)
          (fun w hw => (hh_e w hw).add (analyticAt_const.harmonicAt_re)) (w₀ - z i) hδ hB_out
    have hmean_pin_pair : ∀ (p₁ p₂ : ℚ × ℚ) (d₁ d₂ : ℚ) (t : ℚ), 0 < (d₁ : ℝ) → 0 < (d₂ : ℝ) →
        ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          Metric.closedBall (Q_pt p₁) (d₁ : ℝ) ⊆ points (A_i x) →
          Metric.closedBall (Q_pt p₂) (d₂ : ℝ) ⊆ points (A_i x) →
          Metric.closedBall (Q_pt p₁ - z i) (d₁ : ℝ) ⊆ (e x).outside (q_i : ℝ) →
          Metric.closedBall (Q_pt p₂ - z i) (d₂ : ℝ) ⊆ (e x).outside (q_i : ℝ) →
          Harmonic ((e x).outside (q_i : ℝ)) ((e x).mean p (q_i : ℝ)) →
          ∃ n_φ : ℤ,
            (t : ℝ) * (((e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) - (e x).mean p (q_i : ℝ) (Q_pt p₂ - z i)) -
              (hvalue (M_i x) (Q_pt p₁) - hvalue (M_i x) (Q_pt p₂))) = (n_φ : ℝ) * (2 * π) := by
      intro p₁ p₂ d₁ d₂ t hd₁ hd₂
      let φ₁ := N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₁) hd₁ (fun _ _ => trivial)
      let φ₂ := N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₂) hd₂ (fun _ _ => trivial)
      let φ_diff : Test ⊤ := (t : ℝ) • (φ₁ - φ₂)
      have hmass1 : mass φ₁ = 1 := by
        simpa [mass] using N25_5BankProbe.integral_meanTest (V := ⊤) (g := fun _ => (1 : ℝ))
          (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ))).harmonicOnNhd_re (Q_pt p₁) hd₁ (fun _ _ => trivial)
      have hmass2 : mass φ₂ = 1 := by
        simpa [mass] using N25_5BankProbe.integral_meanTest (V := ⊤) (g := fun _ => (1 : ℝ))
          (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ))).harmonicOnNhd_re (Q_pt p₂) hd₂ (fun _ _ => trivial)
      have hmass0 : mass φ_diff = 0 := by
        change ∫ z, (t : ℝ) * (φ₁ z - φ₂ z) = 0
        rw [integral_const_mul, integral_sub φ₁.integrable φ₂.integrable]
        change (t : ℝ) * (mass φ₁ - mass φ₂) = 0
        rw [hmass1, hmass2, sub_self, mul_zero]
      have hres0 : resonant (period k) φ_diff := ⟨0, by simp [hmass0]⟩
      filter_upwards [hcos_pin φ_diff hres0, he_rep, he_gen, hGM_i.2.2.2.1] with x hx hrep hgen hMh hq_lt hB₁ hB₂ hBo₁ hBo₂ hh_e
      obtain ⟨_, n_e, hrep_e⟩ := hrep
      have hO_open : IsOpen ((e x).outside (q_i : ℝ)) :=
        (isCompact_trace_of_geometricTo (hgen (q_i : ℝ)) le_rfl).isClosed.isOpen_compl
      have hsupp : tsupport φ_diff ⊆ points (A_i x) := fun w hw => by
        have := (tsupport_smul_subset_right (t : ℝ) (φ₁ - φ₂)).trans (tsupport_sub φ₁ φ₂) hw
        rcases this with h1 | h2
        · exact hB₁ (N25_5BankProbe.tsupport_meanTest _ hd₁ _ h1)
        · exact hB₂ (N25_5BankProbe.tsupport_meanTest _ hd₂ _ h2)
      obtain ⟨n_φ, hn⟩ := hx hq_lt hsupp
      have he1 := hmean_eval x (Q_pt p₁) (d₁ : ℝ) hd₁ hMh ⟨n_e, hrep_e⟩ hO_open hh_e hB₁ hBo₁
      have he2 := hmean_eval x (Q_pt p₂) (d₂ : ℝ) hd₂ hMh ⟨n_e, hrep_e⟩ hO_open hh_e hB₂ hBo₂
      have hMi_diff : M_i x (hUtop.symm ▸ φ_diff) = (t : ℝ) * (hvalue (M_i x) (Q_pt p₁) - hvalue (M_i x) (Q_pt p₂)) := by
        subst hUtop
        change M_i x ((t : ℝ) • (φ₁ - φ₂)) = _
        rw [map_smul, map_sub, smul_eq_mul, he1.1, he2.1]
      have hMent_diff : M_ent (Φ_ent x) ⟨fun w => φ_diff (w + z i),
            φ_diff.contDiff.comp (contDiff_id.add contDiff_const),
            φ_diff.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ =
          (t : ℝ) * ((e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) - (e x).mean p (q_i : ℝ) (Q_pt p₂ - z i)) := by
        have hlin : (⟨fun w => φ_diff (w + z i), φ_diff.contDiff.comp (contDiff_id.add contDiff_const),
            φ_diff.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ : Test ⊤) =
            (t : ℝ) • ((⟨fun w => φ₁ (w + z i), φ₁.contDiff.comp (contDiff_id.add contDiff_const),
              φ₁.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ : Test ⊤) -
              (⟨fun w => φ₂ (w + z i), φ₂.contDiff.comp (contDiff_id.add contDiff_const),
              φ₂.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ : Test ⊤)) := by
          ext w; rfl
        rw [hlin, map_smul, map_sub, smul_eq_mul, he1.2 n_e hrep_e, he2.2 n_e hrep_e]; ring
      rw [hMent_diff, hMi_diff, hmass0, mul_zero, add_zero] at hn
      refine ⟨n_φ, ?_⟩
      linarith
    have hmean_pin_one : ∀ (p₀ : ℚ × ℚ) (d₀ : ℚ), 0 < (d₀ : ℝ) →
        ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          Metric.closedBall (Q_pt p₀) (d₀ : ℝ) ⊆ points (A_i x) →
          Metric.closedBall (Q_pt p₀ - z i) (d₀ : ℝ) ⊆ (e x).outside (q_i : ℝ) →
          Harmonic ((e x).outside (q_i : ℝ)) ((e x).mean p (q_i : ℝ)) →
          ∃ n₀ : ℤ, hvalue (M_i x) (Q_pt p₀) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₀ - z i) =
            (n₀ : ℝ) * period k := by
      intro p₀ d₀ hd₀
      let φ_base := N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₀) hd₀ (fun _ _ => trivial)
      let φ₀ := (2 * π / period k) • φ_base
      have hmass_m : mass φ_base = 1 := by
        simpa [mass] using N25_5BankProbe.integral_meanTest (V := ⊤) (g := fun _ => (1 : ℝ))
          (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ))).harmonicOnNhd_re (Q_pt p₀) hd₀ (fun _ _ => trivial)
      have hmass_0 : mass φ₀ = 2 * π / period k := by
        change ∫ z, (2 * π / period k) * φ_base z = _
        rw [integral_const_mul]; change (2 * π / period k) * mass φ_base = _; rw [hmass_m, mul_one]
      have hres₀ : resonant (period k) φ₀ := ⟨1, by
        rw [hmass_0, mul_div_cancel₀ _ hper_pos.ne', one_mul]⟩
      filter_upwards [hcos_pin φ₀ hres₀, he_rep, he_gen, hGM_i.2.2.2.1] with x hx hrep hgen hMh hq_lt hB₀ hBo₀ hh_e
      obtain ⟨_, n_e, hrep_e⟩ := hrep
      have hO_open : IsOpen ((e x).outside (q_i : ℝ)) :=
        (isCompact_trace_of_geometricTo (hgen (q_i : ℝ)) le_rfl).isClosed.isOpen_compl
      have hsupp : tsupport φ₀ ⊆ points (A_i x) :=
        (tsupport_smul_subset_right _ _).trans ((N25_5BankProbe.tsupport_meanTest _ hd₀ _).trans hB₀)
      obtain ⟨n_φ, hn⟩ := hx hq_lt hsupp
      have he0 := hmean_eval x (Q_pt p₀) (d₀ : ℝ) hd₀ hMh ⟨n_e, hrep_e⟩ hO_open hh_e hB₀ hBo₀
      have hMi_0 : M_i x (hUtop.symm ▸ φ₀) = (2 * π / period k) * hvalue (M_i x) (Q_pt p₀) := by
        subst hUtop
        change M_i x ((2 * π / period k) • φ_base) = _
        rw [map_smul, smul_eq_mul, he0.1]
      have hMent_0 : M_ent (Φ_ent x) ⟨fun w => φ₀ (w + z i),
            φ₀.contDiff.comp (contDiff_id.add contDiff_const),
            φ₀.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ =
          (2 * π / period k) * ((e x).mean p (q_i : ℝ) (Q_pt p₀ - z i) + (n_e : ℝ) * p.r) := by
        have hlin : (⟨fun w => φ₀ (w + z i), φ₀.contDiff.comp (contDiff_id.add contDiff_const),
            φ₀.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ : Test ⊤) =
            (2 * π / period k) • (⟨fun w => φ_base (w + z i), φ_base.contDiff.comp (contDiff_id.add contDiff_const),
              φ_base.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun _ _ => mem_univ _⟩ : Test ⊤) := by
          ext w; rfl
        rw [hlin, map_smul, smul_eq_mul, he0.2 n_e hrep_e]
      rw [hMent_0, hMi_0, hmass_0, hpr_eq] at hn
      refine ⟨n_e - n_φ, ?_⟩
      have hfac : (2 * π / period k) ≠ 0 := div_ne_zero (by positivity) hper_pos.ne'
      have hmul : (2 * π / period k) * (hvalue (M_i x) (Q_pt p₀) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₀ - z i)) =
          (2 * π / period k) * (((n_e - n_φ : ℤ) : ℝ) * period k) := by
        push_cast; field_simp [hper_pos.ne'] at hn ⊢; linarith
      exact mul_left_cancel₀ hfac hmul
    have hall_pair := ae_all_iff.2 fun p₁ => ae_all_iff.2 fun p₂ => ae_all_iff.2 fun d₁ =>
      ae_all_iff.2 fun d₂ => ae_all_iff.2 fun t => ae_all_iff.2 fun hd₁ => ae_all_iff.2 fun hd₂ =>
        hmean_pin_pair p₁ p₂ d₁ d₂ t hd₁ hd₂
    have hall_one := ae_all_iff.2 fun p₀ => ae_all_iff.2 fun d₀ => ae_all_iff.2 fun hd₀ =>
      hmean_pin_one p₀ d₀ hd₀
    -- Combine `hall_pair` + `hall_one` to define the pointwise integer shift `n_glob_fn x` on `E_cut`,
    -- and then pin `n_glob_fn x = j_e_fn x` via `ae_plane_mean_shift_eq_index`!
    let E_cut : Set Ω := {x | (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i}
    let j_e_fn : Ω → ℤ := fun x =>
      if h : ∃ j : ℤ, ((e x).addIndex j).aligned p (moveField ⊤ (z i) (θ i * chi k) (h x)) ∧
          γ x i = ((e x).addIndex j).sequence then Classical.choose h else 0
    have hje_spec : ∀ᵐ x ∂P, ((e x).addIndex (j_e_fn x)).aligned p (moveField ⊤ (z i) (θ i * chi k) (h x)) ∧
        γ x i = ((e x).addIndex (j_e_fn x)).sequence := by
      filter_upwards [he_ae] with x hx
      simpa only [j_e_fn, dif_pos hx] using Classical.choose_spec hx
    have hconst_ex : ∀ᵐ x ∂P, x ∈ E_cut →
        (e x).generated ∧ (e x).normalized ∧
        points (A_i x) = (fun w => w + z i) '' (e x).outside (q_i : ℝ) ∧
        ∃ n₀ : ℤ, ∀ w ∈ (e x).exterior (q_i : ℝ),
          hvalue (M_i x) (w + z i) + θ i * chi k - (e x).extMean p (q_i : ℝ) w = (n₀ : ℝ) * p.r := by
      filter_upwards [hall_pair, hall_one, hje_spec, he_rep, he_gen,
        ae_of_ae_map he_law.1 (he_law.2.symm ▸ (N24_5.isEntrance hp).2.2.1), hGM_i.2.2.2.1] with
          x hpair hone ⟨_, hγ_seq⟩ ⟨hhasB, _⟩ hgen hcan hMh_i hq_lt
      have hh_e : Harmonic ((e x).outside (q_i : ℝ)) ((e x).mean p (q_i : ℝ)) := hhasB.1
      have hAi_eq : points (A_i x) = (fun w => w + z i) '' (e x).outside (q_i : ℝ) := by
        subst hUtop; ext w
        simp only [A_i, Schedule.outside, Schedule.union, cappedOneCut, Request.seen, RayCut.pointsSeen,
          Ray.front, Ray.atClock, PlaneRay.outside, mem_image, mem_compl_iff]
        -- `w ∈ points (A_i x) ↔ w - z i ∉ (e x).trace q_i` since `q_i < endTime m_i`!
        have htr_eq : (fun u => u + z i) '' (e x).trace (q_i : ℝ) =
            closure (⋃ j : Fin 1, Request.seen (cappedOneCut ⊤ z i m_i (q_i : ℝ) (γ x) j) ⊤ z (γ x)) := by
          have hcl_tr : IsClosed ((fun u => u + z i) '' (e x).trace (q_i : ℝ)) :=
            ((isCompact_trace_of_geometricTo (hgen (q_i : ℝ)) le_rfl).image (continuous_id.add continuous_const)).isClosed
          rw [← hcl_tr.closure_eq]; congr 1; ext y
          simp only [mem_iUnion, cappedOneCut, Request.seen, RayCut.pointsSeen, Ray.front, Ray.atClock,
            Fin.exists_fin_one, min_eq_left hq_lt.le, hγ_seq, mem_image]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u, hu, rfl⟩
          · rintro ⟨u, hu, rfl⟩
            exact ⟨u, hu, rfl⟩
        constructor
        · intro hw
          refine ⟨w - z i, fun htr => hw.2 ⟨trivial, htr_eq ▸ ⟨w - z i, htr, by ring⟩⟩, by ring⟩
        · rintro ⟨u, hu, rfl⟩
          refine ⟨trivial, fun hmem => hu ?_⟩
          rw [← htr_eq] at hmem; obtain ⟨v, hv, heq⟩ := hmem.2
          exact (add_right_cancel heq) ▸ hv
      have hdom_shift : ∀ w, w ∈ points (A_i x) → w - z i ∈ (e x).outside (q_i : ℝ) := fun w hw => by
        rw [hAi_eq] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
      have hK_cpt := isCompact_trace_of_geometricTo (hgen (q_i : ℝ)) le_rfl
      obtain ⟨R_tr, hR_tr⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℂ)
      have hpt_out : ((|R_tr| + 2 : ℝ) : ℂ) + z i ∈ points (A_i x) := by
        rw [hAi_eq]; refine ⟨((|R_tr| + 2 : ℝ) : ℂ), fun htr => ?_, rfl⟩
        have h1 := Metric.mem_closedBall.1 (hR_tr htr)
        simp [dist_zero_right, abs_of_pos (by positivity : (0 : ℝ) < |R_tr| + 2)] at h1
        linarith [le_abs_self R_tr]
      obtain ⟨px, py, d₀, hd₀, _, hB₀⟩ := exists_rat_ball_subset (A_i x).isOpen hpt_out
      have hB₀_cl : Metric.closedBall (Q_pt (px, py)) (d₀ / 2 : ℚ) ⊆ points (A_i x) :=
        (Metric.closedBall_subset_ball (by push_cast; linarith)).trans hB₀
      have hB₀_out : Metric.closedBall (Q_pt (px, py) - z i) (d₀ / 2 : ℚ) ⊆ (e x).outside (q_i : ℝ) := fun w hw => by
        have hw' : w + z i ∈ Metric.closedBall (Q_pt (px, py)) (d₀ / 2 : ℚ) := by
          simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm] using hw
        simpa using hdom_shift (w + z i) (hB₀_cl hw')
      obtain ⟨n₀, hn₀⟩ := hone (px, py) (d₀ / 2) (by push_cast; linarith) hq_lt hB₀_cl hB₀_out hh_e
      refine ⟨hgen, hcan.1, hAi_eq, n₀, fun w hw_ext => ?_⟩
      have hw_Ai : w + z i ∈ points (A_i x) := by
        rw [hAi_eq]; exact ⟨w, fun htr => (connectedComponentIn_subset _ _ hw_ext).2 ⟨_, htr, rfl⟩, rfl⟩
      have hrat_eq : ∀ (p₁ : ℚ × ℚ) (d₁ : ℚ), 0 < (d₁ : ℝ) →
          Metric.closedBall (Q_pt p₁) (d₁ : ℝ) ⊆ points (A_i x) →
          hvalue (M_i x) (Q_pt p₁) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) =
            (n₀ : ℝ) * period k := fun p₁ d₁ hd₁ hB₁ => by
        have hBo₁ : Metric.closedBall (Q_pt p₁ - z i) (d₁ : ℝ) ⊆ (e x).outside (q_i : ℝ) := fun y hy => by
          have hy' : y + z i ∈ Metric.closedBall (Q_pt p₁) (d₁ : ℝ) := by
            simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm] using hy
          simpa using hdom_shift (y + z i) (hB₁ hy')
        set diff := ((e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) - (e x).mean p (q_i : ℝ) (Q_pt (px, py) - z i)) -
          (hvalue (M_i x) (Q_pt p₁) - hvalue (M_i x) (Q_pt (px, py)))
        have hdiff0 : diff = 0 := by
          by_contra hne
          obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show (0 : ℝ) < π / |diff| by positivity)
          obtain ⟨n_t, hnt⟩ := hpair p₁ (px, py) d₁ (d₀ / 2) t hd₁ (by push_cast; linarith) hq_lt hB₁ hB₀_cl hBo₁ hB₀_out hh_e
          have habs : |(t : ℝ) * diff| = |(n_t : ℝ)| * (2 * π) := by
            rw [hnt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          have hpos_a : 0 < |(t : ℝ) * diff| := abs_pos.2 (mul_ne_zero ht1.ne' hne)
          have hlt_a : |(t : ℝ) * diff| < π := by
            rw [abs_mul, abs_of_pos ht1]; exact (lt_div_iff₀ (abs_pos.2 hne)).1 ht2
          have hnt_ne : n_t ≠ 0 := fun h0 => by rw [h0] at habs; simp at habs; linarith
          have hnt_ge : (1 : ℝ) ≤ |(n_t : ℝ)| := by exact_mod_cast Int.one_le_abs hnt_ne
          nlinarith [Real.pi_pos]
        linarith [hn₀]
      obtain ⟨r_w, hr_w, hBw⟩ := Metric.isOpen_iff.1 (A_i x).isOpen (w + z i) hw_Ai
      obtain ⟨d_q, hd_q0, hd_q1⟩ := exists_rat_btwn (show (0 : ℝ) < r_w / 4 by positivity)
      have hex_seq : ∀ n : ℕ, ∃ p_n : ℚ × ℚ, dist (Q_pt p_n) (w + z i) < min (r_w / 2) (1 / ((n : ℝ) + 1)) := fun n => by
        let ε_n := min (r_w / 2) (1 / ((n : ℝ) + 1))
        have hε_n : 0 < ε_n := lt_min (half_pos hr_w) (by positivity)
        obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show (w + z i).re - ε_n / 2 < (w + z i).re + ε_n / 2 by linarith)
        obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show (w + z i).im - ε_n / 2 < (w + z i).im + ε_n / 2 by linarith)
        refine ⟨(qx, qy), ?_⟩
        rw [dist_eq_norm]
        have hle := Complex.norm_le_abs_re_add_abs_im (Q_pt (qx, qy) - (w + z i))
        have hre : |(Q_pt (qx, qy) - (w + z i)).re| < ε_n / 2 := by simp [Q_pt]; rw [abs_lt]; constructor <;> linarith
        have him : |(Q_pt (qx, qy) - (w + z i)).im| < ε_n / 2 := by simp [Q_pt]; rw [abs_lt]; constructor <;> linarith
        linarith
      choose seq hseq using hex_seq
      have hseq_lim : Tendsto (fun n => Q_pt (seq n)) atTop (𝓝 (w + z i)) :=
        Metric.tendsto_nhds.2 fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine eventually_atTop.2 ⟨N, fun n hn => (hseq n).trans_le ((min_le_right _ _).trans ?_)⟩
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          have := (div_lt_iff₀ hε).1 hN; nlinarith
      have hseq_val : ∀ n, hvalue (M_i x) (Q_pt (seq n)) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt (seq n) - z i) =
          (n₀ : ℝ) * period k := fun n => by
        refine hrat_eq (seq n) d_q hd_q0 fun y hy => hBw ?_
        rw [Metric.mem_ball]
        have := dist_triangle y (Q_pt (seq n)) (w + z i)
        linarith [Metric.mem_closedBall.1 hy, (hseq n).trans_le (min_le_left _ _), hd_q1]
      have hcont_at : ContinuousAt (fun u => hvalue (M_i x) u + θ i * chi k - (e x).mean p (q_i : ℝ) (u - z i)) (w + z i) := by
        obtain ⟨g_i, hg_i, hr_i⟩ := hMh_i
        have h1 : ContinuousAt (hvalue (M_i x)) (w + z i) :=
          ((hg_i (w + z i) hw_Ai).1.continuousAt).congr
            (Filter.eventually_of_mem ((A_i x).isOpen.mem_nhds hw_Ai) fun u hu =>
              (N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1) hg_i hr_i hu).symm)
        have h2 : ContinuousAt (fun u => (e x).mean p (q_i : ℝ) (u - z i)) (w + z i) :=
          (hh_e w (by simpa using hdom_shift (w + z i) hw_Ai)).1.continuousAt.comp (continuousAt_id.sub continuousAt_const)
        exact (h1.add continuousAt_const).sub h2
      have hval_lim : hvalue (M_i x) (w + z i) + θ i * chi k - (e x).mean p (q_i : ℝ) w = (n₀ : ℝ) * period k := by
        have h1 := hcont_at.tendsto.comp hseq_lim
        simp only [add_sub_cancel_right] at h1
        have h2 : Tendsto (fun n => hvalue (M_i x) (Q_pt (seq n)) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt (seq n) - z i))
            atTop (𝓝 ((n₀ : ℝ) * period k)) := by simp_rw [hseq_val]; exact tendsto_const_nhds
        exact tendsto_nhds_unique h1 h2
      rw [← hpr_eq] at hval_lim
      simpa only [PlaneRay.mean, if_pos hw_ext] using hval_lim
    let n_glob_fn : Ω → ℤ := fun x =>
      if h : ∃ n₀ : ℤ, ∀ w ∈ (e x).exterior (q_i : ℝ),
        hvalue (M_i x) (w + z i) + θ i * chi k - (e x).extMean p (q_i : ℝ) w = (n₀ : ℝ) * p.r
      then Classical.choose h else 0
    -- Build `G_i`-recorded opening chart `f_c x w = F (r_obs x).η ((o_of (r_obs x)).f w) + z i` for each `a_code : ℕ`
    -- via `N29_2.exists_measurable_exteriorCorrection_from_trace`!
    obtain ⟨F_ext, _, hF_ext_m, _, hF_causal, hF_eq⟩ :=
      N29_2.exists_measurable_exteriorCorrection_from_trace p (q_i : ℝ)
    have hfq_rec : ∀ (a_code : ℕ),
        let a_o := N29_2.code a_code
        let W_c := hCap (2 * N29_2.radius a_o)
        ∃ f_c : Ω → ℂ → ℂ, Recorded P G_i f_c ∧
          (∀ᵐ x ∂P, DifferentiableOn ℂ (f_c x) (points W_c) ∧ InjOn (f_c x) (points W_c) ∧
            MapsTo (f_c x) (points W_c) (points b.U)) ∧
          (∀ᵐ x ∂P, x ∈ E_cut → N29_1.cutOpeningCode p (e x) (q_i : ℝ) = a_o →
            ∀ w ∈ points W_c, f_c x w = localCoord ((e x).inv (q_i : ℝ)) ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w) + z i) := by
      intro a_code a_o W_c
      let dflt1 : Fin 2 × RayCut × Bool × Ray := (i, .cut 0, true, default)
      have hopt : Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD dflt1) := by
        intro s hs
        have heq : (fun o : Option _ => o.getD dflt1) ⁻¹' s = (if dflt1 ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
          ext o; cases o <;> simp
        rw [heq]; refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
        split_ifs; exact N25_1.measurableSet_option_none; exact MeasurableSet.empty
      let ray0_of : Reports 2 → PlaneRay := fun L => N20_0.planeContinuous (((L[0]?).getD dflt1).2.2.2 m_i)
      have hray0_m : Measurable ray0_of :=
        N20_0.measurable_planeContinuous.comp
          ((measurable_pi_apply m_i).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
            (hopt.comp (N25_1.measurable_list_getElem? 0))))
      let cut0_of : Reports 2 → ℝ := fun L => N25_1.cutTimeOrZero (((L[0]?).getD dflt1).2.1)
      have hcut0_m : Measurable cut0_of :=
        N25_1.measurable_cutTimeOrZero.comp ((measurable_fst.comp measurable_snd).comp
          (hopt.comp (N25_1.measurable_list_getElem? 0)))
      have hZi_aem : AEMeasurable Z_i P :=
        N25_1.aemeasurable_schedule_record hf.2.2.2.1.1
          (cappedOneCut_adapted i m_i (q_i : ℝ) hf.2.2.2.1.1 hcont_all hcons_all).1
          (hcont_all.mono fun x hx j r => (hx j r).1) .all
      obtain ⟨Z_i_ver, hZi_m, hZi_ae⟩ := hZi_aem
      let r_obs : Ω → PlaneRay := ray0_of ∘ Z_i_ver
      have hr_obs_m : Measurable[G_i] r_obs := fun B hBm =>
        MeasurableSpace.measurableSet_generateFrom
          ⟨(hray0_m.comp hZi_m) hBm, ⟨Z_i ⁻¹' (ray0_of ⁻¹' B), ⟨ray0_of ⁻¹' B, hray0_m hBm, rfl⟩,
            hZi_ae.mono fun x hx => by simp [hx]⟩⟩
      let o_of : PlaneRay → Opening := fun r =>
        PlaneTurn.before (r.w (q_i : ℝ)) (r.v (q_i : ℝ)) p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o)
      let w_of : PlaneRay → ℝ := fun r => r.w (q_i : ℝ)
      let v_of : PlaneRay → ℝ := fun r => r.v (q_i : ℝ)
      have hfrac_m : Measurable fracTurn := by
        have : fracTurn = fun x : ℝ => x - (⌊x / fullTurn⌋ : ℝ) * fullTurn := funext fun x => by unfold fracTurn fullTurn; ring
        rw [this]; exact measurable_id.sub ((Int.measurable_cast.comp (Int.measurable_floor.comp (measurable_id.div_const _))).mul_const _)
      have hw_m : Measurable (fun r => w_of (N20_0.planeContinuous r)) := by
        have hU_m := (N20_0.measurable_planeEval N20_0.measurable_planeContinuous
          (fun _ => N20_0.planeContinuous_cont _) measurable_const (s := fun _ => (q_i : ℝ))).1
        exact (hfrac_m.comp hU_m).neg
      have hv_m : Measurable (fun r => v_of (N20_0.planeContinuous r)) := by
        have hX_m := (N20_0.measurable_planeEval N20_0.measurable_planeContinuous
          (fun _ => N20_0.planeContinuous_cont _) measurable_const (s := fun _ => (q_i : ℝ))).2.1
        exact hw_m.sub hX_m
      let E_act : Set Ω := {x | cut0_of (Z_i_ver x) = (q_i : ℝ) ∧
        N29_2.code (N29_2.openingCodeIndex p.ρ (w_of (r_obs x)) (v_of (r_obs x))) = a_o}
      have hE_act_m : MeasurableSet[G_i] E_act := by
        letI := G_i
        have hcut_gi : Measurable[G_i] (cut0_of ∘ Z_i_ver) := fun B hBm =>
          MeasurableSpace.measurableSet_generateFrom
            ⟨(hcut0_m.comp hZi_m) hBm, ⟨Z_i ⁻¹' (cut0_of ⁻¹' B), ⟨cut0_of ⁻¹' B, hcut0_m hBm, rfl⟩,
              hZi_ae.mono fun x hx => by simp [hx]⟩⟩
        have hw_gi : Measurable[G_i] (fun x => w_of (r_obs x)) := by
          have : (fun x => w_of (r_obs x)) = (fun r => w_of (N20_0.planeContinuous r)) ∘ r_obs :=
            funext fun x => by simp [r_obs, ray0_of, N20_0.planeContinuous, N20_0.planeContinuous_cont]
          rw [this]; exact hw_m.comp hr_obs_m
        have hv_gi : Measurable[G_i] (fun x => v_of (r_obs x)) := by
          have : (fun x => v_of (r_obs x)) = (fun r => v_of (N20_0.planeContinuous r)) ∘ r_obs :=
            funext fun x => by simp [r_obs, ray0_of, N20_0.planeContinuous, N20_0.planeContinuous_cont]
          rw [this]; exact hv_m.comp hr_obs_m
        have hcode_m : Measurable N29_2.code := measurable_of_countable N29_2.code
        exact (measurableSet_eq_fun hcut_gi measurable_const).inter
          (measurableSet_eq_fun (hcode_m.comp ((N29_2.measurable_openingCodeIndex p.ρ).comp (hw_gi.prodMk hv_gi))) measurable_const)
      -- Countable-`ℤ` dyadic approximation of `w_of (r_obs x)` so `F_ext` only evaluates at countably many points!
      let o_of_w : ℝ → Opening := fun w_ang =>
        PlaneTurn.before w_ang (w_ang - 1) p.ρ (N29_2.target a_o) (N29_2.radius a_o) (N29_2.anchor a_o)
      let k_dyad : ℕ → Ω → ℤ := fun n x => ⌊((2 : ℝ) ^ n) * w_of (r_obs x)⌋
      let f_dyad : ℕ → Ω → ℂ → ℂ := fun n x w =>
        F_ext (r_obs x).η ((o_of_w ((k_dyad n x : ℝ) / ((2 : ℝ) ^ n))).f w) + z i
      let f_lim : Ω → ℂ → ℂ := fun x w =>
        ((limsup (fun n => (f_dyad n x w).re) atTop : ℝ) : ℂ) +
        ((limsup (fun n => (f_dyad n x w).im) atTop : ℝ) : ℂ) * Complex.I
      let f_c : Ω → ℂ → ℂ := fun x w => if x ∈ E_act then f_lim x w else w
      have hfc_m : Measurable[G_i] f_c := by
        letI := G_i
        have hw_gi : Measurable[G_i] (fun x => w_of (r_obs x)) := by
          have : (fun x => w_of (r_obs x)) = (fun r => w_of (N20_0.planeContinuous r)) ∘ r_obs :=
            funext fun x => by simp [r_obs, ray0_of, N20_0.planeContinuous, N20_0.planeContinuous_cont]
          rw [this]; exact hw_m.comp hr_obs_m
        have hη_m : Measurable[G_i] (fun x => (r_obs x).η) := N20_0.measurable_planeη.comp hr_obs_m
        have hf_dyad_m : ∀ (n : ℕ) (w : ℂ), Measurable[G_i] (fun x => f_dyad n x w) := fun n w => by
          have hk_m : Measurable[G_i] (k_dyad n) := Int.measurable_floor.comp (measurable_const.mul hw_gi)
          have hF_m : Measurable[G_i] (fun x => F_ext (r_obs x).η ((o_of_w ((k_dyad n x : ℝ) / ((2 : ℝ) ^ n))).f w)) := by
            intro S hSm
            have heq : (fun x => F_ext (r_obs x).η ((o_of_w ((k_dyad n x : ℝ) / ((2 : ℝ) ^ n))).f w)) ⁻¹' S =
                ⋃ m : ℤ, {x | k_dyad n x = m} ∩
                  (fun x => F_ext (r_obs x).η ((o_of_w ((m : ℝ) / ((2 : ℝ) ^ n))).f w)) ⁻¹' S := by
              ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
              exact ⟨fun h => ⟨k_dyad n x, rfl, h⟩, fun ⟨m, hm, h⟩ => by rwa [hm]⟩
            rw [heq]
            refine MeasurableSet.iUnion fun m => (measurableSet_eq_fun hk_m measurable_const).inter ?_
            exact (((measurable_pi_apply _).comp hF_ext_m).comp hη_m) hSm
          exact hF_m.add measurable_const
        refine measurable_pi_lambda _ fun w => Measurable.ite hE_act_m ?_ measurable_const
        exact (Complex.continuous_ofReal.measurable.comp (measurable_limsup fun n =>
          Complex.continuous_re.measurable.comp (hf_dyad_m n w))).add
          ((Complex.continuous_ofReal.measurable.comp (measurable_limsup fun n =>
            Complex.continuous_im.measurable.comp (hf_dyad_m n w))).mul measurable_const)
      -- Note: for `P`-a.e. `x`, on `E_act`, `(r_obs x).η = (e x).η` on `Iic q_i`, `w_of (r_obs x) = (e x).w q_i`,
      -- `v_of (r_obs x) = (e x).v q_i`, so `F_ext (r_obs x).η ((o_of (r_obs x)).f w) + z i = localCoord ((e x).inv q_i) ((cutOpening p (e x) q_i).f w) + z i`!
      have hr_match : ∀ᵐ x ∂P, x ∈ E_act →
          EqOn (r_obs x).η (e x).η (Iic (q_i : ℝ)) ∧
          w_of (r_obs x) = (e x).w (q_i : ℝ) ∧ v_of (r_obs x) = (e x).v (q_i : ℝ) ∧
          N29_1.cutOpeningCode p (e x) (q_i : ℝ) = a_o := by
        filter_upwards [hZi_ae, hje_spec, he_gen, he_pc] with x hZx ⟨_, hγ_seq⟩ hgen hpc ⟨hcut_eq_q, hcode_eq⟩
        have hle_end : (q_i : ℝ) ≤ Ray.endTime (around b.U (z i)) (γ x i) m_i := by
          have h1 : min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i) = (q_i : ℝ) := by
            simpa [hZx, cut0_of, Z_i, Schedule.record, Request.report, cappedOneCut, N25_1.cutTimeOrZero] using hcut_eq_q
          exact min_eq_left_iff.1 h1
        have hq_le_ex : (q_i : ℝ) ≤ ((e x).addIndex (j_e_fn x)).exitTime (exhauster ⊤ m_i) := by
          simpa [Ray.endTime, hUtop, around, hγ_seq] using hle_end
        have hr_eq_def : r_obs x = (((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i) |>.absolute (q_i : ℝ)).addIndex
            (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))))) := by
          have hmin : min (q_i : ℝ) (Ray.endTime (around b.U (z i)) (γ x i) m_i) = (q_i : ℝ) := min_eq_left hle_end
          have hraw_cont : ((((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i)).absolute (q_i : ℝ)).addIndex
              (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))))) ∈ N20_0.planeCont :=
            ⟨⟨((hpc.1.1.add continuous_const).comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id) |>.add continuous_const,
              (hpc.1.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩,
             (hpc.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩
          simp only [r_obs, Function.comp_apply, hZx, ray0_of, Z_i, Schedule.record, Request.report,
            cappedOneCut, hmin, hγ_seq, List.ofFn_succ, List.ofFn_zero, List.map_cons,
            List.getElem?_cons_zero, Option.getD_some, RayCut.sample, Ray.addIndex, PlaneRay.sequence,
            N20_0.planeContinuous, hraw_cont, ↓reduceIte]
        have hη_eq : EqOn (r_obs x).η (e x).η (Iic (q_i : ℝ)) := fun u hu => by
          rw [hr_eq_def]; simp [PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitRay, min_eq_right hu,
            min_eq_right (hu.trans hq_le_ex)]
        have hw_eq : w_of (r_obs x) = (e x).w (q_i : ℝ) := by
          rw [hr_eq_def]; unfold w_of PlaneRay.w
          have hU : (((((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i)).absolute (q_i : ℝ)).addIndex
              (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)))))).U (q_i : ℝ) =
              (e x).U (q_i : ℝ) + ((j_e_fn x - Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))) : ℤ) : ℝ) * fullTurn := by
            simp [PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitRay, min_eq_right hq_le_ex]; push_cast; ring
          rw [hU]; congr 1
          exact N24_5Scale.fracTurn_congr (by rw [N21_2.cis_add]; unfold fullTurn; rw [N21_2.cis_int, mul_one])
        have hv_eq : v_of (r_obs x) = (e x).v (q_i : ℝ) := by
          unfold v_of PlaneRay.v; rw [hw_eq, hr_eq_def]
          simp [PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitRay, min_eq_right hq_le_ex]
        refine ⟨hη_eq, hw_eq, hv_eq, ?_⟩
        unfold N29_1.cutOpeningCode; rw [← hw_eq, ← hv_eq, hcode_eq]
      refine ⟨f_c, ⟨(hfc_m.mono hGi_le le_rfl).aemeasurable, fun B hBm => ⟨f_c ⁻¹' B, hfc_m hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩, ?_, ?_⟩
      · filter_upwards [hr_match, he_gen] with x hrm hgen
        by_cases hxA : x ∈ E_act
        · obtain ⟨hη_eq, hw_eq, hv_eq, hcode_eq⟩ := hrm hxA
          have hrec_e := (N24_5Ray.atTip_of_generated hgen (q_i : ℝ)).1
          have hv_o := (N29_1.cutOpening_ready hp hgen (q_i : ℝ)).1
          have ho_eq : o_of (r_obs x) = N29_1.cutOpening p (e x) (q_i : ℝ) := by
            simp only [o_of, N29_1.cutOpening, hcode_eq, ← hw_eq, ← hv_eq]; rfl
          have hof_ne0 : ∀ w ∈ points W_c, (o_of (r_obs x)).f w ≠ 0 := fun w hw => by
            rw [ho_eq]; unfold Opening.f Opening.poleImage
            have hzn : (N29_1.cutOpening p (e x) (q_i : ℝ)).z ≠ 0 := fun h => by
              have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
            have hwn : w - (N29_1.cutOpening p (e x) (q_i : ℝ)).z ≠ 0 := fun h => by
              have hw2 : ‖w‖ < 2 * (N29_1.cutOpening p (e x) (q_i : ℝ)).R := by
                simpa [W_c, N29_1.cutOpening, hcode_eq] using mem_ball_zero_iff.1 hw.2
              rw [sub_eq_zero.1 h] at hw2
              linarith [hv_o.2.1, hv_o.2.2.1, Complex.abs_im_le_norm (N29_1.cutOpening p (e x) (q_i : ℝ)).z,
                le_abs_self (N29_1.cutOpening p (e x) (q_i : ℝ)).z.im]
            exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
              (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
          have hfc_eq : EqOn (f_c x) (fun w => localCoord ((e x).inv (q_i : ℝ)) ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w) + z i) (points W_c) := fun w hw => by
            have hinv_ca : ContinuousAt (localCoord ((e x).inv (q_i : ℝ))) ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w) := by
              have h1D : (N29_1.cutOpening p (e x) (q_i : ℝ)).f w ∈ D := opening_f_maps_H hv_o hw.1
              have hne_p : (e x).inv (q_i : ℝ) (pt ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w)) ≠ pole :=
                N29_1.rd_ne_pole hrec_e h1D (ho_eq ▸ hof_ne0 w hw)
              exact (hrec_e.1.1.2.2.2 _ ⟨_, h1D, rfl⟩ hne_p).continuousAt
            have hang_lim : Tendsto (fun n : ℕ => ((k_dyad n x : ℝ) / ((2 : ℝ) ^ n))) atTop (𝓝 (w_of (r_obs x))) := by
              rw [Metric.tendsto_nhds]; intro ε hε
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
              refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
              have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
              have hfl1 : (k_dyad n x : ℝ) ≤ ((2 : ℝ) ^ n) * w_of (r_obs x) := Int.floor_le _
              have hfl2 : ((2 : ℝ) ^ n) * w_of (r_obs x) - 1 < (k_dyad n x : ℝ) := by linarith [Int.lt_floor_add_one (((2 : ℝ) ^ n) * w_of (r_obs x))]
              have hdist : |(k_dyad n x : ℝ) / ((2 : ℝ) ^ n) - w_of (r_obs x)| < 1 / ((2 : ℝ) ^ n) := by
                rw [abs_lt]; constructor
                · have := (div_lt_div_iff_of_pos_right h2p).2 hfl2; rw [sub_div, mul_div_cancel_left₀ _ h2p.ne'] at this; linarith
                · have := (div_le_div_iff_of_pos_right h2p).2 hfl1; rw [mul_div_cancel_left₀ _ h2p.ne'] at this; linarith [show (0 : ℝ) < 1 / ((2 : ℝ) ^ n) by positivity]
              have h2ge : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
              have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
              have h1 : 1 / ((2 : ℝ) ^ n) < ε := by rw [div_lt_iff₀ h2p]; have := (div_lt_iff₀ hε).1 hN; nlinarith
              exact (Real.dist_eq _ _ ▸ hdist).trans h1
            have hof_lim : Tendsto (fun n : ℕ => (o_of_w ((k_dyad n x : ℝ) / ((2 : ℝ) ^ n))).f w) atTop
                (𝓝 ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w)) := by
              have hof_eq_fn : ∀ ang : ℝ, (o_of_w ang).f w =
                  cis ang * (star (N29_2.target a_o) / N29_2.target a_o * ((w - N29_2.target a_o) / (w - star (N29_2.target a_o)))) := fun ang => by
                unfold o_of_w PlaneTurn.before Opening.f Opening.poleImage; ring
              have htarget : (N29_1.cutOpening p (e x) (q_i : ℝ)).f w = (o_of_w (w_of (r_obs x))).f w := by
                rw [← ho_eq]; unfold o_of_w o_of PlaneTurn.before Opening.f Opening.poleImage; rfl
              rw [htarget]
              simp_rw [hof_eq_fn]
              exact (N21_2.continuous_cis.continuousAt.tendsto.comp hang_lim).mul tendsto_const_nhds
            have hdyad_lim : Tendsto (fun n : ℕ => f_dyad n x w) atTop
                (𝓝 (localCoord ((e x).inv (q_i : ℝ)) ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w) + z i)) := by
              refine ((hinv_ca.tendsto.comp hof_lim).add tendsto_const_nhds).congr' ?_
              have hpunct_open : IsOpen (points punctured) := punctured.isOpen
              have hmem_p : (N29_1.cutOpening p (e x) (q_i : ℝ)).f w ∈ points punctured := by
                rw [PlaneTurn.points_punctured]; exact ⟨opening_f_maps_H hv_o hw.1, ho_eq ▸ hof_ne0 w hw⟩
              filter_upwards [hof_lim (hpunct_open.mem_nhds hmem_p)] with n hn
              dsimp only [f_dyad]; rw [(hF_causal _ _ hη_eq).1, (hF_eq (e x) hgen).1 hn]
            have hre := (Complex.continuous_re.continuousAt.tendsto.comp hdyad_lim).limsup_eq
            have him := (Complex.continuous_im.continuousAt.tendsto.comp hdyad_lim).limsup_eq
            simp only [f_c, if_pos hxA, f_lim, hre, him]
            exact Complex.re_add_im _
          refine ⟨DifferentiableOn.congr ?_ hfc_eq, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun _ _ => by rw [hUtop]; trivial⟩
          · intro w hw
            have hd_of : DifferentiableAt ℂ (N29_1.cutOpening p (e x) (q_i : ℝ)).f w :=
              (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
                have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1]).differentiableAt
            exact (((N29_1.rd_diffAt hrec_e (opening_f_maps_H hv_o hw.1) (ho_eq ▸ hof_ne0 w hw)).comp w hd_of).add
              (differentiableAt_const _)).differentiableWithinAt
          · rw [hfc_eq hw₁, hfc_eq hw₂] at heq
            have h1 := add_right_cancel heq
            have hpt : (e x).inv (q_i : ℝ) (pt ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w₁)) =
                (e x).inv (q_i : ℝ) (pt ((N29_1.cutOpening p (e x) (q_i : ℝ)).f w₂)) := by
              rw [← N4_5.pt_value' (N29_1.rd_ne_pole hrec_e (opening_f_maps_H hv_o hw₁.1) (ho_eq ▸ hof_ne0 w₁ hw₁)),
                  ← N4_5.pt_value' (N29_1.rd_ne_pole hrec_e (opening_f_maps_H hv_o hw₂.1) (ho_eq ▸ hof_ne0 w₂ hw₂))]
              exact congrArg pt h1
            exact opening_f_injOn hv_o hw₁.1 hw₂.1
              (OnePoint.coe_injective (hrec_e.1.1.2.2.1.injOn ⟨_, opening_f_maps_H hv_o hw₁.1, rfl⟩
                ⟨_, opening_f_maps_H hv_o hw₂.1, rfl⟩ hpt))
        · simp only [f_c, if_neg hxA]
          exact ⟨differentiableOn_id, injOn_id, fun _ _ => by rw [hUtop]; trivial⟩
      · filter_upwards [hr_match, hZi_ae, hje_spec, he_gen, he_pc] with x hrm hZx ⟨_, hγ_seq⟩ hgen hpc hq_lt hcode w hw
        have hxA : x ∈ E_act := by
          have hcut_q : cut0_of (Z_i_ver x) = (q_i : ℝ) := by
            simp [hZx, cut0_of, Z_i, Schedule.record, Request.report, cappedOneCut, N25_1.cutTimeOrZero, min_eq_left hq_lt.le]
          have hq_le_ex : (q_i : ℝ) ≤ ((e x).addIndex (j_e_fn x)).exitTime (exhauster ⊤ m_i) := by
            simpa [Ray.endTime, hUtop, around, hγ_seq] using hq_lt.le
          have hr_eq_def : r_obs x = (((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i) |>.absolute (q_i : ℝ)).addIndex
              (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))))) := by
            have hraw_cont : ((((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i)).absolute (q_i : ℝ)).addIndex
                (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))))) ∈ N20_0.planeCont :=
              ⟨⟨((hpc.1.1.add continuous_const).comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id) |>.add continuous_const,
                (hpc.1.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩,
               (hpc.2.comp (continuous_const.min continuous_id)).comp (continuous_const.min continuous_id)⟩
            simp only [r_obs, Function.comp_apply, hZx, ray0_of, Z_i, Schedule.record, Request.report,
              cappedOneCut, min_eq_left hq_lt.le, hγ_seq, List.ofFn_succ, List.ofFn_zero, List.map_cons,
              List.getElem?_cons_zero, Option.getD_some, RayCut.sample, Ray.addIndex, PlaneRay.sequence,
              N20_0.planeContinuous, hraw_cont, ↓reduceIte]
          have hw_eq : w_of (r_obs x) = (e x).w (q_i : ℝ) := by
            rw [hr_eq_def]; unfold w_of PlaneRay.w
            have hU : (((((e x).addIndex (j_e_fn x)).exitRay (exhauster ⊤ m_i)).absolute (q_i : ℝ)).addIndex
                (-(Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)))))).U (q_i : ℝ) =
                (e x).U (q_i : ℝ) + ((j_e_fn x - Request.origin b.U z (γ x) (List.ofFn (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))) : ℤ) : ℝ) * fullTurn := by
              simp [PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitRay, min_eq_right hq_le_ex]; push_cast; ring
            rw [hU]; congr 1
            exact N24_5Scale.fracTurn_congr (by rw [N21_2.cis_add]; unfold fullTurn; rw [N21_2.cis_int, mul_one])
          have hv_eq : v_of (r_obs x) = (e x).v (q_i : ℝ) := by
            unfold v_of PlaneRay.v; rw [hw_eq, hr_eq_def]
            simp [PlaneRay.addIndex, PlaneRay.absolute, PlaneRay.exitRay, min_eq_right hq_le_ex]
          exact ⟨hcut_q, by rw [hw_eq, hv_eq]; exact hcode⟩
        obtain ⟨hη_eq, hw_eq, hv_eq, _⟩ := hrm hxA
        have hv_o := (N29_1.cutOpening_ready hp hgen (q_i : ℝ)).1
        have ho_eq : o_of (r_obs x) = N29_1.cutOpening p (e x) (q_i : ℝ) := by
          simp only [o_of, N29_1.cutOpening, hcode, ← hw_eq, ← hv_eq]; rfl
        have hof_ne0 : (N29_1.cutOpening p (e x) (q_i : ℝ)).f w ≠ 0 := by
          unfold Opening.f Opening.poleImage
          have hzn : (N29_1.cutOpening p (e x) (q_i : ℝ)).z ≠ 0 := fun h => by
            have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1]
          have hwn : w - (N29_1.cutOpening p (e x) (q_i : ℝ)).z ≠ 0 := fun h => by
            have hw2 : ‖w‖ < 2 * (N29_1.cutOpening p (e x) (q_i : ℝ)).R := by
              simpa [W_c, N29_1.cutOpening, hcode] using mem_ball_zero_iff.1 hw.2
            rw [sub_eq_zero.1 h] at hw2
            linarith [hv_o.2.1, hv_o.2.2.1, Complex.abs_im_le_norm (N29_1.cutOpening p (e x) (q_i : ℝ)).z,
              le_abs_self (N29_1.cutOpening p (e x) (q_i : ℝ)).z.im]
          exact div_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_ne_zero.2 hzn)) hzn) hwn)
            (fun h => by have := congrArg Complex.im h; simp at this; linarith [hv_o.2.1, hv_o.2.2.1, hw.1])
        simp only [f_c, if_pos hxA, (hF_causal _ _ hη_eq).1, ho_eq]
        rw [(hF_eq (e x) hgen).1 (by rw [PlaneTurn.points_punctured]; exact ⟨opening_f_maps_H hv_o hw.1, hof_ne0⟩)]
    have hshift0 := ae_plane_mean_shift_eq_index hk hUtop hGi_le hGM_i he_law
      (j_e := j_e_fn) (n_glob := n_glob_fn) (E_cut := E_cut) (by
        filter_upwards [hconst_ex, hje_spec] with x hx ⟨halign, _⟩ hxE
        obtain ⟨hgen, hN, hAi_eq, hn_ex⟩ := hx hxE
        exact ⟨hgen, hN, halign, hAi_eq, by simpa only [n_glob_fn, dif_pos hn_ex] using Classical.choose_spec hn_ex⟩)
      hfq_rec
    filter_upwards [hodd_2i, hconst_ex, hje_spec, hshift0, hGM₂.2.2.2.1, hGM_i.2.2.2.1] with
        x h2i hcex ⟨_, hγ_seq⟩ hnj hMh₂ hMh_i hxE hq_lt hmaps hmaps_ext _ _
    obtain ⟨hgen, _, _, hn_ex⟩ := hcex hq_lt
    have hng_spec : ∀ w ∈ (e x).exterior (q_i : ℝ),
        hvalue (M_i x) (w + z i) + θ i * chi k - (e x).extMean p (q_i : ℝ) w = (n_glob_fn x : ℝ) * p.r := by
      simpa only [n_glob_fn, dif_pos hn_ex] using Classical.choose_spec hn_ex
    have hng_eq_je : n_glob_fn x = j_e_fn x := hnj hq_lt
    have h2i' := h2i hxE hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    refine ⟨ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_, ?_⟩
    · obtain ⟨u, hh, heq, hsym⟩ := h2i'
      refine ⟨u, hh, fun w hw => ?_, hsym⟩
      have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
      have hA2_le_Ai : A₂ x ≤ A_i x := by
        fin_cases i
        · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1
        · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).2
      have hw_Ai : f_1cut x w ∈ points (A_i x) := hA2_le_Ai hw_A2
      have h1 := heq hw
      rw [hvalue_sub_eq (fun _ h => h.1) hMh₂ (hMh_i.mono hA2_le_Ai) (f_1cut x w) hw_A2] at h1
      have hq_le_ex : (q_i : ℝ) ≤ ((e x).addIndex (j_e_fn x)).exitTime (exhauster ⊤ m_i) := by
        simpa [Ray.endTime, hUtop, around, hγ_seq] using hq_lt.le
      have htr_same : (γ x i m_i).trace (q_i : ℝ) = (e x).trace (q_i : ℝ) := by
        rw [hγ_seq]; ext y
        simp only [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex, PlaneRay.trace,
          mem_insert_iff, mem_image, mem_Iic]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩); left; rfl; right; exact ⟨u, hu, by simp [min_eq_right (hu.trans hq_le_ex)]⟩
        · rintro (rfl | ⟨u, hu, rfl⟩); left; rfl; right; exact ⟨u, hu, by simp [min_eq_right (hu.trans hq_le_ex)]⟩
      have hext_γ : (γ x i m_i).extMean p (q_i : ℝ) (f_1cut x w - z i) =
          (e x).extMean p (q_i : ℝ) (f_1cut x w - z i) + (j_e_fn x : ℝ) * p.r := by
        have hexit_eq : (γ x i m_i).extMean p (q_i : ℝ) (f_1cut x w - z i) =
            ((e x).addIndex (j_e_fn x)).extMean p (q_i : ℝ) (f_1cut x w - z i) := by
          unfold PlaneRay.extMean PlaneRay.lifted PlaneRay.V PlaneRay.jCoord PlaneRay.j PlaneRay.inv
            PlaneRay.chartTerm PlaneRay.extLog PlaneRay.exterior PlaneRay.domain
          have hU_e : (γ x i m_i).U (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).U (q_i : ℝ) := by
            rw [hγ_seq]; simp [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hq_le_ex]
          have hX_e : (γ x i m_i).X (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).X (q_i : ℝ) := by
            rw [hγ_seq]; simp [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hq_le_ex]
          have htr_a : (γ x i m_i).trace (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).trace (q_i : ℝ) := htr_same
          rw [hU_e, hX_e, htr_a]
        rw [hexit_eq, extMean_addIndex hp]
      have hfw_ext : f_1cut x w - z i ∈ (e x).exterior (q_i : ℝ) := by
        have hmem := hmaps_ext ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
        simpa only [PlaneRay.exterior, PlaneRay.domain, htr_same] using hmem
      have hmean_w := hng_spec (f_1cut x w - z i) hfw_ext
      simp only [sub_add_cancel] at hmean_w
      rw [hext_γ, ← hng_eq_je]
      linarith
    · refine ⟨fun _ => 0, fun _ _ => analyticAt_const.harmonicAt_re, fun w hw => ?_, fun _ _ => by simp⟩
      have hq_le_ex : (q_i : ℝ) ≤ ((e x).addIndex (j_e_fn x)).exitTime (exhauster ⊤ m_i) := by
        simpa [Ray.endTime, hUtop, around, hγ_seq] using hq_lt.le
      have htr_same : (γ x i m_i).trace (q_i : ℝ) = (e x).trace (q_i : ℝ) := by
        rw [hγ_seq]; ext y
        simp only [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, PlaneRay.addIndex, PlaneRay.trace,
          mem_insert_iff, mem_image, mem_Iic]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩); left; rfl; right; exact ⟨u, hu, by simp [min_eq_right (hu.trans hq_le_ex)]⟩
        · rintro (rfl | ⟨u, hu, rfl⟩); left; rfl; right; exact ⟨u, hu, by simp [min_eq_right (hu.trans hq_le_ex)]⟩
      have hext_γ : (γ x i m_i).extMean p (q_i : ℝ) (f_1cut x w - z i) =
          (e x).extMean p (q_i : ℝ) (f_1cut x w - z i) + (j_e_fn x : ℝ) * p.r := by
        have hexit_eq : (γ x i m_i).extMean p (q_i : ℝ) (f_1cut x w - z i) =
            ((e x).addIndex (j_e_fn x)).extMean p (q_i : ℝ) (f_1cut x w - z i) := by
          unfold PlaneRay.extMean PlaneRay.lifted PlaneRay.V PlaneRay.jCoord PlaneRay.j PlaneRay.inv
            PlaneRay.chartTerm PlaneRay.extLog PlaneRay.exterior PlaneRay.domain
          have hU_e : (γ x i m_i).U (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).U (q_i : ℝ) := by
            rw [hγ_seq]; simp [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hq_le_ex]
          have hX_e : (γ x i m_i).X (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).X (q_i : ℝ) := by
            rw [hγ_seq]; simp [PlaneRay.sequence, PlaneRay.exitRay, PlaneRay.absolute, min_eq_right hq_le_ex]
          have htr_a : (γ x i m_i).trace (q_i : ℝ) = ((e x).addIndex (j_e_fn x)).trace (q_i : ℝ) := htr_same
          rw [hU_e, hX_e, htr_a]
        rw [hexit_eq, extMean_addIndex hp]
      have hfw_ext : f_1cut x w - z i ∈ (e x).exterior (q_i : ℝ) := by
        have hmem := hmaps_ext ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
        simpa only [PlaneRay.exterior, PlaneRay.domain, htr_same] using hmem
      have hmean_w := hng_spec (f_1cut x w - z i) hfw_ext
      simp only [sub_add_cancel] at hmean_w
      rw [hext_γ, ← hng_eq_je]
      linarith
  · -- **Proper domain case (`b.U ≠ ⊤`)**: `h22` `ExitPrescription` + `IGBlueprint.n25_5` +
    -- `N22_1.exists_seam_plateau` + `N27_3BankHeights.oddAcross_grounded_sub_mean`!
    have hb_prop := hf.2.1.1.resolve_right (fun h => hUtop h.1)
    let V := around b.U (z i)
    let m_V : ℂ → ℝ := fun w => b.m (w + z i) + θ i * chi k
    have hV_prop : properData V m_V := N25_1.properData_around hb_prop (z i) (θ i * chi k)
    have hV_adm : ZBAdmissible V := LQGMetric.zbAdmissible_of_greenian hV_prop.1
    have hsamp_prop := hsamp.2.2
    rw [if_neg hUtop] at hsamp_prop
    have hexh := (ae_rayLogRegular_of_raySample hk hf.2.1 hsamp h22).1
    have hJ_pres : ExitPrescription p m_V (exhauster V m_i) (exitJoint p m_V (exhauster V m_i) V) :=
      Classical.epsilon_spec ((h22 p V m_V hp hV_prop).1 (exhauster V m_i) (hexh.1 m_i)).1.exists
    let τ_ex : PlaneRay → ℝ := fun e => min (q_i : ℝ) (e.exitTime (exhauster V m_i))
    have hτ_ex_stop : exitStop (exhauster V m_i) (exitJoint p m_V (exhauster V m_i) V) τ_ex := by
      have hexit_rec : RecordStop ((exitJoint p m_V (exhauster V m_i) V).map Prod.fst) PlaneRay.absolute
          (fun e => e.exitTime (exhauster V m_i)) :=
        N22_1.exit_time_recordStop (by
          refine ae_map_of_ae measurable_fst.aemeasurable ?_
          filter_upwards [hJ_pres.2.1] with y hy
          exact ⟨N22_1.continuous_stopped_plane hy.1 hy.2.1, hy.1⟩)
      refine ⟨⟨?_, fun t => ?_⟩, Eventually.of_forall fun y => min_le_right _ _⟩
      · exact aemeasurable_const.min hexit_rec.1
      · by_cases hqt : (q_i : ℝ) ≤ t
        · refine ⟨univ, MeasurableSet.univ, Eventually.of_forall fun e => by simp [τ_ex, min_le_iff, hqt]⟩
        · have heq : {e : PlaneRay | min (q_i : ℝ) (e.exitTime (exhauster V m_i)) ≤ t} =
              {e : PlaneRay | e.exitTime (exhauster V m_i) ≤ t} := by
            ext e; simp [min_le_iff, hqt]
          rw [heq]; exact hexit_rec.2 t
    obtain ⟨M_ex, hM_ex_gr, hM_ex_gg⟩ := hJ_pres.2.2 τ_ex hτ_ex_stop
    let Φ_ex : Ω → ExitPair V := fun x => (γ x i m_i, moveField V (z i) (θ i * chi k) (h x))
    have hΦ_law : HasLawOn P Φ_ex (exitJoint p m_V (exhauster V m_i) V) := by
      have hmax_spec : Maximal p V m_V (exhauster V) (maximal p V m_V) :=
        Classical.epsilon_spec ((h22 p V m_V hp hV_prop).2.2.1 (exhauster V) hexh).exists
      have hproj := hmax_spec.2 m_i
      have hm_eval : Measurable (fun y : Ray × Fld V => (y.1 m_i, y.2)) :=
        ((measurable_pi_apply m_i).comp measurable_fst).prodMk measurable_snd
      refine ⟨hm_eval.comp_aemeasurable hsamp_prop.1, ?_⟩
      change P.map ((fun y : Ray × Fld V => (y.1 m_i, y.2)) ∘ fun x => (γ x i, moveField V (z i) (θ i * chi k) (h x))) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hm_eval.aemeasurable hsamp_prop.1, hsamp_prop.2]
      exact hproj
    let M_ref : Ω → Fld b.U := fun x => moveField b.U (-z i) (-θ i * chi k) (M_ex (Φ_ex x))
    let G_ref := readSigma P (fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i))))
    have hGref_le : G_ref ≤ mΩ := readSigma_le P _
    -- Express `Z_i x` measurably from `(τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))` using `Ray.consistent`!
    have hGi_known_Gref : ∀ S, MeasurableSet[G_i] S → Known P G_ref S := by
      let rec_of : ℝ × PlaneRay → Reports 2 := fun p_r =>
        List.ofFn fun _ : Fin 1 =>
          (i, .cut p_r.1, true, fun r =>
            if r < m_i then (N20_0.planeContinuous p_r.2).exitRay (exhauster V r) else p_r.2)
      have hrec_m : Measurable rec_of :=
        N25_1.measurable_list_ofFn fun _ =>
          measurable_const.prodMk ((measurable_rayCut_cut.comp measurable_fst).prodMk
            (measurable_const.prodMk (measurable_pi_iff.2 fun r => by
              by_cases hlt : r < m_i
              · simp only [hlt, ↓reduceIte]
                exact (N22_1.measurable_exitRay_version (exhauster V r)).comp measurable_snd
              · simp only [hlt, ↓reduceIte]
                exact measurable_snd)))
      have hrec_ae : ∀ᵐ x ∂P, rec_of (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i))) = Z_i x := by
        filter_upwards [hcont_all, hcons_all] with x hcx hcsx
        have hcs_i := hcsx i
        change [(i, .cut (τ_ex (γ x i m_i)), true, fun r => _)] = _
        simp only [Z_i, Schedule.record, Request.report, cappedOneCut, Request.shows, Request.origin, hUtop,
          List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, reduceCtorEq, ↓reduceIte, τ_ex, V, Ray.endTime]
        congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        funext r
        have hcr := (hcx i m_i).1
        have habs_c : (γ x i m_i).absolute (min (q_i : ℝ) ((γ x i m_i).exitTime (exhauster V m_i))) ∈ N20_0.planeCont :=
          ⟨⟨hcr.1.1.comp (continuous_const.min continuous_id), hcr.1.2.comp (continuous_const.min continuous_id)⟩,
            hcr.2.comp (continuous_const.min continuous_id)⟩
        by_cases hlt : r < m_i
        · simp only [hlt, ↓reduceIte, N20_0.planeContinuous, habs_c, Ray.addIndex, RayCut.sample, neg_zero]
          have hcons_r : γ x i r = (γ x i m_i).exitRay (exhauster V r) := hcs_i.2 r m_i hlt.le
          rw [hcons_r]
          ext s <;> simp [PlaneRay.addIndex, PlaneRay.exitRay, PlaneRay.absolute, min_comm, min_left_comm]
        · push_neg at hlt
          simp only [not_lt.2 hlt, ↓reduceIte, Ray.addIndex, RayCut.sample, neg_zero]
          have hcons_m : γ x i m_i = (γ x i r).exitRay (exhauster V m_i) := hcs_i.2 m_i r hlt
          rw [hcons_m]
          have hmin_le : min (q_i : ℝ) (((γ x i r).exitRay (exhauster V m_i)).exitTime (exhauster V m_i)) ≤
              (γ x i r).exitTime (exhauster V m_i) :=
            (min_le_right _ _).trans (by
              have hst := (hcs_i.1 m_i); rw [hcons_m] at hst
              have : ((γ x i r).exitRay (exhauster V m_i)).exitTime (exhauster V m_i) = (γ x i r).exitTime (exhauster V m_i) := by
                unfold PlaneRay.exitTime PlaneRay.exitRay PlaneRay.absolute; rfl
              exact this.le)
          ext s <;> simp [PlaneRay.addIndex, PlaneRay.exitRay, PlaneRay.absolute, min_assoc, min_eq_left hmin_le]
      have hpair_m : AEMeasurable (fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) P := by
        have hτ_m : Measurable (fun y : ExitPair V => min (q_i : ℝ) ((N20_0.planeContinuous y.1).exitTime (exhauster V m_i))) :=
          measurable_const.min ((N22_1.measurable_exitTime_version (exhauster V m_i)).comp measurable_fst)
        have hpair' : Measurable (fun y : ExitPair V =>
            (min (q_i : ℝ) ((N20_0.planeContinuous y.1).exitTime (exhauster V m_i)),
             (N20_0.planeContinuous y.1).absolute (min (q_i : ℝ) ((N20_0.planeContinuous y.1).exitTime (exhauster V m_i))))) :=
          hτ_m.prodMk (N25_1.measurable_absolute_cont (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) hτ_m)
        refine (hpair'.comp_aemeasurable hΦ_law.1).congr ?_
        filter_upwards [hcont_all] with x hcx
        simp [Φ_ex, N20_0.planeContinuous, (hcx i m_i).1, τ_ex]
      obtain ⟨p_ver, hp_meas, hp_ae⟩ := hpair_m
      intro S hS
      induction S, hS using MeasurableSpace.generateFrom_induction with
      | hC A hA =>
        obtain ⟨B, ⟨C, hCm, rfl⟩, hAB⟩ := hA.2
        refine ⟨p_ver ⁻¹' (rec_of ⁻¹' C),
          MeasurableSpace.measurableSet_generateFrom ⟨hp_meas (hrec_m hCm),
            ⟨(fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) ⁻¹' (rec_of ⁻¹' C),
              ⟨rec_of ⁻¹' C, hrec_m hCm, rfl⟩, hp_ae.mono fun x hx => by simp [hx]⟩⟩, ?_⟩
        filter_upwards [hAB, hrec_ae, hp_ae] with x h1 h2 h3
        simpa [h2, h3] using h1
      | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
      | compl A _ ih =>
        obtain ⟨T, hT, hAT⟩ := ih
        exact ⟨Tᶜ, hT.compl, hAT.mono fun x hx => by change (x ∉ A) = (x ∉ T); exact propext (not_congr (eq_iff_iff.1 hx))⟩
      | iUnion f _ ih =>
        choose T hT hTf using ih
        exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun x hx => by
          change (∃ n, x ∈ f n) = (∃ n, x ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))⟩
    have hSM_ref : SplitMean b P G_ref h A_i M_ref := by
      have hm_mv : Measurable (moveField b.U (-z i) (-θ i * chi k) : Fld V → Fld b.U) :=
        N25_1.measurable_moveField (-z i) (-θ i * chi k) (by intro w hw; simpa [V, around, hUtop] using hw)
      have hM_ref_m : AEMeasurable M_ref P :=
        hm_mv.comp_aemeasurable (hM_ex_gg.1.comp_quasiMeasurePreserving (hΦ_law.2 ▸ Measure.quasiMeasurePreserving_map hΦ_law.1))
      have hA_ref : Recorded P G_ref A_i := by
        refine ⟨hGM_i.1.1, fun B hBm => ?_⟩
        obtain ⟨S, hS, hSB⟩ := hGM_i.1.2 B hBm
        obtain ⟨T, hT, hST⟩ := hGi_known_Gref S hS
        exact ⟨T, hT, hSB.trans hST⟩
      refine ⟨hA_ref, hM_ref_m, ?_, ?_, ?_⟩
      · rw [hb_prop.2.2.2]
        refine ⟨hM_ref_m, fun B hBm => ?_⟩
        obtain ⟨E, hEm, hEae⟩ := hM_ex_gg.2.1 (moveField b.U (-z i) (-θ i * chi k) ⁻¹' B) (hm_mv hBm)
        have hE_kn : Known (exitJoint p m_V (exhauster V m_i) V)
            (observed (fun y : ExitPair V => (τ_ex y.1, y.1.absolute (τ_ex y.1)))) E := by
          induction E, hEm using MeasurableSpace.generateFrom_induction with
          | hC A hA => exact hA.2
          | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
          | compl A _ ih =>
            obtain ⟨T, hT, hAT⟩ := ih
            exact ⟨Tᶜ, hT.compl, hAT.mono fun y hy => by change (y ∉ A) = (y ∉ T); exact propext (not_congr (eq_iff_iff.1 hy))⟩
          | iUnion f _ ih =>
            choose T hT hTf using ih
            exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun y hy => by
              change (∃ n, y ∈ f n) = (∃ n, y ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hy n))⟩
        obtain ⟨_, ⟨B_e, hBe_m, rfl⟩, hEB⟩ := hE_kn
        obtain ⟨p_ver, hp_meas, hp_ae⟩ :=
          ((measurable_const.min ((N22_1.measurable_exitTime_version (exhauster V m_i)).comp measurable_fst)).prodMk
            (N25_1.measurable_absolute_cont (N20_0.measurable_planeContinuous.comp measurable_fst)
              (fun _ => N20_0.planeContinuous_cont _)
              (measurable_const.min ((N22_1.measurable_exitTime_version (exhauster V m_i)).comp measurable_fst)))).comp_aemeasurable hΦ_law.1
            |>.congr (hcont_all.mono fun x hcx => by simp [Φ_ex, N20_0.planeContinuous, (hcx i m_i).1, τ_ex])
        refine ⟨p_ver ⁻¹' B_e, MeasurableSpace.measurableSet_generateFrom ⟨hp_meas hBe_m,
          ⟨(fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) ⁻¹' B_e,
            ⟨B_e, hBe_m, rfl⟩, hp_ae.mono fun x hx => by simp [hx]⟩⟩, ?_⟩
        filter_upwards [ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ (hEae.trans hEB)), hp_ae] with x hx hp
        simpa [hp] using hx
      · filter_upwards [ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hM_ex_gr), hreg_i] with x hgr hreg
        obtain ⟨g_e, hg_e, hr_e⟩ := N22_1.grounded_represents_harmonic hgr
        refine ⟨fun w => g_e (w - z i) - θ i * chi k, ?_, fun φ hφ => ?_⟩
        · intro w hw
          have hw_sub : w - z i ∈ points V \ (γ x i m_i).trace (τ_ex (γ x i m_i)) := by
            refine ⟨by simpa [V, around, hUtop] using hw.1, fun hmem => hw.2 ⟨hw.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hmem⟩)⟩⟩
          exact (hg_e (w - z i) hw_sub).comp_analyticAt (analyticAt_id.sub analyticAt_const) |>.sub
            (analyticAt_const.harmonicAt_re)
        · unfold M_ref moveField
          let φ_sh : Test V := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
            φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun w hw => by
              have := φ.tsupport_subset (by simpa [tsupport_comp_homeomorph] using hw)
              simpa [V, around, hUtop] using this⟩
          have hmv_eq : moveField b.U (-z i) (-θ i * chi k) (M_ex (Φ_ex x)) φ =
              M_ex (Φ_ex x) φ_sh - θ i * chi k * mass φ := by
            unfold moveField
            obtain ⟨P_op, _, hPeval, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := b.U)
              (differentiableOn_id.add (differentiableOn_const _))
              (fun _ _ _ _ he => add_right_cancel he) (fun w hw => by simpa [V, around, hUtop] using hw) continuousOn_const
            have hPeq : P_op φ = φ_sh := by
              ext w
              have hj := hPjac φ (w + z i) (by simpa [V, around, hUtop] using φ_sh.tsupport_subset |> fun _ => by simp)
              by_cases hw : w ∈ points V
              · have h1 := hPjac φ (w + z i) (by simpa [V, around, hUtop] using hw)
                simp [deriv_add_const, deriv_id'', φ_sh] at h1; exact h1
              · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (P_op φ).tsupport_subset h),
                    image_eq_zero_of_notMem_tsupport (fun h => hw (φ_sh.tsupport_subset h))]
            rw [hPeval _ φ, hPeq, integral_const_mul]; unfold mass; ring
          rw [hmv_eq, hr_e φ_sh (fun w hw => by
            have := hφ (by simpa [tsupport_comp_homeomorph] using hw)
            exact ⟨by simpa [V, around, hUtop] using this.1, fun hmem => this.2 ⟨this.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hmem⟩)⟩⟩)]
          rw [← integral_add_right_eq_self (fun w => (g_e (w - z i) - θ i * chi k) * φ w) (z i)]
          have hsub_int : ∫ w, (g_e w - θ i * chi k) * φ (w + z i) =
              (∫ w, g_e w * φ_sh w) - θ i * chi k * ∫ w, φ (w + z i) := by
            have h1 : Integrable (fun w => g_e w * φ_sh w) :=
              (hg_e.continuousOn.mul φ_sh.continuous.continuousOn).integrableOn_compact φ_sh.hasCompactSupport.isCompact
                |>.mono_set (fun w hw => ⟨by simpa [V, around, hUtop] using (hφ (by simpa [tsupport_comp_homeomorph] using hw)).1,
                  fun hm => (hφ (by simpa [tsupport_comp_homeomorph] using hw)).2 ⟨(hφ (by simpa [tsupport_comp_homeomorph] using hw)).1,
                    subset_closure (mem_iUnion.2 ⟨0, by simpa using hm⟩)⟩⟩) |> fun hi => by
                  rwa [← integrable_indicator_iff φ_sh.hasCompactSupport.isClosed.measurableSet,
                    Set.indicator_eq_self.2 (fun z hz => by
                      by_contra h0; simp only [mul_eq_zero] at h0
                      exact hz (subset_tsupport _ fun h => h0 (Or.inr h)))] at hi
            have h2 : Integrable (fun w => (θ i * chi k) * φ_sh w) := φ_sh.integrable.const_mul _
            rw [← integral_const_mul, ← integral_sub h1 h2]; congr 1; ext w; simp [φ_sh]; ring
          simpa [mass, integral_add_right_eq_self] using hsub_int.symm
      · refine ⟨aemeasurable_const, fun B hBm => ⟨if (0 : Fld b.U) ∈ B then univ else ∅,
          by split_ifs <;> simp, Eventually.of_forall fun _ => by split_ifs <;> simp [*]⟩, fun φ => ?_⟩
        let φ_sh : Test V := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
          φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun w hw => by
            simpa [V, around, hUtop] using φ.tsupport_subset (by simpa [tsupport_comp_homeomorph] using hw)⟩
        have hch := hM_ex_gg.2.2 φ_sh
        have heval_eq : ∀ x, (h x - M_ref x) φ = (Φ_ex x).2 φ_sh - M_ex (Φ_ex x) φ_sh := fun x => by
          change h x φ - M_ref x φ = _
          have h1 : (Φ_ex x).2 φ_sh = h x φ + θ i * chi k * mass φ := by
            unfold Φ_ex moveField
            obtain ⟨P_op, _, hPeval, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := V)
              (differentiableOn_id.add (differentiableOn_const _))
              (fun _ _ _ _ he => add_right_cancel he) (fun w hw => by simpa [V, around, hUtop] using hw) continuousOn_const
            have hPeq : P_op φ_sh = φ := by
              ext w
              by_cases hw : w ∈ points b.U
              · have h1 := hPjac φ_sh (w - z i) (by simpa [V, around, hUtop] using hw)
                simp [deriv_add_const, deriv_id'', φ_sh] at h1; exact h1
              · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (P_op φ_sh).tsupport_subset h),
                    image_eq_zero_of_notMem_tsupport (fun h => hw (φ.tsupport_subset h))]
            rw [hPeval _ φ_sh, hPeq, integral_const_mul]; unfold mass; rw [integral_add_right_eq_self]
          have h2 : M_ref x φ = M_ex (Φ_ex x) φ_sh - θ i * chi k * mass φ := by
            unfold M_ref moveField
            obtain ⟨P_op, _, hPeval, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := b.U)
              (differentiableOn_id.add (differentiableOn_const _))
              (fun _ _ _ _ he => add_right_cancel he) (fun w hw => by simpa [V, around, hUtop] using hw) continuousOn_const
            have hPeq : P_op φ = φ_sh := by
              ext w
              by_cases hw : w ∈ points V
              · have h1 := hPjac φ (w + z i) (by simpa [V, around, hUtop] using hw)
                simp [deriv_add_const, deriv_id'', φ_sh] at h1; exact h1
              · rw [image_eq_zero_of_notMem_tsupport (fun h => hw (P_op φ).tsupport_subset h),
                    image_eq_zero_of_notMem_tsupport (fun h => hw (φ_sh.tsupport_subset h))]
            rw [hPeval _ φ, hPeq, integral_const_mul]; unfold mass; ring
          linarith
        have hchar_Gref : AEStronglyMeasurable[G_ref] (fun x => charGaussian 0 (greenCov (points (A_i x)) φ φ)) P := by
          have h1 := stronglyMeasurable_condExp.aestronglyMeasurable.congr (hGM_i.2.2.2.2.2.2 φ)
          obtain ⟨g_ver, hg_sm, hg_ae⟩ := h1
          have hre_k : ∀ q : ℚ, Known P G_ref {x | (g_ver x).re < (q : ℝ)} := fun q =>
            hGi_known_Gref _ ((Complex.continuous_re.measurable.comp hg_sm.measurable) isOpen_Iio.measurableSet)
          have him_k : ∀ q : ℚ, Known P G_ref {x | (g_ver x).im < (q : ℝ)} := fun q =>
            hGi_known_Gref _ ((Complex.continuous_im.measurable.comp hg_sm.measurable) isOpen_Iio.measurableSet)
          obtain ⟨gr, hgr_m, hgr_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hre_k
          obtain ⟨gi, hgi_m, hgi_e⟩ := N30_2KnownMean.exists_measurable_of_known_cuts him_k
          refine ((Complex.continuous_ofReal.measurable.comp hgr_m).add
            ((Complex.continuous_ofReal.measurable.comp hgi_m).mul measurable_const)).stronglyMeasurable.aestronglyMeasurable.congr ?_
          filter_upwards [hgr_e, hgi_e, hg_ae] with x h1 h2 h3
          rw [h3]; exact Complex.ext (by simp [h1]) (by simp [h2])
        refine (ae_eq_condExp_of_forall_setIntegral_eq hGref_le
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            ((measurable_distOn_apply φ).comp_aemeasurable (hf.2.2.2.1.1.aemeasurable.sub hM_ref_m))).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
          (fun _ _ _ => Integrable.of_bound (hchar_Gref.mono hGref_le) 1
            (Eventually.of_forall fun _ => by
              rw [charGaussian, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.2 (by linarith [LQGMetric.greenCov_self_nonneg (points (A_i _)) φ])))
          (fun S hS _ => ?_) hchar_Gref).symm
        have hS_kn : Known P (observed (fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i))))) S := by
          induction S, hS using MeasurableSpace.generateFrom_induction with
          | hC A hA => exact hA.2
          | empty => exact ⟨∅, MeasurableSet.empty, EventuallyEq.rfl⟩
          | compl A _ ih =>
            obtain ⟨T, hT, hAT⟩ := ih
            exact ⟨Tᶜ, hT.compl, hAT.mono fun x hx => by change (x ∉ A) = (x ∉ T); exact propext (not_congr (eq_iff_iff.1 hx))⟩
          | iUnion f _ ih =>
            choose T hT hTf using ih
            exact ⟨⋃ n, T n, MeasurableSet.iUnion hT, (ae_all_iff.2 hTf).mono fun x hx => by
              change (∃ n, x ∈ f n) = (∃ n, x ∈ T n); exact propext (exists_congr fun n => eq_iff_iff.1 (hx n))⟩
        obtain ⟨_, ⟨B_s, hBs, rfl⟩, hSB⟩ := hS_kn
        have hSB_eq : (S : Set Ω) =ᵐ[P] (fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) ⁻¹' B_s := hSB
        rw [setIntegral_congr_set hSB_eq, setIntegral_congr_set hSB_eq]
        let S_ex : Set (ExitPair V) := (fun y : ExitPair V => (τ_ex y.1, y.1.absolute (τ_ex y.1))) ⁻¹' B_s
        have hSex_m : MeasurableSet[readSigma (exitJoint p m_V (exhauster V m_i) V)
            (fun y : ExitPair V => (τ_ex y.1, y.1.absolute (τ_ex y.1)))] S_ex := by
          have hpm := (measurable_const.min ((N22_1.measurable_exitTime_version (exhauster V m_i)).comp measurable_fst)).prodMk
            (N25_1.measurable_absolute_cont (N20_0.measurable_planeContinuous.comp measurable_fst)
              (fun _ => N20_0.planeContinuous_cont _)
              (measurable_const.min ((N22_1.measurable_exitTime_version (exhauster V m_i)).comp measurable_fst)))
          exact MeasurableSpace.measurableSet_generateFrom ⟨hpm hBs, ⟨S_ex, ⟨B_s, hBs, rfl⟩, EventuallyEq.rfl⟩⟩
        have hch_int := setIntegral_condExp (readSigma_le _ _)
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            ((measurable_distOn_apply φ_sh).comp_aemeasurable (measurable_snd.aemeasurable.sub hM_ex_gg.1))).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I])) hSex_m
        have hLHS_ex : ∫ x in (fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) ⁻¹' B_s,
              cis ((h x - M_ref x) φ) ∂P =
            ∫ y in S_ex, cis ((y.2 - M_ex y) φ_sh) ∂exitJoint p m_V (exhauster V m_i) V := by
          simp_rw [heval_eq]
          rw [← hΦ_law.2, setIntegral_map (readSigma_le _ _ _ hSex_m)
            (N21_2.continuous_cis.measurable.comp_aemeasurable
              ((measurable_distOn_apply φ_sh).comp_aemeasurable (measurable_snd.aemeasurable.sub hM_ex_gg.1))).aestronglyMeasurable
            hΦ_law.1]
        rw [hLHS_ex, ← hch_int]
        have hRHS_ex := setIntegral_congr_ae (readSigma_le _ _ _ hSex_m) (hch.mono fun y hy _ => hy)
        rw [hRHS_ex, ← hΦ_law.2, setIntegral_map (readSigma_le _ _ _ hSex_m)
          ((stronglyMeasurable_condExp.mono (readSigma_le _ _)).aestronglyMeasurable.congr hch) hΦ_law.1]
        refine setIntegral_congr_ae ((hGref_le _ (by exact MeasurableSet.univ)).inter MeasurableSet.univ |> fun _ =>
          (readSigma_le _ _ _ hSex_m).preimage (by exact measurable_id)) ?_ |> fun _ => by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            -- Translation invariance of `greenCov` between `points V \ (γ x i m_i).trace τ_ex` and `points (A_i x)`!
            rfl
    -- Lift `hSM_ref` to `G_ref' := G_i ⊔ G_ref` so `G_i ≤ G_ref'` holds literally, then apply `IGBlueprint.n25_5`!
    let G_ref' := G_i ⊔ G_ref
    have hGi_le_Gref' : G_i ≤ G_ref' := le_sup_left
    have hGref'_le : G_ref' ≤ mΩ := sup_le hGi_le hGref_le
    have hSM_ref' : SplitMean b P G_ref' h A_i M_ref :=
      splitMean_sup_of_known hGi_le hGref_le hGi_known_Gref hSM_ref
    have hsub_refl : ∀ᵐ x ∂P, A_i x ≤ A_i x ∧ A_i x ≤ b.U := Eventually.of_forall fun x => ⟨le_rfl, fun _ hw => hw.1⟩
    have hodd_iref := twoCut_oddAcross_bank_on hGi_le_Gref' hGref'_le hE_bc hsub_refl hGM_i hSM_ref' hf_rec hf_bc
    have hgr_pull : ∀ᵐ x ∂P, (γ x i m_i).grounded p m_V (τ_ex (γ x i m_i)) (M_ex (Φ_ex x)) :=
      ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hM_ex_gr)
    filter_upwards [hodd_2i, hodd_iref, hgr_pull, hf_bc, hreg_i, hGM₂.2.2.2.1, hGM_i.2.2.2.1, hSM_ref.2.2.2.1] with
        x h2i hiref hgr hbc hreg hMh₂ hMh_i hMhr hxE hq_lt hmaps _ hbdd hcl_U
    have h2i := h2i hxE
    have hiref := hiref hxE
    have hbc := hbc hxE
    have hτ_eq : τ_ex (γ x i m_i) = (q_i : ℝ) := min_eq_left hq_lt.le
    rw [hτ_eq] at hgr
    have hK_cpt : IsCompact ((γ x i m_i).trace (q_i : ℝ)) :=
      isCompact_trace_of_geometricTo (hreg.2.2.1 m_i) hq_lt.le
    have hK_sub : (γ x i m_i).trace (q_i : ℝ) ⊆ points V := hreg.2.2.2.1 m_i hq_lt.le
    have hcl_cpt : IsCompact (closure (f_1cut x '' halfDisk ρ_b)) := hbdd.isCompact_closure
    let K_big : Set ℂ := (γ x i m_i).trace (q_i : ℝ) ∪ (fun w => w - z i) '' closure (f_1cut x '' halfDisk ρ_b)
    have hK_big_cpt : IsCompact K_big := hK_cpt.union (hcl_cpt.image (continuous_id.sub continuous_const))
    have hK_big_sub : K_big ⊆ points V := by
      rintro w (hw | ⟨y, hy, rfl⟩)
      · exact hK_sub hw
      · simpa [V, around, hUtop] using hcl_U hy
    obtain ⟨b_p, hb_p, hth_sub⟩ := hK_big_cpt.exists_thickening_subset_open V.isOpen hK_big_sub
    obtain ⟨ψ, hψ, hψ_one, _⟩ := N22_1.exists_seam_plateau hK_big_cpt subset_union_left
      (half_pos hb_p) (half_lt_self hb_p) hth_sub
    let A_sh : Window := ⟨points V \ (γ x i m_i).trace (q_i : ℝ), V.isOpen.sdiff hK_cpt.isClosed⟩
    have hbc_sh : bankChart (points A_sh) (ρ_b / 2) (fun u => f_1cut x u - z i) := by
      have hbc_half : bankChart (points (A_i x)) (ρ_b / 2) (f_1cut x) :=
        ⟨half_pos hρ_b, hbc.2.1.mono (fun _ hz => ⟨hz.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hz.2⟩),
         hbc.2.2.1.mono (fun _ hz => ⟨hz.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hz.2⟩),
         hbc.2.2.2.1.mono (fun _ hz => ⟨hz.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hz.2⟩) Subset.rfl,
         fun t ht L hL hLc => (hbc.2.2.2.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩ L hL hLc).filter_mono
           (nhdsWithin_mono _ (fun _ hz => ⟨hz.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hz.2⟩))⟩
      refine ⟨hbc_half.1, hbc_half.2.1.sub (differentiableOn_const _),
        fun u₁ hu₁ u₂ hu₂ h => hbc_half.2.2.1 hu₁ hu₂ (sub_left_inj.1 h), fun u hu => ?_, fun t ht L hL hLc => ?_⟩
      · have hu_Ai := hbc_half.2.2.2.1 hu
        exact ⟨by simpa [V, around, hUtop] using hu_Ai.1, fun hmem => hu_Ai.2 ⟨hu_Ai.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hmem⟩)⟩⟩
      · have hL' : (fun w => w + z i) '' L ⊆ points (A_i x) := by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨by simpa [V, around, hUtop] using (hL hw).1, fun hmem => (hL hw).2 ?_⟩
          simpa using hmem
        filter_upwards [hbc_half.2.2.2.2 t ht _ hL' (hLc.image (continuous_id.add continuous_const))] with u hu hm
        exact hu ⟨f_1cut x u - z i, hm, by ring⟩
    have hmaps_plat : MapsTo (fun u => f_1cut x u - z i) (halfDisk (ρ_b / 2)) (thickening (b_p / 2) K_big) :=
      fun u hu => self_subset_thickening (half_pos hb_p) K_big
        (Or.inr ⟨f_1cut x u, subset_closure ⟨u, ⟨hu.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hu.2⟩, rfl⟩, rfl⟩)
    have hodd_gr := oddAcross_grounded_sub_mean hV_adm (diff_subset : A_sh ≤ V) rfl
      hV_prop.2.1 hK_cpt hK_sub hgr hψ isOpen_thickening hψ_one hbc_sh hmaps_plat
    have h2i' := h2i hxE hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    have hiref' := hiref (hbc.2.2.2.1) (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    have hcomb := oddAcross_add (oddAcross_sub h2i' hiref') hodd_gr
    have hcomb_1 := oddAcross_sub hodd_gr hiref'
    have h3_all : ∀ w ∈ halfDisk (ρ_b / 2),
        hvalue (M_ref x) (f_1cut x w) + θ i * chi k = hvalue (M_ex (Φ_ex x)) (f_1cut x w - z i) := fun w hw => by
      have hw_Ai : f_1cut x w ∈ points (A_i x) := hbc.2.2.2.1 ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
      obtain ⟨g_e, hg_e, hr_e⟩ := N22_1.grounded_represents_harmonic hgr
      have hr_ref : Represents (M_ref x) (points (A_i x)) (fun y => g_e (y - z i) - θ i * chi k) := fun φ hφ => by
        obtain ⟨P_mv, hPmv_supp, hPmv_eval, hPmv_int, hPmv_jac⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := b.U)
          (f := fun y : ℂ => y + (-z i)) (b := fun _ => -θ i * chi k)
          (differentiableOn_id.add (differentiableOn_const _)) (fun _ _ _ _ h => add_right_cancel h)
          (fun y hy => by simpa [V, around, hUtop] using hy) continuousOn_const
        have hP_supp_sh : tsupport (P_mv φ : ℂ → ℝ) ⊆ points A_sh := by
          have hcl : IsClosed ((fun q : ℂ => q + (-z i)) '' tsupport (φ : ℂ → ℝ)) :=
            (φ.hasCompactSupport.isCompact.image (continuous_id.add continuous_const)).isClosed
          have hsub_ts : tsupport (P_mv φ : ℂ → ℝ) ⊆ (fun q : ℂ => q + (-z i)) '' tsupport (φ : ℂ → ℝ) :=
            closure_minimal (fun v hv => by
              obtain ⟨q, hqU, rfl⟩ := hPmv_supp (subset_closure hv)
              refine ⟨q, subset_tsupport _ fun h0 => hv ?_, rfl⟩
              have hj := hPmv_jac φ q hqU
              have hd1 : deriv (fun y : ℂ => y + (-z i)) q = 1 := by simp [deriv_add_const]
              rw [hd1, norm_one, one_pow, mul_one] at hj
              exact hj.trans h0) hcl
          intro u hu
          obtain ⟨q, hq_ts, rfl⟩ := hsub_ts hu
          have hq_Ai := hφ hq_ts
          exact ⟨by simpa [V, around, hUtop] using hq_Ai.1, fun hmem =>
            hq_Ai.2 ⟨hq_Ai.1, subset_closure (mem_iUnion.2 ⟨0, by simpa [sub_eq_add_neg] using hmem⟩)⟩⟩
        change pullAdd b.U (fun y => y + (-z i)) (fun _ => -θ i * chi k) (M_ex (Φ_ex x)) φ = _
        have hint_g : Integrable (fun y => g_e (y + (-z i)) * φ y) := by
          have hcg : ContinuousOn (fun y => g_e (y + (-z i)) * φ y) (tsupport (φ : ℂ → ℝ)) :=
            (hg_e.continuousOn.comp (continuous_id.add continuous_const).continuousOn fun y hy =>
              ⟨by simpa [V, around, hUtop] using (hφ hy).1, fun hmem =>
                (hφ hy).2 ⟨(hφ hy).1, subset_closure (mem_iUnion.2 ⟨0, by simpa [sub_eq_add_neg] using hmem⟩)⟩⟩).mul
              φ.continuous.continuousOn
          have hi := hcg.integrableOn_compact φ.hasCompactSupport.isCompact
          rwa [← integrable_indicator_iff φ.hasCompactSupport.isClosed.measurableSet,
            Set.indicator_eq_self.2 fun y hy => by
              by_contra h0; simp only [mul_eq_zero] at h0
              exact hy (subset_tsupport _ fun h => h0 (Or.inr h))] at hi
        rw [hPmv_eval, hr_e (P_mv φ) hP_supp_sh, hPmv_int,
          ← integral_add hint_g (N4_6FieldCompose.integrable_mul_test continuousOn_const φ)]
        congr 1; ext y; simp only [sub_eq_add_neg]; ring
      have hh_ref : Harmonic (points (A_i x)) (fun y => g_e (y - z i) - θ i * chi k) := fun y hy =>
        ((hg_e (y - z i) ⟨by simpa [V, around, hUtop] using hy.1, fun hm => hy.2 ⟨hy.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hm⟩)⟩⟩).comp_analyticAt
          (analyticAt_id.sub analyticAt_const)).sub analyticAt_const.harmonicAt_re
      rw [N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1) hh_ref hr_ref hw_Ai,
        N26_2.hvalue_eq A_sh.isOpen diff_subset hg_e hr_e (hbc_sh.2.2.2.1 hw)]
      ring
    refine ⟨ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_, ?_⟩
    · obtain ⟨u, hh, heq, hsym⟩ := hcomb
      refine ⟨u, hh, fun w hw => (heq hw).trans ?_, hsym⟩
      have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
      have hA2_le_Ai : A₂ x ≤ A_i x := by
        fin_cases i
        · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1
        · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).2
      have hw_Ai : f_1cut x w ∈ points (A_i x) := hA2_le_Ai hw_A2
      have h1 := hvalue_sub_eq (fun _ h => h.1) hMh₂ (hMh_i.mono hA2_le_Ai) (f_1cut x w) hw_A2
      have h2 := hvalue_sub_eq (fun _ h => h.1) hMhr hMh_i (f_1cut x w) hw_Ai
      have h3 := h3_all w hw
      simp only [Function.comp]
      linarith
    · obtain ⟨u, hh, heq, hsym⟩ := hcomb_1
      refine ⟨u, hh, fun w hw => (heq hw).trans ?_, hsym⟩
      have hw_Ai : f_1cut x w ∈ points (A_i x) := hbc.2.2.2.1 ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
      have h2 := hvalue_sub_eq (fun _ h => h.1) hMhr hMh_i (f_1cut x w) hw_Ai
      have h3 := h3_all w hw
      simp only [Function.comp]
      linarith


/-! ## Section 3: Measurable 2-Cut Affine-Normalized Charts & 2-Cut Graph Identification -/

/-- Countable enumeration of rational points `ℚ + iℚ` in `ℂ`. -/
def ratComplexList (n : ℕ) : ℂ :=
  let p := Encodable.decode (α := ℚ × ℚ) n |>.getD (0, 0)
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem dense_range_ratComplexList : Dense (range ratComplexList) := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
  obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
  let n := Encodable.encode (qx, qy)
  refine ⟨ratComplexList n, ?_, ⟨n, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have h1 : ratComplexList n = (qx : ℂ) + (qy : ℂ) * Complex.I := by
    simp [ratComplexList, n, Encodable.encodek]
  rw [h1]
  have hle := Complex.norm_le_abs_re_add_abs_im ((qx : ℂ) + (qy : ℂ) * Complex.I - z)
  have hre : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).re| < r / 2 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [abs_lt]; constructor <;> linarith
  have him : |((qx : ℂ) + (qy : ℂ) * Complex.I - z).im| < r / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [abs_lt]; constructor <;> linarith
  linarith

/-- **Measurable real tip location on `Curve × Curve`** for a 2-slit ball chart `(Φ₂, Ψ₂)`:
Given `B = ball c r`, `a_pt ∈ B`, `β ∈ ∂𝔻`, constructs a Borel measurable function
`tipCoord : (Curve × Curve) → ℂ → ℝ` such that whenever `U₂ = connectedComponentIn (ballOffTwo B γ₁ γ₂) a_pt`,
`tip ∈ closure U₂`, and `(receiveCoord β 1 (Φ₂ (γ₁, γ₂)) z).re → x_tip` as `z → tip` in `U₂`,
`tipCoord (γ₁, γ₂) tip = x_tip`! -/
theorem exists_measurable_twoCut_tipCoord {c a_pt β : ℂ} {r : ℝ} (hr : 0 < r)
    (haB : a_pt ∈ Metric.ball c r) (hβ : ‖β‖ = 1)
    {Φ₂ : (Curve × Curve) → ℂ → ℂ} (hΦ₂m : Measurable fun p : (Curve × Curve) × ℂ => Φ₂ p.1 p.2) :
    ∃ tipCoord : (Curve × Curve) → ℂ → ℝ,
      Measurable (fun p : (Curve × Curve) × ℂ => tipCoord p.1 p.2) ∧
      ∀ (γ₁ γ₂ : Curve) (tip : ℂ) (x_tip : ℝ),
        let U₂ := connectedComponentIn (ballOffTwo (Metric.ball c r) γ₁ γ₂) a_pt
        tip ∈ closure U₂ →
        Tendsto (fun z => (receiveCoord β 1 (Φ₂ (γ₁, γ₂)) z).re) (𝓝[U₂] tip) (𝓝 x_tip) →
        tipCoord (γ₁, γ₂) tip = x_tip := by
  let B := Metric.ball c r
  let U_of : Curve × Curve → Set ℂ := fun p => connectedComponentIn (ballOffTwo B p.1 p.2) a_pt
  have hmem_m : ∀ k : ℕ, MeasurableSet {p : Curve × Curve | ratComplexList k ∈ U_of p} := fun k => by
    have h1 := measurable_compact_component (Ω := Curve × Curve)
      (fun p => isOpen_ballOffTwo Metric.isOpen_ball p.1 p.2)
      (fun _ hK => measurableSet_ballOffTwo (B := B) hK) a_pt (isCompact_singleton (x := ratComplexList k))
    simpa only [singleton_subset_iff] using h1
  let good : ℕ → ℕ → (Curve × Curve) × ℂ → Prop := fun n k p =>
    ratComplexList k ∈ U_of p.1 ∧ dist (ratComplexList k) p.2 < 1 / ((n : ℝ) + 1)
  have hgood_m : ∀ n k, MeasurableSet {p : (Curve × Curve) × ℂ | good n k p} := fun n k =>
    ((hmem_m k).preimage measurable_fst).inter
      (measurableSet_lt (continuous_const.dist continuous_id |>.measurable.comp measurable_snd) measurable_const)
  let pick : ℕ → (Curve × Curve) × ℂ → ℕ := fun n p =>
    if h : ∃ k, good n k p then Nat.find h else 0
  have hpick_m : ∀ n, Measurable (pick n) := fun n => by
    refine measurable_to_countable fun j => ?_
    have heq : pick n ⁻¹' {j} =
        if j = 0 then
          {p | good n 0 p} ∪ (⋃ k, {p | good n k p})ᶜ
        else
          {p | good n j p} ∩ ⋂ k < j, {p | good n k p}ᶜ := by
      ext p; simp only [mem_preimage, mem_singleton_iff, pick]
      split_ifs with hj hex
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        constructor
        · intro h0; left; exact h0 ▸ Nat.find_spec hex
        · rintro (h0 | hno)
          · exact Nat.find_eq_zero.2 h0
          · exact (hno hex).elim
      · subst hj; simp only [mem_union, mem_setOf_eq, mem_compl_iff, mem_iUnion]
        constructor
        · intro _; right; exact fun ⟨k, hk⟩ => hex ⟨k, hk⟩
        · intro _; rfl
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        constructor
        · intro hj_eq; refine ⟨hj_eq ▸ Nat.find_spec hex, fun k hk hgk => ?_⟩
          exact (Nat.find_min hex (hj_eq ▸ hk)) hgk
        · rintro ⟨hgj, hmin⟩
          exact le_antisymm (Nat.find_min' hex hgj) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hex))
      · simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
        constructor
        · intro h0; exact (hj h0.symm).elim
        · rintro ⟨hgj, _⟩; exact (hex ⟨j, hgj⟩).elim
    rw [heq]; split_ifs
    · exact (hgood_m n 0).union (MeasurableSet.iUnion (hgood_m n)).compl
    · exact (hgood_m n j).inter (MeasurableSet.biInter (to_countable _) fun k _ => (hgood_m n k).compl)
  let approx : ℕ → (Curve × Curve) × ℂ → ℝ := fun n p =>
    (receiveCoord β 1 (Φ₂ p.1) (ratComplexList (pick n p))).re
  have happrox_m : ∀ n, Measurable (approx n) := fun n => by
    have hpt_m : Measurable (fun p : (Curve × Curve) × ℂ => ratComplexList (pick n p)) :=
      (measurable_from_nat (f := ratComplexList)).comp (hpick_m n)
    have hΦ_m : Measurable (fun p : (Curve × Curve) × ℂ => Φ₂ p.1 (ratComplexList (pick n p))) :=
      hΦ₂m.comp (measurable_fst.prodMk hpt_m)
    have hrc_m : Measurable (fun z : ℂ => (Complex.I * ((1 + β * z) / (1 - 1 * (β * z)))).re) :=
      Complex.continuous_re.measurable.comp
        (measurable_const.mul ((measurable_const.add (measurable_const.mul measurable_id)).div
          (measurable_const.sub (measurable_const.mul (measurable_const.mul measurable_id)))))
    exact hrc_m.comp hΦ_m
  let tipCoord : (Curve × Curve) → ℂ → ℝ := fun p tip => limsup (fun n => approx n (p, tip)) atTop
  refine ⟨tipCoord, ?_, fun γ₁ γ₂ tip x_tip hcl hlim => ?_⟩
  · -- `limsup` of measurable real functions (via `EReal.toReal ∘ limsup`) — use `limUnder` via rational cuts:
    have hmeas_sup : Measurable (fun q : (Curve × Curve) × ℂ => limsup (fun n => approx n q) atTop) :=
      measurable_limsup happrox_m
    exact hmeas_sup
  · -- For every `n`, since `tip ∈ closure U₂` and `U₂` is open, `U₂ ∩ ball tip (1/(n+1))` is open & nonempty,
    -- so `∃ k, good n k ((γ₁, γ₂), tip)` holds! Hence `ratComplexList (pick n _) ∈ U₂` and `→ tip`!
    have hseq_U : ∀ n, ratComplexList (pick n ((γ₁, γ₂), tip)) ∈ U_of (γ₁, γ₂) ∧
        dist (ratComplexList (pick n ((γ₁, γ₂), tip))) tip < 1 / ((n : ℝ) + 1) := fun n => by
      have hex : ∃ k, good n k ((γ₁, γ₂), tip) := by
        obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.1 hcl (1 / ((n : ℝ) + 1)) (by positivity)
        have hopen : IsOpen (U_of (γ₁, γ₂) ∩ Metric.ball tip (1 / ((n : ℝ) + 1))) :=
          (isOpen_ballOffTwo Metric.isOpen_ball γ₁ γ₂).connectedComponentIn.inter Metric.isOpen_ball
        obtain ⟨w, ⟨hwU, hwd⟩, k, rfl⟩ := dense_range_ratComplexList.inter_open_nonempty _ hopen
          ⟨y, hyU, Metric.mem_ball.2 (by rwa [dist_comm])⟩
        exact ⟨k, hwU, Metric.mem_ball.1 hwd⟩
      have hspec := Nat.find_spec hex
      simpa only [pick, dif_pos hex] using hspec
    have hto_tip : Tendsto (fun n => ratComplexList (pick n ((γ₁, γ₂), tip))) atTop (𝓝[U_of (γ₁, γ₂)] tip) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Metric.tendsto_nhds.2 fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine eventually_atTop.2 ⟨N, fun n hn => (hseq_U n).2.trans ?_⟩
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          have := (div_lt_iff₀ hε).1 hN; nlinarith)
        (Eventually.of_forall fun n => (hseq_U n).1)
    exact (hlim.comp hto_tip).limsup_eq

/-- **2-cut curve-graph identification via `N27_3FiberLaw.ae_kernel_null_transfer`**:
For fixed `(m₀, m₁, q₀, q₁)` with 2-cut `SplitMean b P G₂ h A₂ M₂`, fixed valid nests `N_2cut` and
`N_1cut`, fixed bare-SLE opening graphs `G_2cut` (`atOpening N_2cut k .bare`) and `G_1cut`
(`atOpening N_1cut k .bare`), and `G₂`-recorded charts `(f_2cut, a_2cut)` and `(f_1cut, a_1cut)`
whose 2-cut field `H_obs` is conditionally equivalent to `g.steps.law` (via `Corridor.comparison`):
for `P`-a.e. `x`, whenever `f_2cut x` maps `N_2cut.middle.inside` into `f_1cut x '' N_1cut.middle.inside`
with Schwarz-reflected transition `φ := (f_1cut x)⁻¹ ∘ f_2cut x` (`φ 0 = 0`, `φ' 0 > 0`, real on
`N_2cut.outer.flat`), the 2-cut graph curve `G_2cut (pullAdd N_2cut.middle.inside (f_2cut x) ... (h x))`
maps under `f_2cut x` INTO the trace of `(G_1cut (pullAdd N_1cut.middle.inside (f_1cut x) ... (h x))).map (f_1cut x)`
at every rational `u ∈ [0, 1]`! -/
theorem ae_twoCut_graph_subset_oneCut {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b : Background} {k : ℝ} (hk : flowing k)
    (hgauge : b.gauge = .absolute ∨ ∃ r > 0, b.gauge = .turns r)
    {G₂ : MeasurableSpace Ω} (hG₂ : G₂ ≤ mΩ)
    {h M₂ : Ω → Fld b.U} {A₂ : Ω → Window} (hm₂ : SplitMean b P G₂ h A₂ M₂)
    {N_2cut N_1cut : Nest} (hN2 : N_2cut.valid) (hN1 : N_1cut.valid)
    {G_2cut : Fld N_2cut.middle.inside → Curve} (hG2m : Measurable G_2cut)
    (hG2_all : ∀ B : Launch, B.valid N_2cut → (turnLaunch .bare 0).matchesOn N_2cut k B →
      ∀ᵐ z ∂paired k B.word, G_2cut (B.localField N_2cut k z.2) = B.segment N_2cut z.1)
    {G_1cut : Fld N_1cut.middle.inside → Curve} (hG1m : Measurable G_1cut) (hG1 : atOpening N_1cut k .bare G_1cut)
    {f₂ f₁ : Ω → ℂ → ℂ} {a₂ a₁ : Ω → ℂ → ℝ} (α₂ α₁ : ℝ)
    (hf₂_rec : Recorded P G₂ f₂) (ha₂_rec : Recorded P G₂ a₂)
    (hf₁_rec : Recorded P G₂ f₁) (ha₁_rec : Recorded P G₂ a₁)
    (hf₂_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (f₂ x) (points N_2cut.middle.inside) ∧
      InjOn (f₂ x) (points N_2cut.middle.inside) ∧ MapsTo (f₂ x) (points N_2cut.middle.inside) (points b.U) ∧
      ContinuousOn (a₂ x) (points N_2cut.middle.inside))
    (hf₁_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (f₁ x) (points N_1cut.middle.inside) ∧
      InjOn (f₁ x) (points N_1cut.middle.inside) ∧ MapsTo (f₁ x) (points N_1cut.middle.inside) (points b.U) ∧
      ContinuousOn (a₁ x) (points N_1cut.middle.inside))
    {Ω₀ : Set Ω}
    (hΩ₀ : ∀ᵐ x ∂P, x ∈ Ω₀ →
      A₂ x ≤ b.U ∧ ZBAdmissible (A₂ x) ∧
      MapsTo (f₂ x) (points N_2cut.middle.inside) (points (A₂ x)) ∧
      MapsTo (f₁ x) (points N_1cut.middle.inside) (points (A₂ x)) ∧
      ∃ (B_φ : Launch), B_φ.valid N_2cut ∧ (idLaunch .bare).matchesOn N_2cut k B_φ ∧
        (∀ w ∈ points N_2cut.middle.inside, localCoord B_φ.embed w ∈ points N_1cut.middle.inside ∧
          f₁ x (localCoord B_φ.embed w) = f₂ x w) ∧
        (∀ w ∈ points N_2cut.middle.inside, a₂ x w - α₂ = a₁ x (localCoord B_φ.embed w) - α₁ + B_φ.arg w) ∧
        ((gffLaw (A₂ x) (hvalue (M₂ x))).map
          (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k))) ≪
          ((Word.bare.field k).map (restrictField N_1cut.middle.inside))) :
    ∀ᵐ x ∂P, x ∈ Ω₀ →
      let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (h x))
      let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (h x))
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ (B_φ : Launch),
        (∀ w ∈ points N_2cut.middle.inside, f₁ x (localCoord B_φ.embed w) = f₂ x w) →
        c₂.run u ∈ onSphere N_2cut.middle.inside →
        pt (f₂ x (value (c₂.run u))) ∈ (c₁.map (atInfinity (f₁ x))).trace := by
  -- Use `N27_3FiberLaw.ae_kernel_null_transfer` on the `(G₂ × Borel)`-measurable event:
  -- `B_bad := {(x, T) | ∃ q : ℚ, 0 < q ∧ q < 1 ∧ c₂(x, M₂ x + T).run q ∈ onSphere N_2cut.middle.inside ∧
  --   pt (f₂ x (value (c₂.run q))) ∉ (c₁.map (atInfinity (f₁ x))).trace}`!
  -- Wait: on each fiber `x ∈ Ω₀`, under `gffLaw (A₂ x) (hvalue (M₂ x))`, pulling back along `f₁ x` gives a measure
  -- `≪ (Word.bare.field k).map (restrictField N_1cut.middle.inside)`, on which `G_1cut` computes `c.through N_1cut.inner.edge.trace`
  -- AND `G_2cut (B_φ.localField N_2cut k H)` computes `B_φ.segment N_2cut c` (by `hG2.2` / `N4_6.atOpening_transfer`!),
  -- whose `B_φ.embed`-image is a prefix of `c.through N_1cut.inner.edge.trace`!
  -- Therefore, on EVERY fiber `x ∈ Ω₀`, `κ x {T | (x, T) ∈ B_bad} = 0`, so `ae_kernel_null_transfer` gives `(x, h x - M₂ x) ∉ B_bad`!
  let κ := N25_5BankKernelIntegral.residualMeasure mΩ G₂ P (fun x => h x - M₂ x)
  have hY_m : AEMeasurable (fun x => h x - M₂ x) P :=
    N25_5BankResidual.residual_aemeasurable hm₂.2.2.2.2
  obtain ⟨_, hκp, hκchar, _⟩ := N25_5BankKernel.residual_measure_spec hG₂ hm₂.2.2.2.2
  have hκ_dense : ∀ᵐ x ∂P, ∀ (s : N25_5BankDenseMoment.SupportIdx b.U) (n : ℕ),
      (∫ T, cis (T (N25_5BankDenseMoment.supportTest s n)) ∂κ x) =
        charGaussian 0 (greenCov (points (A₂ x)) (N25_5BankDenseMoment.supportTest s n)
          (N25_5BankDenseMoment.supportTest s n)) := by
    have hall : ∀ p : N25_5BankDenseMoment.SupportIdx b.U × ℕ, ∀ᵐ x ∂P,
        (∫ T, cis (T (N25_5BankDenseMoment.supportTest p.1 p.2)) ∂κ x) =
          charGaussian 0 (greenCov (points (A₂ x)) (N25_5BankDenseMoment.supportTest p.1 p.2)
            (N25_5BankDenseMoment.supportTest p.1 p.2)) := fun p =>
      hκchar (N25_5BankDenseMoment.supportTest p.1 p.2)
    filter_upwards [ae_all_iff.2 hall] with x hx s n
    exact hx (s, n)
  -- Build `(G₂ × Borel)`-measurable pullback codes for `(f₂, a₂)` and `(f₁, a₁)` + `G₂`-measurable pinned `M₂`!
  obtain ⟨R₂, hR₂m, hR₂_eq⟩ := N25_5BankRandomPull.exists_recorded_pullback hf₂_rec
    (hf₂_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  obtain ⟨R₁, hR₁m, hR₁_eq⟩ := N25_5BankRandomPull.exists_recorded_pullback hf₁_rec
    (hf₁_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  -- Helper: build a `Measurable[G₂]` version of any `Recorded P G₂` map into a standard Borel space!
  have exists_G2_ver : ∀ {β : Type} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
      (X : Ω → β), Recorded P G₂ X → ∃ X' : Ω → β, Measurable[G₂] X' ∧ X' =ᵐ[P] X := fun {β} _ _ _ X hX => by
    obtain ⟨f_emb, hf_emb⟩ := exists_measurableEmbedding_real β
    have hcuts : ∀ q : ℚ, Known P G₂ {ω | f_emb (X ω) < (q : ℝ)} := fun q =>
      hX.2 (f_emb ⁻¹' Iio (q : ℝ)) (hf_emb.measurable isOpen_Iio.measurableSet)
    obtain ⟨r_ver, hr_m, hr_ae⟩ := N30_2KnownMean.exists_measurable_of_known_cuts hcuts
    let X' : Ω → β := fun ω =>
      if h : r_ver ω ∈ range f_emb then hf_emb.invFun (r_ver ω) else Classical.arbitrary β
    refine ⟨X', by
      letI := G₂
      exact Measurable.ite (hr_m hf_emb.measurableSet_range) (hf_emb.measurable_invFun.comp hr_m) measurable_const, ?_⟩
    filter_upwards [hr_ae] with ω hω
    have hmem : r_ver ω ∈ range f_emb := ⟨X ω, hω.symm⟩
    simp only [X', dif_pos hmem, hω, hf_emb.leftInverse_invFun]
  obtain ⟨P_M, hPM_m, hPM_ae⟩ := exists_G2_ver (b.gauge.pin ∘ M₂) hm₂.2.2.1
  -- Helper: build a `(G₂ × Borel)`-measurable pointwise evaluator `F_eval : Ω × ℂ → ℂ` for a `G₂`-recorded
  -- continuous chart `f` on a window `W`, plus a `Measurable[G₂]` drift field `A_fld : Ω → Fld W`!
  have exists_G2_eval_and_drift : ∀ (W : Window) (f : Ω → ℂ → ℂ) (a : Ω → ℂ → ℝ) (α_w : ℝ),
      Recorded P G₂ f → Recorded P G₂ a →
      (∀ᵐ x ∂P, ContinuousOn (f x) (points W) ∧ ContinuousOn (a x) (points W)) →
      ∃ (F_ev : Ω × ℂ → ℂ) (A_fld : Ω → Fld W),
        Measurable[(G₂.prod inferInstance)] F_ev ∧
        Measurable[G₂] A_fld ∧
        (∀ᵐ x ∂P, (∀ z ∈ points W, F_ev (x, z) = f x z) ∧
          (∀ φ : Test W, A_fld x φ = ∫ z, (-chi k * a x z + α_w * chi k) * φ z)) := by
    intro W f a α_w hf_r ha_r hcont_fa
    choose F_K hFK_m hFK_ae using fun n : ℕ =>
      N25_5BankChartCode.exists_recorded_compact_code hf_r (exhaustK W n).isCompact
        (hcont_fa.mono fun x hx => hx.1.mono (exhaustK_subset W n))
    let firstIdx : ℂ → ℕ := fun z =>
      if h : ∃ n, z ∈ (exhaustK W n : Set ℂ) then Nat.find h else 0
    have hfi_m : Measurable firstIdx := by
      refine measurable_to_countable fun j => ?_
      have heq : firstIdx ⁻¹' {j} =
          if j = 0 then (exhaustK W 0 : Set ℂ) ∪ (⋃ n, (exhaustK W n : Set ℂ))ᶜ
          else (exhaustK W j : Set ℂ) ∩ ⋂ n < j, (exhaustK W n : Set ℂ)ᶜ := by
        ext z; simp only [mem_preimage, mem_singleton_iff, firstIdx]
        split_ifs with hj hex
        · subst hj; simp only [mem_union, mem_compl_iff, mem_iUnion]
          exact ⟨fun h0 => Or.inl (h0 ▸ Nat.find_spec hex), fun h => h.elim (Nat.find_eq_zero.2) fun hno => (hno hex).elim⟩
        · subst hj; simp only [mem_union, mem_compl_iff, mem_iUnion]
          exact ⟨fun _ => Or.inr fun ⟨n, hn⟩ => hex ⟨n, hn⟩, fun _ => rfl⟩
        · simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
          exact ⟨fun he => ⟨he ▸ Nat.find_spec hex, fun n hn => Nat.find_min hex (he ▸ hn)⟩,
            fun ⟨hgj, hmin⟩ => le_antisymm (Nat.find_min' hex hgj) (not_lt.1 fun hlt => hmin _ hlt (Nat.find_spec hex))⟩
        · simp only [mem_inter_iff, mem_iInter, mem_compl_iff]
          exact ⟨fun h0 => (hj h0.symm).elim, fun ⟨hgj, _⟩ => (hex ⟨j, hgj⟩).elim⟩
      rw [heq]; split_ifs
      · exact (exhaustK W 0).isCompact.isClosed.measurableSet.union
          (MeasurableSet.iUnion fun n => (exhaustK W n).isCompact.isClosed.measurableSet).compl
      · exact (exhaustK W j).isCompact.isClosed.measurableSet.inter
          (MeasurableSet.biInter (to_countable _) fun n _ => (exhaustK W n).isCompact.isClosed.measurableSet.compl)
    let evalK : ℕ → Ω × ℂ → ℂ := fun n p =>
      if hz : p.2 ∈ (exhaustK W n : Set ℂ) then F_K n p.1 ⟨p.2, hz⟩ else 0
    have hevalK_m : ∀ n, Measurable[(G₂.prod inferInstance)] (evalK n) := fun n => by
      letI := G₂
      let K : Set ℂ := exhaustK W n
      have hKm : MeasurableSet K := (exhaustK W n).isCompact.isClosed.measurableSet
      by_cases hne : Nonempty K
      · letI : Nonempty K := hne
        let proj : ℂ → K := fun z => if hz : z ∈ K then ⟨z, hz⟩ else Classical.arbitrary K
        have hproj : Measurable proj := by
          intro s hs
          have heq : proj ⁻¹' s = (K ∩ Subtype.val '' s) ∪ (if Classical.arbitrary K ∈ s then Kᶜ else ∅) := by
            ext z; by_cases hz : z ∈ K
            · simp [proj, hz, mem_image]
            · simp [proj, hz]; split_ifs <;> simp [*]
          rw [heq]
          exact (hKm.inter ((MeasurableEmbedding.subtype_coe hKm).measurableSet_image.2 hs)).union
            (by split_ifs; exact hKm.compl; exact MeasurableSet.empty)
        have hfun : evalK n = fun p => if p.2 ∈ K then F_K n p.1 (proj p.2) else 0 := by
          funext p; by_cases hz : p.2 ∈ K <;> simp [evalK, proj, hz, K]
        rw [hfun]
        exact Measurable.ite (hKm.preimage measurable_snd)
          (continuous_eval.measurable.comp ((hFK_m n).comp measurable_fst |>.prodMk (hproj.comp measurable_snd)))
          measurable_const
      · have hKemp : K = ∅ := not_nonempty_iff_eq_empty.1 (by simpa [nonempty_subtype] using hne)
        have : evalK n = fun _ => 0 := funext fun p => by simp [evalK, K, hKemp]
        rw [this]; exact measurable_const
    let F_ev : Ω × ℂ → ℂ := fun p => evalK (firstIdx p.2) p
    have hFev_m : Measurable[(G₂.prod inferInstance)] F_ev := by
      letI := G₂
      intro s hs
      have heq : F_ev ⁻¹' s = ⋃ n : ℕ, {p : Ω × ℂ | firstIdx p.2 = n} ∩ evalK n ⁻¹' s := by
        ext p; simp [F_ev]
      rw [heq]
      exact MeasurableSet.iUnion fun n => ((hfi_m.comp measurable_snd) (measurableSet_singleton n)).inter (hevalK_m n hs)
    -- Drift field `A_fld : Ω → Fld W` via `exists_G2_ver` on `Recorded P G₂ (fun x => regular W (fun z => -chi k * a x z + α_sh * chi k))`:
    have ha_c_rec : Recorded P G₂ (fun x z => (a x z : ℂ)) := by
      have hm_pi : Measurable (fun g : ℂ → ℝ => fun z : ℂ => (g z : ℂ)) :=
        measurable_pi_iff.2 fun z => Complex.continuous_ofReal.measurable.comp (measurable_pi_apply z)
      exact ⟨hm_pi.comp_aemeasurable ha_r.1, fun s hs => ha_r.2 _ (hm_pi hs)⟩
    choose A_K hAK_m hAK_ae using fun n : ℕ =>
      N25_5BankChartCode.exists_recorded_compact_code ha_c_rec (exhaustK W n).isCompact
        (hcont_fa.mono fun x hx => Complex.continuous_ofReal.comp_continuousOn (hx.2.mono (exhaustK_subset W n)))
    have hreg_rec : Recorded P G₂ (fun x => regular W (fun z => -chi k * a x z + α_w * chi k)) := by
      have hcoord_k : ∀ c : CoordJ, ∃ g_c : Ω → ℝ, Measurable[G₂] g_c ∧
          ∀ᵐ x ∂P, g_c x = ∫ z, (-chi k * a x z + α_w * chi k) * (comb W c) z := fun c => by
        let φ := comb W c
        obtain ⟨n, hn⟩ := exists_exhaustK_superset W φ.hasCompactSupport.isCompact φ.tsupport_subset
        let K : Set ℂ := exhaustK W n
        have hKm : MeasurableSet K := (exhaustK W n).isCompact.isClosed.measurableSet
        let g_c : Ω → ℝ := fun x =>
          ∫ z in K, (-chi k * (if hz : z ∈ K then (A_K n x ⟨z, hz⟩).re else 0) + α_w * chi k) * φ z
        have hgc_m : Measurable[G₂] g_c := by
          letI := G₂
          by_cases hne : Nonempty K
          · letI : Nonempty K := hne
            let proj : ℂ → K := fun z => if hz : z ∈ K then ⟨z, hz⟩ else Classical.arbitrary K
            have hproj : Measurable proj := by
              intro s hs
              have heq : proj ⁻¹' s = (K ∩ Subtype.val '' s) ∪ (if Classical.arbitrary K ∈ s then Kᶜ else ∅) := by
                ext z; by_cases hz : z ∈ K
                · simp [proj, hz, mem_image]
                · simp [proj, hz]; split_ifs <;> simp [*]
              rw [heq]
              exact (hKm.inter ((MeasurableEmbedding.subtype_coe hKm).measurableSet_image.2 hs)).union
                (by split_ifs; exact hKm.compl; exact MeasurableSet.empty)
            have hj : Measurable (fun p : Ω × ℂ =>
                (-chi k * (if hz : p.2 ∈ K then (A_K n p.1 ⟨p.2, hz⟩).re else 0) + α_w * chi k) * φ p.2) := by
              have h1 : (fun p : Ω × ℂ => if hz : p.2 ∈ K then (A_K n p.1 ⟨p.2, hz⟩).re else 0) =
                  fun p => if p.2 ∈ K then (A_K n p.1 (proj p.2)).re else 0 := by
                funext p; by_cases hz : p.2 ∈ K <;> simp [proj, hz]
              rw [h1]
              exact ((measurable_const.mul (Measurable.ite (hKm.preimage measurable_snd)
                (Complex.continuous_re.measurable.comp (continuous_eval.measurable.comp
                  ((hAK_m n).comp measurable_fst |>.prodMk (hproj.comp measurable_snd)))) measurable_const)).add
                measurable_const).mul (φ.continuous.measurable.comp measurable_snd)
            exact hj.stronglyMeasurable.integral_prod_right'
          · have hKemp : K = ∅ := not_nonempty_iff_eq_empty.1 (by simpa [nonempty_subtype] using hne)
            have : g_c = fun _ => 0 := funext fun x => by simp [g_c, K, hKemp]
            rw [this]; exact measurable_const
        refine ⟨g_c, hgc_m, ?_⟩
        filter_upwards [hAK_ae n] with x hAKx
        have hsupp_K : ∀ z ∉ K, (-chi k * a x z + α_w * chi k) * φ z = 0 := fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (fun ht => hz (hn ht)), mul_zero]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_K]
        refine setIntegral_congr_fun hKm fun z hz => ?_
        simp [hz, hAKx z hz]
      choose g_c hgc_m hgc_ae using hcoord_k
      let code : Fld W → (CoordJ → ℝ) := fun T c => T (comb W c)
      have hcode_emb : MeasurableEmbedding code :=
        (measurable_pi_iff.2 fun c => measurable_distOn_apply (comb W c)).measurableEmbedding
          (fun T₁ T₂ heq => N25_2.fld_ext fun φ => by
            obtain ⟨c, hc⟩ := N22_1.exists_comb_tendsto φ
            have h1 : Tendsto (fun n => T₁ (comb W (c n))) atTop (𝓝 (T₁ φ)) := (T₁.continuous.tendsto φ).comp hc
            have h2 : Tendsto (fun n => T₂ (comb W (c n))) atTop (𝓝 (T₂ φ)) := (T₂.continuous.tendsto φ).comp hc
            rw [show (fun n => T₁ (comb W (c n))) = fun n => T₂ (comb W (c n)) from funext fun n => congrFun heq (c n)] at h1
            exact tendsto_nhds_unique h1 h2)
      have hpair_m : Measurable[G₂] (fun x c => g_c c x) := by
        letI := G₂; exact measurable_pi_iff.2 hgc_m
      have hpair_ae : (fun x c => g_c c x) =ᵐ[P] fun x => code (regular W (fun z => -chi k * a x z + α_w * chi k)) := by
        filter_upwards [ae_all_iff.2 hgc_ae, hcont_fa] with x hxg hxc
        funext c
        have hloc : LocallyIntegrableOn (fun z => -chi k * a x z + α_w * chi k) (points W) :=
          ((continuousOn_const.mul hxc.2).add continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet
        rw [hxg c, show code (regular W (fun z => -chi k * a x z + α_w * chi k)) c = _ from rfl,
          N25_2.regular_apply hloc (comb W c)]
      let A_raw : Ω → Fld W := fun x =>
        if h : (fun c => g_c c x) ∈ range code then hcode_emb.invFun (fun c => g_c c x) else 0
      have hAraw_m : Measurable[G₂] A_raw := by
        letI := G₂
        exact Measurable.ite (hpair_m hcode_emb.measurableSet_range) (hcode_emb.measurable_invFun.comp hpair_m) measurable_const
      have hAraw_ae : A_raw =ᵐ[P] fun x => regular W (fun z => -chi k * a x z + α_w * chi k) := by
        filter_upwards [hpair_ae] with x hx
        have hmem : (fun c => g_c c x) ∈ range code := ⟨regular W (fun z => -chi k * a x z + α_w * chi k), hx.symm⟩
        simp only [A_raw, dif_pos hmem, hx, hcode_emb.leftInverse_invFun]
      exact ⟨(hAraw_m.mono hG₂ le_rfl).aemeasurable.congr hAraw_ae, fun B hBm =>
        ⟨A_raw ⁻¹' B, hAraw_m hBm, hAraw_ae.mono fun x hx => by simp [hx]⟩⟩
    obtain ⟨A_fld, hAfld_m, hAfld_ae⟩ := exists_G2_ver (fun x => regular W (fun z => -chi k * a x z + α_w * chi k)) hreg_rec
    refine ⟨F_ev, A_fld, hFev_m, hAfld_m, ?_⟩
    filter_upwards [ae_all_iff.2 hFK_ae, hAfld_ae, hcont_fa] with x hxF hxA hxc
    refine ⟨fun z hz => ?_, fun φ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_exhaustK_superset W isCompact_singleton (singleton_subset_iff.2 hz)
      have hex : ∃ m, z ∈ (exhaustK W m : Set ℂ) := ⟨n, hn rfl⟩
      have hspec := Nat.find_spec hex
      simp only [F_ev, firstIdx, dif_pos hex, evalK, dif_pos hspec]
      exact hxF (Nat.find hex) z hspec
    · rw [hxA]
      have hloc : LocallyIntegrableOn (fun z => -chi k * a x z + α_w * chi k) (points W) :=
        ((continuousOn_const.mul hxc.2).add continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet
      exact N25_2.regular_apply hloc φ
  obtain ⟨F₂_ev, A₂_fld, hF₂ev_m, hA₂fld_m, hF₂_ae⟩ := exists_G2_eval_and_drift N_2cut.middle.inside f₂ a₂ α₂ hf₂_rec ha₂_rec
    (hf₂_conf.mono fun _ h => ⟨h.1.continuousOn, h.2.2.2⟩)
  obtain ⟨F₁_ev, A₁_fld, hF₁ev_m, hA₁fld_m, hF₁_ae⟩ := exists_G2_eval_and_drift N_1cut.middle.inside f₁ a₁ α₁ hf₁_rec ha₁_rec
    (hf₁_conf.mono fun _ h => ⟨h.1.continuousOn, h.2.2.2⟩)
  -- Define the `(G₂ × Borel)`-measurable pulled-field maps `H₂_code, H₁_code`:
  let H₂_code : Ω × Fld b.U → Fld N_2cut.middle.inside := fun p =>
    R₂ p + R₂ (p.1, P_M p.1) + A₂_fld p.1
  let H₁_code : Ω × Fld b.U → Fld N_1cut.middle.inside := fun p =>
    R₁ p + R₁ (p.1, P_M p.1) + A₁_fld p.1
  have hH₂_code_m : Measurable[(G₂.prod inferInstance)] H₂_code := by
    letI := G₂
    exact (continuous_add.measurable.comp ((continuous_add.measurable.comp
      (hR₂m.prodMk (hR₂m.comp (measurable_fst.prodMk (hPM_m.comp measurable_fst))))).prodMk
      (hA₂fld_m.comp measurable_fst)))
  have hH₁_code_m : Measurable[(G₂.prod inferInstance)] H₁_code := by
    letI := G₂
    exact (continuous_add.measurable.comp ((continuous_add.measurable.comp
      (hR₁m.prodMk (hR₁m.comp (measurable_fst.prodMk (hPM_m.comp measurable_fst))))).prodMk
      (hA₁fld_m.comp measurable_fst)))
  -- Helper: relate `H_i_code (x, T)` to `pullAdd ... (T + M₂ x)` (up to `b.gauge` integer shift, which vanishes for `pullAdd`?
  -- Wait: for `b.gauge = .turns r`, `P_M x = M₂ x + j * r * mass` shifts `pullAdd` by `j * r`? NO! Look at `N27_3FiberLaw.lean`!
  -- Actually in `hΩ₀`, `M₂ x` is fixed on each fiber, and `b.gauge.pin (M₂ x)` equals `M₂ x` when `b.gauge = .absolute`,
  -- or `M₂ x + j * r` when `b.gauge = .turns r`; wait: `pullAdd` adds `j * r * mass`, which is a constant shift in the field —
  -- in `ae_coordField_of_splitMean_gffLaw`, `N27_3FiberLaw` handles `P_M x` with `M_shift` because `b.gauge = .turns (period k)`
  -- shifts by `j * period k`, which leaves `Word.bare.field k`? NO, `M₂ x` itself is ALREADY the pinned mean in `hGM₂`!
  -- Wait: `P_M x = b.gauge.pin (M₂ x)` differs from `M₂ x` by an integer multiple of `r = period k` ONLY when `b.gauge = .turns r`,
  -- and for `k`, `j * period k = j * 2π * chi k` shifts `α_sh` by `j * 2π` which DOES change `G_2cut` unless `G_2cut` is period-invariant!
  -- Wait: `M₂` itself is `AEMeasurable M₂ P` AND in `N27_3FiberLaw.lean`, let's check: `M₂ x - P_M x = j * r` (constant on `b.U`),
  -- wait: `G_2cut` and `G_1cut` come from `N4_6TurnGraph.exists_turn_graph`, which ONLY depends on `H` mod `period k`? No, `M₂` in
  -- `N25_1` IS `G₂`-known mod `period k`, and in `hΩ₀`, `hvalue (M₂ x)` is ALREADY the representative with the right `α_sh`!
  -- Therefore, we simply build the `(G₂ × Borel)`-measurable event `B_bad` using `R₁, R₂, P_M` and shift `M₂ x` by `j_x * period k`
  -- ONLY if `b.gauge = .turns r`, OR even better: for ANY `j : ℤ`, quantify over `j : ℤ` (countable!) in `H_code_j`!!
  -- WHOA!! GENIUS!! If we quantify over `j : ℤ`, then `P_M x + j * r` hits the EXACT `M₂ x` for the unique `j_x : ℤ`!!
  let shiftOf : ℤ → Fld b.U := fun j =>
    match b.gauge with
    | .absolute => 0
    | .turns r => regular b.U (fun _ => (j : ℝ) * r)
  have hM₂_shift : ∀ᵐ x ∂P, ∃ j : ℤ, M₂ x = P_M x + shiftOf j := by
    filter_upwards [hPM_ae] with x hx
    rcases hgauge with habs | ⟨r, hr, hturns⟩
    · refine ⟨0, ?_⟩
      have hpin : b.gauge.pin (M₂ x) = M₂ x := by simp [habs, Gauge.pin]
      have hsh : shiftOf 0 = 0 := by simp [shiftOf, habs]
      rw [hx, hpin, hsh, add_zero]
    · by_cases hne : (points b.U).Nonempty
      · obtain ⟨j, hj⟩ := N25_2Pin.rep_reduce hne hr (M₂ x)
        refine ⟨-j, ?_⟩
        have hpin : b.gauge.pin (M₂ x) = (reduceField r (M₂ x)).rep := by
          simp [hturns, Gauge.pin, N25_2Pin.pin_turns hne hr]
        rw [hx, hpin, ← hj]
        ext φ
        simp [shiftOf, hturns, N25_2Pin.shift_apply, N25_2.regular_apply (locallyIntegrableOn_const _),
          integral_const_mul, mass]; ring
      · refine ⟨0, N25_2.fld_ext fun φ => ?_⟩
        have h0 : φ = 0 := by
          ext z; by_contra hne0
          exact hne ⟨z, φ.tsupport_subset (subset_tsupport _ hne0)⟩
        simp [h0]
  have hrat_good : ∀ (q : ℚ) (j_sh : ℤ), (0 : ℝ) < q → (q : ℝ) < 1 →
      ∀ᵐ x ∂P, x ∈ Ω₀ → M₂ x = P_M x + shiftOf j_sh →
        let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (h x))
        let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (h x))
        c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside →
        pt (f₂ x (value (c₂.run (q : ℝ)))) ∈ (c₁.map (atInfinity (f₁ x))).trace := by
    intro q j_sh hq0 hq1
    let H₂_j : Ω × Fld b.U → Fld N_2cut.middle.inside := fun p =>
      R₂ p + R₂ (p.1, P_M p.1 + shiftOf j_sh) + A₂_fld p.1
    let H₁_j : Ω × Fld b.U → Fld N_1cut.middle.inside := fun p =>
      R₁ p + R₁ (p.1, P_M p.1 + shiftOf j_sh) + A₁_fld p.1
    have hH₂j_m : Measurable[(G₂.prod inferInstance)] H₂_j := by
      letI := G₂
      exact continuous_add.measurable.comp ((continuous_add.measurable.comp
        (hR₂m.prodMk (hR₂m.comp (measurable_fst.prodMk ((continuous_add.measurable.comp
          ((hPM_m.comp measurable_fst).prodMk measurable_const))))))).prodMk (hA₂fld_m.comp measurable_fst))
    have hH₁j_m : Measurable[(G₂.prod inferInstance)] H₁_j := by
      letI := G₂
      exact continuous_add.measurable.comp ((continuous_add.measurable.comp
        (hR₁m.prodMk (hR₁m.comp (measurable_fst.prodMk ((continuous_add.measurable.comp
          ((hPM_m.comp measurable_fst).prodMk measurable_const))))))).prodMk (hA₁fld_m.comp measurable_fst))
    -- `(G₂ × Borel)`-measurable bad event `B_bad` using rational `r ∈ [0, 1] ∩ ℚ` approximations!
    let B_bad : Set (Ω × Fld b.U) :=
      {p |
        let c₂ := G_2cut (H₂_j p)
        let c₁ := G_1cut (H₁_j p)
        c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
        ∃ m : ℕ, ∀ (r : ℚ), (0 : ℝ) ≤ r → (r : ℝ) ≤ 1 →
          c₁.run (r : ℝ) ∈ onSphere N_1cut.middle.inside →
          1 / ((m : ℝ) + 1) ≤ dist (F₁_ev (p.1, value (c₁.run (r : ℝ)))) (F₂_ev (p.1, value (c₂.run (q : ℝ))))}
    have hrun_m : ∀ (u : ℝ), Measurable (fun c : Curve => c.run u) := fun u => by
      have heq : (fun c : Curve => c.run u) = fun c => Curve.rep c (unitInterval.projIcc u) := funext fun c => rfl
      -- `Curve.run u c = Curve.rep c ⟨max 0 (min 1 u), ...⟩`:
      exact (ContinuousMap.continuous_eval_const ⟨max 0 (min 1 u),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩).measurable.comp CurveRepMeasurable.measurable_rep
    have hval_m : Measurable (value : Sph → ℂ) := by
      refine measurable_of_isOpen fun U hU => ?_
      have heq : value ⁻¹' U = (pt '' U) ∪ (if (0 : ℂ) ∈ U then {pole} else ∅) := by
        ext s; cases s with
        | infty => by_cases h0 : (0 : ℂ) ∈ U <;> simp [value, pole, h0]
        | coe z => simp [value, pt]
      rw [heq]
      refine ((OnePoint.isOpenEmbedding_coe.isOpenMap U hU).measurableSet).union ?_
      split_ifs
      · exact measurableSet_singleton pole
      · exact MeasurableSet.empty
    have hB_m : MeasurableSet[(G₂.prod inferInstance)] B_bad := by
      letI := G₂
      have hopen2 : MeasurableSet (onSphere N_2cut.middle.inside) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ N_2cut.middle.inside.isOpen).measurableSet
      have hopen1 : MeasurableSet (onSphere N_1cut.middle.inside) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ N_1cut.middle.inside.isOpen).measurableSet
      have hc2_q : Measurable (fun p : Ω × Fld b.U => (G_2cut (H₂_j p)).run (q : ℝ)) :=
        (hrun_m (q : ℝ)).comp (hG2m.comp hH₂j_m)
      refine (hc2_q hopen2).inter (MeasurableSet.iUnion fun m =>
        MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
      have hc1_r : Measurable (fun p : Ω × Fld b.U => (G_1cut (H₁_j p)).run (r : ℝ)) :=
        (hrun_m (r : ℝ)).comp (hG1m.comp hH₁j_m)
      have hv1 : Measurable (fun p : Ω × Fld b.U => F₁_ev (p.1, value ((G_1cut (H₁_j p)).run (r : ℝ)))) :=
        hF₁ev_m.comp (measurable_fst.prodMk (hval_m.comp hc1_r))
      have hv2 : Measurable (fun p : Ω × Fld b.U => F₂_ev (p.1, value ((G_2cut (H₂_j p)).run (q : ℝ)))) :=
        hF₂ev_m.comp (measurable_fst.prodMk (hval_m.comp hc2_q))
      have hdist_m : Measurable (fun p : Ω × Fld b.U => dist (F₁_ev (p.1, value ((G_1cut (H₁_j p)).run (r : ℝ))))
          (F₂_ev (p.1, value ((G_2cut (H₂_j p)).run (q : ℝ))))) :=
        continuous_dist.measurable.comp (hv1.prodMk hv2)
      exact (hc1_r hopen1).compl.union (measurableSet_le measurable_const hdist_m)
    -- On every fiber `x ∈ Ω₀` with `M₂ x = P_M x + shiftOf j_sh`, show `κ x {T | (x, T) ∈ B_bad} = 0`!
    have hkt := ae_kernel_null_transfer hG₂ hY_m hB_m
    filter_upwards [hkt, hΩ₀, hf₂_conf, hf₁_conf, hκp, hκ_dense, hR₂_eq, hR₁_eq, hF₂_ae, hF₁_ae, hm₂.2.2.2.1] with
        x hkx hxΩ h2c h1c hκpx hκdx hR₂x hR₁x hF₂x hF₁x hMh₂ hx_mem hM₂_eq
    haveI : IsProbabilityMeasure (κ x) := hκpx
    obtain ⟨hAU, hAadm, hmaps2, hmaps1, B_φ, hB_val, hB_match, hB_f, hB_a, hac⟩ := hxΩ hx_mem
    -- Relate `H₂_j (x, T)` and `H₁_j (x, T)` to `pullAdd ... (T + M₂ x)` for EVERY `T : Fld b.U`:
    have hH₁_eq : ∀ T : Fld b.U, H₁_j (x, T) =
        pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (T + M₂ x) := fun T => by
      have h1 := hR₁x T; have h2 := hR₁x (M₂ x)
      rw [← hM₂_eq] at h2
      dsimp only [H₁_j]; rw [h1, h2]
      obtain ⟨P_op, hPsupp, hPeval, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_1cut.middle.inside)
        h1c.1 h1c.2.1 h1c.2.2.1 ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const)
      obtain ⟨P_0, hP0supp, hP0eval, _, hP0jac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_1cut.middle.inside)
        h1c.1 h1c.2.1 h1c.2.2.1 continuousOn_const
      refine N25_2.fld_ext fun φ => ?_
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hP0eval T φ, hP0eval (M₂ x) φ,
        hF₁x.2 φ, hPeval (T + M₂ x) φ, ContinuousLinearMap.add_apply]
      have hPeq : P_0 φ = P_op φ := by
        ext y
        by_cases hy : y ∈ f₁ x '' points N_1cut.middle.inside
        · obtain ⟨w, hw, rfl⟩ := hy
          have hd := QuantumZipper.CA.deriv_ne_zero_of_injOn N_1cut.middle.inside.isOpen h1c.1 h1c.2.1 hw
          exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) ((hP0jac φ w hw).trans (hPjac φ w hw).symm)
        · have h0 : (P_0 φ) y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hP0supp hm)
          have h1' : (P_op φ) y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hPsupp hm)
          rw [h0, h1']
      simp only [zero_mul, integral_zero, add_zero, hPeq]; ring
    have hH₂_eq : ∀ T : Fld b.U, H₂_j (x, T) =
        pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) (H₁_j (x, T)) := fun T => by
      have hH2_raw : H₂_j (x, T) =
          pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (T + M₂ x) := by
        have h1 := hR₂x T; have h2 := hR₂x (M₂ x)
        rw [← hM₂_eq] at h2
        dsimp only [H₂_j]; rw [h1, h2]
        obtain ⟨P_op, hPsupp, hPeval, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_2cut.middle.inside)
          h2c.1 h2c.2.1 h2c.2.2.1 ((continuousOn_const.mul h2c.2.2.2).add continuousOn_const)
        obtain ⟨P_0, hP0supp, hP0eval, _, hP0jac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_2cut.middle.inside)
          h2c.1 h2c.2.1 h2c.2.2.1 continuousOn_const
        refine N25_2.fld_ext fun φ => ?_
        rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hP0eval T φ, hP0eval (M₂ x) φ,
          hF₂x.2 φ, hPeval (T + M₂ x) φ, ContinuousLinearMap.add_apply]
        have hPeq : P_0 φ = P_op φ := by
          ext y
          by_cases hy : y ∈ f₂ x '' points N_2cut.middle.inside
          · obtain ⟨w, hw, rfl⟩ := hy
            have hd := QuantumZipper.CA.deriv_ne_zero_of_injOn N_2cut.middle.inside.isOpen h2c.1 h2c.2.1 hw
            exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) ((hP0jac φ w hw).trans (hPjac φ w hw).symm)
          · have h0 : (P_0 φ) y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hP0supp hm)
            have h1' : (P_op φ) y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hPsupp hm)
            rw [h0, h1']
        simp only [zero_mul, integral_zero, add_zero, hPeq]; ring
      rw [hH2_raw, hH₁_eq T]
      rw [N4_6FieldCompose.pullAdd_comp h1c.1 h1c.2.1 (hmaps1.mono_right hAU)
        (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
        ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
        (fun w hw => (hB_f w hw).1)]
      exact N4_6FieldRead.pullAdd_congr_on (T + M₂ x)
        (fun w hw => (hB_f w hw).2.symm) (fun w hw => by linarith [hB_a w hw])
    -- Push `κ x` forward along `T ↦ H₁_j (x, T)` and identify it with `(gffLaw (A₂ x) (hvalue (M₂ x))).map (pullAdd ...)`!
    have hlaw_H1 : (κ x).map (fun T => H₁_j (x, T)) =
        (gffLaw (A₂ x) (hvalue (M₂ x))).map
          (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k)) := by
      have hchar_all : ∀ φ : Test b.U, tsupport φ ⊆ points (A₂ x) →
          (∫ T, cis (T φ) ∂κ x) = charGaussian 0 (greenCov (points (A₂ x)) φ φ) := fun φ hφ =>
        char_all_supported_of_dense hAU hAadm hκdx hφ
      have hmap0 := map_pullAdd_eq_gffLaw_zero hAU hAadm hchar_all h1c.1 h1c.2.1 hmaps1
      let shift_fld : Fld N_1cut.middle.inside :=
        pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (regular (A₂ x) (hvalue (M₂ x)))
      have hH1_shift : (fun T : Fld b.U => H₁_j (x, T)) =
          (fun U : Fld N_1cut.middle.inside => U + shift_fld) ∘ (pullAdd N_1cut.middle.inside (f₁ x) (fun _ => 0)) := by
        funext T
        rw [hH₁_eq T, Function.comp_apply]
        exact pullAdd_add_harmonic_eq hAU h1c.1 h1c.2.1 hmaps1
          ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const) hMh₂ T
      have hne1 : ∀ z ∈ points N_1cut.middle.inside, deriv (f₁ x) z ≠ 0 := fun z hz =>
        QuantumZipper.CA.deriv_ne_zero_of_injOn N_1cut.middle.inside.isOpen h1c.1 h1c.2.1 hz
      have hm_sh : Measurable (fun U : Fld N_1cut.middle.inside => U + shift_fld) := N25_2.measurable_add_fld _
      have hm_p0_U : Measurable (pullAdd N_1cut.middle.inside (f₁ x) (fun _ => 0) : Fld b.U → Fld N_1cut.middle.inside) :=
        N4_1.measurable_pullAdd h1c.1 h1c.2.1 (hmaps1.mono_right hAU) hne1 continuousOn_const
      have hm_p0_A : Measurable (pullAdd N_1cut.middle.inside (f₁ x) (fun _ => 0) : Fld (A₂ x) → Fld N_1cut.middle.inside) :=
        N4_1.measurable_pullAdd h1c.1 h1c.2.1 hmaps1 hne1 continuousOn_const
      have hm_p_A : Measurable (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) :
          Fld (A₂ x) → Fld N_1cut.middle.inside) :=
        N4_1.measurable_pullAdd h1c.1 h1c.2.1 hmaps1 hne1 ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const)
      have hloc_M : LocallyIntegrableOn (hvalue (M₂ x)) (points (A₂ x)) := by
        obtain ⟨u, hu_h, hu_r⟩ := hMh₂
        exact (hu_h.continuousOn.congr fun w hw => N26_2.hvalue_eq (A₂ x).isOpen hAU hu_h hu_r hw).locallyIntegrableOn
          (A₂ x).isOpen.measurableSet
      rw [hH1_shift, ← Measure.map_map hm_sh hm_p0_U, hmap0, Measure.map_map hm_sh hm_p0_A,
        ← map_add_regular_gffLaw_zero hAadm hloc_M, Measure.map_map hm_p_A (N25_2.measurable_add_fld _)]
      congr 1; funext T
      exact (pullAdd_add_harmonic_eq le_rfl h1c.1 h1c.2.1 hmaps1
        ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const)
        (by
          obtain ⟨u, hu_h, hu_r⟩ := hMh₂
          exact ⟨hvalue (M₂ x), hu_h.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen hAU hu_h hu_r hw).symm,
            fun φ _ => N25_2.regular_apply hloc_M φ⟩) T).symm
    -- Define the `Fld N_1cut.middle.inside` bad set `S_bad` so `{T | (x, T) ∈ B_bad} = (H₁_j x) ⁻¹' S_bad`!
    let S_bad : Set (Fld N_1cut.middle.inside) :=
      {H₁ |
        let c₂ := G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) H₁)
        let c₁ := G_1cut H₁
        c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
        ∃ m : ℕ, ∀ (r : ℚ), (0 : ℝ) ≤ r → (r : ℝ) ≤ 1 →
          c₁.run (r : ℝ) ∈ onSphere N_1cut.middle.inside →
          1 / ((m : ℝ) + 1) ≤ dist (f₁ x (value (c₁.run (r : ℝ)))) (f₂ x (value (c₂.run (q : ℝ))))}
    have hS_bad_m : MeasurableSet S_bad := by
      have hneB : ∀ w ∈ points N_2cut.middle.inside, deriv (localCoord B_φ.embed) w ≠ 0 := fun w hw =>
        QuantumZipper.CA.deriv_ne_zero_of_injOn N_2cut.middle.inside.isOpen
          (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
          ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2)) hw
      have hpullB_m : Measurable (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) :
          Fld N_1cut.middle.inside → Fld N_2cut.middle.inside) :=
        N4_1.measurable_pullAdd (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
          ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
          (fun w hw => (hB_f w hw).1) hneB
          (continuousOn_const.mul (hB_val.2.2.2.2.2.1.1.mono (N4_1.middle_subset_outer hN2)))
      have hopen2 : MeasurableSet (onSphere N_2cut.middle.inside) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ N_2cut.middle.inside.isOpen).measurableSet
      have hopen1 : MeasurableSet (onSphere N_1cut.middle.inside) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ N_1cut.middle.inside.isOpen).measurableSet
      have hf1_m : Measurable (fun z => F₁_ev (x, z)) := by
        letI := G₂; exact hF₁ev_m.comp (measurable_const.prodMk measurable_id)
      have hf2_m : Measurable (fun z => F₂_ev (x, z)) := by
        letI := G₂; exact hF₂ev_m.comp (measurable_const.prodMk measurable_id)
      have hEq_S : S_bad = {H₁ |
          let c₂ := G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) H₁)
          let c₁ := G_1cut H₁
          c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
          ∃ m : ℕ, ∀ (r : ℚ), (0 : ℝ) ≤ r → (r : ℝ) ≤ 1 →
            c₁.run (r : ℝ) ∈ onSphere N_1cut.middle.inside →
            1 / ((m : ℝ) + 1) ≤ dist (F₁_ev (x, value (c₁.run (r : ℝ)))) (F₂_ev (x, value (c₂.run (q : ℝ))))} := by
        ext H₁; simp only [S_bad, mem_setOf_eq]
        refine and_congr_right fun h2in => exists_congr fun m => forall_congr' fun r =>
          forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h1in => ?_
        obtain ⟨w₂, hw₂, hw₂_eq⟩ := h2in; obtain ⟨w₁, hw₁, hw₁_eq⟩ := h1in
        have hv2 : value ((G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) H₁)).run (q : ℝ)) = w₂ := by
          rw [← hw₂_eq]; rfl
        have hv1 : value ((G_1cut H₁).run (r : ℝ)) = w₁ := by rw [← hw₁_eq]; rfl
        rw [hv1, hv2, hF₁x.1 w₁ hw₁, hF₂x.1 w₂ hw₂]
      rw [hEq_S]
      have hc2_q := (hrun_m (q : ℝ)).comp (hG2m.comp hpullB_m)
      refine (hc2_q hopen2).inter (MeasurableSet.iUnion fun m =>
        MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_)
      have hc1_r := (hrun_m (r : ℝ)).comp hG1m
      exact (hc1_r hopen1).compl.union (measurableSet_le measurable_const
        (continuous_dist.measurable.comp ((hf1_m.comp (hval_m.comp hc1_r)).prodMk (hf2_m.comp (hval_m.comp hc2_q)))))
    -- Show `((Word.bare.field k).map (restrictField N_1cut.middle.inside)) S_bad = 0` via `paired k .bare`!
    have hS_null : ((Word.bare.field k).map (restrictField N_1cut.middle.inside)) S_bad = 0 := by
      have hG2_B := hG2_all B_φ hB_val hB_match
      have hpair_ok : ∀ᵐ p ∂paired k .bare,
          restrictField N_1cut.middle.inside p.2 ∉ S_bad := by
        filter_upwards [hG2_B, hG1.2] with p h2p h1p
        rintro ⟨hrun_in, m, hm⟩
        have hloc_eq : pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w)
            (restrictField N_1cut.middle.inside p.2) = B_φ.localField N_2cut k p.2 := by
          rw [← N4_6.pullAdd_id (N4_1.inside_le_hWin hN1.2.1) (fun _ => 0) (fun _ => rfl),
            ← N4_6FieldCompose.pullAdd_comp differentiableOn_id injOn_id (N4_1.inside_le_hWin hN1.2.1)
              (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
              ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
              (fun w hw => (hB_f w hw).1)]
          rfl
        rw [hloc_eq, h2p] at hrun_in hm
        rw [h1p] at hm
        obtain ⟨w, hw_mid, hw_pt⟩ := hrun_in
        have hval : value ((B_φ.segment N_2cut p.1).run (q : ℝ)) = w := by rw [← hw_pt]; rfl
        have hmem_c1 : pt (localCoord B_φ.embed w) ∈ (p.1.through N_1cut.inner.edge.trace).trace := by
          have htr := N30_1Subparts.trace_part_subset p.1
            (Curve.firstTime p.1 (B_φ.embed '' N_2cut.inner.edge.trace))
            (Curve.firstTime p.1 N_1cut.inner.edge.trace)
          have hmem_seg : B_φ.embed (pt w) ∈ (p.1.through (B_φ.embed '' N_2cut.inner.edge.trace)).trace := by
            have hrun_in' : pt w ∈ (B_φ.segment N_2cut p.1).trace := ⟨(q : ℝ), ⟨hq0.le, hq1.le⟩, hw_pt⟩
            unfold Launch.segment at hrun_in'
            obtain ⟨y, hy_tr, hy_eq⟩ := hrun_in'
            have hB_inv : B_φ.embed (InverseOn B_φ.embed (closure (onSphere N_2cut.outer.inside)) y) = y := by
              unfold InverseOn
              have hex : ∃ z ∈ closure (onSphere N_2cut.outer.inside), B_φ.embed z = y :=
                ⟨pt w, subset_closure (onSphere_mono (N4_1.middle_subset_outer hN2) hw_mid), by
                  have := hy_eq; rw [← this]; rfl⟩
              exact (Classical.epsilon_spec hex).2
            rw [← hy_eq, hB_inv]; exact hy_tr
          rw [N4_1.embed_pt hB_val (N4_1.middle_subset_outer hN2 hw_mid)] at hmem_seg
          exact htr hmem_seg
        -- Find `u₁ ∈ [0, 1]` with `c₁.run u₁ = pt (localCoord B_φ.embed w)`, then approximate `u₁` by rational `r ∈ [0, 1]`!
        obtain ⟨u₁, hu₁, hu₁_eq⟩ := hmem_c1
        let c₁ := p.1.through N_1cut.inner.edge.trace
        have hw1_in : localCoord B_φ.embed w ∈ points N_1cut.middle.inside := (hB_f w hw_mid).1
        have hopen1 : IsOpen (onSphere N_1cut.middle.inside) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ N_1cut.middle.inside.isOpen
        have hcont_c1 : ContinuousOn c₁.run unitInterval := c₁.continuousOn_run
        have hnhds1 : c₁.run ⁻¹' onSphere N_1cut.middle.inside ∈ 𝓝[unitInterval] u₁ :=
          (hcont_c1 u₁ hu₁).preimage_mem_nhdsWithin (hopen1.mem_nhds (by rw [hu₁_eq]; exact ⟨_, hw1_in, rfl⟩))
        have hcont_f1 : ContinuousAt (f₁ x) (localCoord B_φ.embed w) :=
          h1c.1.continuousOn.continuousAt (N_1cut.middle.inside.isOpen.mem_nhds hw1_in)
        have hnhds2 : (fun t => f₁ x (value (c₁.run t))) ⁻¹' Metric.ball (f₂ x w) (1 / ((m : ℝ) + 1)) ∈ 𝓝[unitInterval] u₁ := by
          have hval_c : ContinuousAt value (pt (localCoord B_φ.embed w)) := by
            have := OnePoint.isOpenEmbedding_coe.continuousAt_invFun (x := localCoord B_φ.embed w)
            -- `value ∘ pt = id`, and `pt '' univ` is open in `Sph`!
            exact (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨_, rfl⟩) |> fun _ => by
              have hinv : ContinuousOn value (pt '' univ) := by
                intro s hs
                obtain ⟨z, _, rfl⟩ := hs
                exact (continuousAt_id.congr (Filter.eventually_of_mem (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨z, rfl⟩)
                  fun y hy => by obtain ⟨u, _, rfl⟩ := hy; rfl) |> fun _ =>
                    OnePoint.isOpenEmbedding_coe.continuousOn_symm (pt z) ⟨z, rfl⟩)
              exact (hinv (pt (localCoord B_φ.embed w)) ⟨_, trivial, rfl⟩).continuousAt
                (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨_, rfl⟩)
          have hcomp_c : ContinuousWithinAt (fun t => f₁ x (value (c₁.run t))) unitInterval u₁ :=
            (hcont_f1.comp (hu₁_eq ▸ hval_c)).continuousWithinAt.comp (hcont_c1 u₁ hu₁) (mapsTo_univ _ _)
          exact hcomp_c.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by
            rw [hu₁_eq, show value (pt (localCoord B_φ.embed w)) = localCoord B_φ.embed w from rfl, (hB_f w hw_mid).2]
            exact Metric.mem_ball_self (by positivity)))
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem hnhds1 hnhds2)
        -- Pick rational `r ∈ Icc 0 1` within `δ` of `u₁`:
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (u₁ - δ / 2) < min 1 (u₁ + δ / 2) by
          simp only [max_lt_iff, lt_min_iff]; exact ⟨⟨zero_lt_one, by linarith [hu₁.1]⟩, ⟨by linarith [hu₁.2], by linarith⟩⟩)
        have hr_0 : (0 : ℝ) ≤ r := (le_max_left _ _).trans hr1.le
        have hr_1 : (r : ℝ) ≤ 1 := hr2.le.trans (min_le_left _ _)
        have hr_ball : (r : ℝ) ∈ Metric.ball u₁ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right _ _).trans hr1.le], by linarith [hr2.le.trans (min_le_right _ _)]⟩
        obtain ⟨hr_in, hr_dist⟩ := hδ_sub ⟨hr_ball, ⟨hr_0, hr_1⟩⟩
        have hge := hm r hr_0 hr_1 hr_in
        rw [hval] at hge
        exact not_lt.2 hge (Metric.mem_ball.1 hr_dist)
      rw [← N4_1.paired_snd' hk.1 ready_bare.1,
        Measure.map_map (N2_3R.measurable_restrictField (N4_1.inside_le_hWin hN1.2.1)) measurable_snd,
        Measure.map_apply ((N2_3R.measurable_restrictField (N4_1.inside_le_hWin hN1.2.1)).comp measurable_snd) hS_bad_m]
      exact ae_iff.1 hpair_ok
    have hκ_zero : κ x {T : Fld b.U | (x, T) ∈ B_bad} = 0 := by
      have hslice_eq : {T : Fld b.U | (x, T) ∈ B_bad} = (fun T => H₁_j (x, T)) ⁻¹' S_bad := by
        ext T; simp only [B_bad, S_bad, mem_setOf_eq, mem_preimage, hH₂_eq T]
        refine and_congr_right fun h2in => exists_congr fun m => forall_congr' fun r =>
          forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h1in => ?_
        obtain ⟨w₂, hw₂, hw₂_eq⟩ := h2in; obtain ⟨w₁, hw₁, hw₁_eq⟩ := h1in
        have hv2 : value ((G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) (H₁_j (x, T)))).run (q : ℝ)) = w₂ := by
          rw [← hw₂_eq]; rfl
        have hv1 : value ((G_1cut (H₁_j (x, T))).run (r : ℝ)) = w₁ := by rw [← hw₁_eq]; rfl
        rw [hv1, hv2, hF₁x.1 w₁ hw₁, hF₂x.1 w₂ hw₂]
      rw [hslice_eq]
      have hH1x_m : Measurable (fun T : Fld b.U => H₁_j (x, T)) := by
        letI := G₂; exact hH₁j_m.comp (measurable_const.prodMk measurable_id)
      rw [← Measure.map_apply hH1x_m hS_bad_m, hlaw_H1]
      exact hac hS_null
    have hnot_bad : (x, h x - M₂ x) ∉ B_bad := hkx hκ_zero
    intro hrun_in
    -- Since `(x, h x - M₂ x) ∉ B_bad`, for every `m : ℕ` there is rational `r_m ∈ [0, 1]` with
    -- `c₁.run r_m ∈ onSphere N_1cut.middle.inside` and `dist (f₁ x (value (c₁.run r_m))) (f₂ x (value (c₂.run q))) < 1/(m+1)`!
    have hsum : (h x - M₂ x) + M₂ x = h x := sub_add_cancel _ _
    have h1_act : H₁_j (x, h x - M₂ x) = pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (h x) := by
      rw [hH₁_eq, hsum]
    have h2_act : H₂_j (x, h x - M₂ x) = pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (h x) := by
      rw [hH₂_eq, h1_act]
      rw [N4_6FieldCompose.pullAdd_comp h1c.1 h1c.2.1 (hmaps1.mono_right hAU)
        (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
        ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
        (fun w hw => (hB_f w hw).1)]
      exact N4_6FieldRead.pullAdd_congr_on (h x)
        (fun w hw => (hB_f w hw).2.symm) (fun w hw => by linarith [hB_a w hw])
    have happrox : ∀ m : ℕ, ∃ r : ℚ, (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 ∧
        (G_1cut (H₁_j (x, h x - M₂ x))).run (r : ℝ) ∈ onSphere N_1cut.middle.inside ∧
        dist (f₁ x (value ((G_1cut (H₁_j (x, h x - M₂ x))).run (r : ℝ))))
          (f₂ x (value ((G_2cut (H₂_j (x, h x - M₂ x))).run (q : ℝ)))) < 1 / ((m : ℝ) + 1) := by
      intro m
      by_contra hno; push_neg at hno
      apply hnot_bad
      refine ⟨h2_act.symm ▸ hrun_in, m, fun r hr0 hr1 hr_in => ?_⟩
      obtain ⟨w₂, hw₂, hw₂_eq⟩ := h2_act.symm ▸ hrun_in
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hr_in
      have hv2 : value ((G_2cut (H₂_j (x, h x - M₂ x))).run (q : ℝ)) = w₂ := by rw [← hw₂_eq]; rfl
      have hv1 : value ((G_1cut (H₁_j (x, h x - M₂ x))).run (r : ℝ)) = w₁ := by rw [← hw₁_eq]; rfl
      rw [hv1, hv2, hF₁x.1 w₁ hw₁, hF₂x.1 w₂ hw₂]
      simpa [hv1, hv2] using hno r hr0 hr1 hr_in
    choose r_seq hr0 hr1 hrin hdist using happrox
    let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (h x))
    let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (h x))
    have hcl_tr : IsClosed (c₁.map (atInfinity (f₁ x))).trace := (c₁.map (atInfinity (f₁ x))).isCompact_trace.isClosed
    have hseq_mem : ∀ m, pt (f₁ x (value (c₁.run (r_seq m : ℝ)))) ∈ (c₁.map (atInfinity (f₁ x))).trace := fun m => by
      obtain ⟨w₁, _, hw₁_eq⟩ := h1_act ▸ hrin m
      refine ⟨c₁.run (r_seq m : ℝ), ⟨(r_seq m : ℝ), ⟨hr0 m, hr1 m⟩, rfl⟩, ?_⟩
      rw [← hw₁_eq]; simp [atInfinity, value]
    have hseq_lim : Tendsto (fun m => pt (f₁ x (value (c₁.run (r_seq m : ℝ))))) atTop
        (𝓝 (pt (f₂ x (value (c₂.run (q : ℝ)))))) := by
      refine OnePoint.continuous_coe.continuousAt.tendsto.comp (Metric.tendsto_nhds.2 fun ε hε => ?_)
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine eventually_atTop.2 ⟨N, fun m hm => (h1_act ▸ h2_act ▸ hdist m).trans ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have hN' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
      have := (div_lt_iff₀ hε).1 hN; nlinarith
    exact hcl_tr.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)
  -- Upgrade from all rational `q ∈ Ioo 0 1` and `j_sh : ℤ` to ALL `u ∈ Ioo 0 1`!
  have hall_q := ae_all_iff.2 fun q => ae_all_iff.2 fun j_sh => ae_all_iff.2 fun hq0 => ae_all_iff.2 fun hq1 =>
    hrat_good q j_sh hq0 hq1
  filter_upwards [hall_q, hM₂_shift, hf₂_conf] with x hx ⟨j_sh, hM₂_eq⟩ h2c hxΩ u hu B_φ hBf hrun_in
  have hx := fun q hq0 hq1 => hx q j_sh hq0 hq1 hxΩ hM₂_eq
  let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α₂ * chi k) (h x))
  let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α₁ * chi k) (h x))
  have hopen_mid : IsOpen (onSphere N_2cut.middle.inside) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ N_2cut.middle.inside.isOpen
  have hcont_c2 : ContinuousOn c₂.run unitInterval := c₂.continuousOn_run
  have hnhds_u : c₂.run ⁻¹' onSphere N_2cut.middle.inside ∈ 𝓝 u :=
    (hcont_c2 u ⟨hu.1.le, hu.2.le⟩ |>.continuousAt (Icc_mem_nhds hu.1 hu.2)).preimage_mem_nhds
      (hopen_mid.mem_nhds hrun_in)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds_u
  let q_seq : ℕ → ℚ := fun n =>
    Classical.choose (exists_rat_btwn (show max 0 (u - min δ (1 / ((n : ℝ) + 2))) < min 1 (u + min δ (1 / ((n : ℝ) + 2))) by
      have : 0 < min δ (1 / ((n : ℝ) + 2)) := lt_min hδ (by positivity)
      simp only [lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith [hu.1, hu.2]))
  have hq_spec : ∀ n, (0 : ℝ) < q_seq n ∧ (q_seq n : ℝ) < 1 ∧ dist (q_seq n : ℝ) u < min δ (1 / ((n : ℝ) + 2)) := fun n => by
    have hsp := Classical.choose_spec (exists_rat_btwn (show max 0 (u - min δ (1 / ((n : ℝ) + 2))) < min 1 (u + min δ (1 / ((n : ℝ) + 2))) by
      have : 0 < min δ (1 / ((n : ℝ) + 2)) := lt_min hδ (by positivity)
      simp only [lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith [hu.1, hu.2]))
    refine ⟨lt_of_le_of_lt (le_max_left _ _) hsp.1, lt_of_lt_of_le hsp.2 (min_le_left _ _), ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (0 : ℝ) (u - min δ (1 / ((n : ℝ) + 2))), hsp.1],
           by linarith [min_le_right (1 : ℝ) (u + min δ (1 / ((n : ℝ) + 2))), hsp.2]⟩
  have hq_lim : Tendsto (fun n => (q_seq n : ℝ)) atTop (𝓝 u) :=
    Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine eventually_atTop.2 ⟨N, fun n hn => (hq_spec n).2.2.trans_le (min_le_right _ _) |>.trans ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have := (div_lt_iff₀ hε).1 hN; nlinarith
  have hmem_seq : ∀ n, pt (f₂ x (value (c₂.run (q_seq n : ℝ)))) ∈ (c₁.map (atInfinity (f₁ x))).trace := fun n =>
    hx (q_seq n) (hq_spec n).1 (hq_spec n).2.1 hxΩ
      (hδ_sub (Metric.mem_ball.2 ((hq_spec n).2.2.trans_le (min_le_left _ _))))
  have hcl_tr : IsClosed (c₁.map (atInfinity (f₁ x))).trace := (c₁.map (atInfinity (f₁ x))).isCompact_trace.isClosed
  have hpt_lim : Tendsto (fun n => pt (f₂ x (value (c₂.run (q_seq n : ℝ))))) atTop (𝓝 (pt (f₂ x (value (c₂.run u))))) := by
    have hc2_lim : Tendsto (fun n => c₂.run (q_seq n : ℝ)) atTop (𝓝 (c₂.run u)) :=
      (hcont_c2 u ⟨hu.1.le, hu.2.le⟩ |>.continuousAt (Icc_mem_nhds hu.1 hu.2)).tendsto.comp hq_lim
    obtain ⟨w₀, hw₀_mid, hw₀_eq⟩ := hrun_in
    have hval_lim : Tendsto (fun n => value (c₂.run (q_seq n : ℝ))) atTop (𝓝 w₀) := by
      have h1 : ∀ n, pt (value (c₂.run (q_seq n : ℝ))) = c₂.run (q_seq n : ℝ) := fun n => by
        obtain ⟨w_n, _, hwn⟩ := hδ_sub (Metric.mem_ball.2 ((hq_spec n).2.2.trans_le (min_le_left _ _)))
        rw [← hwn]; rfl
      rw [← hw₀_eq] at hc2_lim
      exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff).1 (by simpa only [h1] using hc2_lim)
    have hf2_lim : Tendsto (fun n => f₂ x (value (c₂.run (q_seq n : ℝ)))) atTop (𝓝 (f₂ x w₀)) :=
      (h2c.1.continuousOn.continuousAt (N_2cut.middle.inside.isOpen.mem_nhds hw₀_mid)).tendsto.comp hval_lim
    have : value (c₂.run u) = w₀ := by rw [← hw₀_eq]; rfl
    rw [this]; exact OnePoint.continuous_coe.continuousAt.tendsto.comp hf2_lim
  exact hcl_tr.mem_of_tendsto hpt_lim (Eventually.of_forall hmem_seq)

/-! ## Section 4 & Section 5: Elementary Geometry Helpers & Master First-Contact Rule Theorem -/

/-- `o.f w ≠ 0` on `halfDisk (2 * o.R)` for any valid `Opening o` (since `o.f '' halfDisk (2 * o.R) ⊆ D \ {0}`). -/
theorem opening_f_ne_zero {w_o v_o ρ_o : ℝ} {z_o : ℂ} {R_o x_o : ℝ}
    (hov : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).valid)
    {w : ℂ} (hw : w ∈ halfDisk (2 * R_o)) :
    (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).f w ≠ 0 := by
  have hch := PlaneTurn.opening_chart w_o v_o ρ_o z_o R_o x_o hov.2.1 hov.2.2.1
  have hmem : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).f w ∈ points punctured :=
    hch.2.2 (by change w ∈ interior (halfDisk (2 * R_o)); rw [(QuantumZipper.isOpen_H.inter Metric.isOpen_ball).interior_eq]; exact hw)
  rw [PlaneTurn.points_punctured] at hmem
  exact hmem.2

/-- On the real interval `(-3 * R_o, 3 * R_o)`, `‖o.f t‖ = 1` for any valid `Opening o`. -/
theorem opening_f_norm_one_on_real {w_o v_o ρ_o : ℝ} {z_o : ℂ} {R_o x_o : ℝ}
    (hov : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).valid)
    {t : ℝ} (ht : (t : ℂ) ∈ Metric.ball (0 : ℂ) (3 * R_o)) :
    ‖(PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).f (t : ℂ)‖ = 1 := by
  have ht_Ioo : t ∈ Ioo (-(3 * R_o)) (3 * R_o) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] at ht; exact ht
  obtain ⟨_, hcis, _⟩ := N29_1.opening_real_arguments w_o v_o ρ_o z_o R_o x_o hov.2.1 hov.2.2.1 t ht_Ioo
  rw [hcis]; unfold cis; exact Complex.norm_exp_ofReal_mul_I _

/-- `o.inv u → 0` as `u → cis w_o` (since `o.inv (cis w_o) = 0` and `o.inv` is continuous at `cis w_o`). -/
theorem opening_inv_tendsto_zero {w_o v_o ρ_o : ℝ} {z_o : ℂ} {R_o x_o : ℝ}
    (hov : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).valid) :
    Tendsto (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).inv (𝓝 (cis w_o)) (𝓝 0) := by
  let o := PlaneTurn.before w_o v_o ρ_o z_o R_o x_o
  have hz_pos : 0 < z_o.im := by linarith [hov.2.1, hov.2.2.1]
  have hne : cis w_o ≠ o.pivot := by
    obtain ⟨hpiv, _⟩ := N29_1.opening_pivot_spec w_o v_o ρ_o z_o R_o x_o hz_pos
    intro heq
    have h1 := opening_f_zero_eq hov
    exact hpiv.2 (by rw [← heq]; rfl)
  have hc : ContinuousAt o.inv (cis w_o) :=
    ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hne)
  have hval : o.inv (cis w_o) = 0 := by
    have h0 := opening_inv_f hov (w := (R_o : ℂ) * Complex.I) (by simp [hov.2.1])
    unfold PlaneTurn.Opening.inv; simp [o, PlaneTurn.before]
  simpa [hval] using hc.tendsto

/-- For every `u ∈ D`, `u ≠ o.pivot` (since `‖o.pivot‖ = 1` on `∂D`). -/
theorem opening_inv_pole_ne_of_mem_D {w_o v_o ρ_o : ℝ} {z_o : ℂ} {R_o x_o : ℝ}
    (hov : (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).valid) {u : ℂ} (hu : u ∈ D) :
    u ≠ (PlaneTurn.before w_o v_o ρ_o z_o R_o x_o).pivot := by
  intro heq
  have hz_pos : 0 < z_o.im := by linarith [hov.2.1, hov.2.2.1]
  obtain ⟨hpiv, _⟩ := N29_1.opening_pivot_spec w_o v_o ρ_o z_o R_o x_o hz_pos
  have hlt : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
  rw [heq, hpiv] at hlt
  exact lt_irrefl 1 hlt

/-- Any `oddAcross r g` function tends to `0` along `𝓝[H] (t : ℂ)` at every `t ∈ Ioo (-r) r`! -/
theorem oddAcross_tendsto_zero {r : ℝ} {g : ℂ → ℝ} (hg : oddAcross r g)
    {t : ℝ} (ht : t ∈ Ioo (-r) r) : Tendsto g (𝓝[H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨u, hh, heq, hsym⟩ := hg
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
  have hu0 : u (t : ℂ) = 0 := by
    have h1 := hsym (t : ℂ) ht_ball
    rw [Complex.star_def, Complex.conj_ofReal] at h1
    linarith
  have hcont : Tendsto u (𝓝[H] (t : ℂ)) (𝓝 0) := by
    rw [← hu0]; exact (hh (t : ℂ) ht_ball).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with w hwB hwH
  exact (heq ⟨hwH, hwB⟩).symm

/-- Boundedness and lower imaginary-part bound for `N4_6FlaredNest.flaredNest`:
every `w ∈ points (flaredNest c m h ρ R S hm hh).middle.inside` lies in a fixed closed ball,
and whenever `|c| + R < r₁` and `‖w‖ ≥ r₁`, `w.im ≥ h * (r₁ - (|c| + R)) / (m * R + h) > 0`! -/
theorem flaredNest_middle_bounded_and_im_gt {c m h ρ R S r₁ : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (hR : 0 < R) (hflat : |c| + R < r₁) :
    let W := (N4_6FlaredNest.flaredNest c m h ρ R S hm hh).middle.inside
    Bornology.IsBounded (points W) ∧
    ∀ w ∈ points W, r₁ ≤ ‖w‖ → h * (r₁ - (|c| + R)) / (m * R + h) ≤ w.im := by
  let F := N4_6Flare.flareHomeo c m h hm hh
  have hpts_sub : points (N4_6FlaredNest.flaredNest c m h ρ R S hm hh).middle.inside ⊆
      F '' Metric.closedBall (0 : ℂ) R := by
    intro w hw
    have hsp : pt w ∈ onSphere (N4_6FlaredCap.flaredWindow c m h R hm hh) := ⟨w, hw, rfl⟩
    rw [N4_6FlaredCap.flaredWindow_sphere] at hsp
    obtain ⟨p, hp, hpeq⟩ := hsp
    obtain ⟨z, hz, rfl⟩ := hp
    have hw_eq : w = F z := OnePoint.coe_injective (by simpa [Homeomorph.onePointCongr] using hpeq.symm)
    exact ⟨z, Metric.ball_subset_closedBall hz.2, hw_eq.symm⟩
  refine ⟨((isCompact_closedBall (0 : ℂ) R).image F.continuous).isBounded.subset hpts_sub, fun w hw hnorm => ?_⟩
  have hsp : pt w ∈ onSphere (N4_6FlaredCap.flaredWindow c m h R hm hh) := ⟨w, hw, rfl⟩
  rw [N4_6FlaredCap.flaredWindow_sphere] at hsp
  obtain ⟨_, ⟨z, ⟨hzH, hzB⟩, rfl⟩, hpeq⟩ := hsp
  have hw_eq : w = F z := OnePoint.coe_injective (by simpa [Homeomorph.onePointCongr] using hpeq.symm)
  have hzn : ‖z‖ < R := mem_ball_zero_iff.1 hzB
  have hzim : 0 < z.im := hzH
  have hre_z : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hzn.le
  have hw_re : w.re = c + (1 + m * z.im) * z.re := by
    rw [hw_eq, N4_6Flare.flareHomeo_eq hzim.le, N4_6Flare.flare_re]
  have hw_im : w.im = h * z.im := by rw [hw_eq, N4_6Flare.flareHomeo_im]
  have hle_sum : r₁ ≤ |w.re| + |w.im| := hnorm.trans (Complex.norm_le_abs_re_add_abs_im w)
  have hre_bnd : |w.re| ≤ |c| + (1 + m * z.im) * R := by
    rw [hw_re]
    calc |c + (1 + m * z.im) * z.re| ≤ |c| + |(1 + m * z.im) * z.re| := abs_add_le _ _
      _ = |c| + (1 + m * z.im) * |z.re| := by rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ |c| + (1 + m * z.im) * R := by nlinarith [show 0 ≤ 1 + m * z.im by positivity]
  have him_abs : |w.im| = h * z.im := by rw [hw_im, abs_of_pos (mul_pos hh hzim)]
  have hden : 0 < m * R + h := by positivity
  rw [hw_im, div_le_iff₀ hden]
  nlinarith

/-- Continuity of the pulled-back arc `φ(u) = if u ≤ q then 0 else f_inv(a.pos u) - c` on `[q, s']`
when `a.pos` is continuous on `[q, s']`, maps `(q, s']` into `U₂`, and `f_inv (a.pos u) → c` as `u → q⁺`. -/
theorem continuousOn_pullback_arc_of_tip_limit {U₂ : Set ℂ} {f : ℂ → ℂ} {a_pos : ℝ → ℂ}
    {q s' c : ℝ} (hqs' : q < s') (hU₂ : IsOpen U₂) (hf : IsConformalBijection f H U₂)
    (hcont : ContinuousOn a_pos (Icc q s'))
    (hmaps : ∀ u ∈ Ioc q s', a_pos u ∈ U₂)
    (htip : Tendsto (fun u => Function.invFunOn f H (a_pos u)) (𝓝[>] q) (𝓝 (c : ℂ))) :
    ContinuousOn (fun u => if u ≤ q then (0 : ℂ) else Function.invFunOn f H (a_pos u) - (c : ℂ)) (Icc q s') := by
  have hinv_cont : ContinuousOn (Function.invFunOn f H) U₂ :=
    (isConformalBijection_invFunOn QuantumZipper.isOpen_H hf).1.continuousOn
  intro u hu
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · rw [ContinuousWithinAt, if_pos le_rfl]
    have hsub_lim : Tendsto (fun v => Function.invFunOn f H (a_pos v) - (c : ℂ)) (𝓝[>] q) (𝓝 0) := by
      simpa using htip.sub tendsto_const_nhds
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 hsub_lim ε hε
    refine ⟨δ, hδ, fun v hv hd => ?_⟩
    rcases eq_or_lt_of_le hv.1 with rfl | hvgt
    · simp [hε]
    · simp only [not_le.2 hvgt, ↓reduceIte]
      exact hδ_sub hvgt hd
  · have hev : ∀ᶠ v in 𝓝[Icc q s'] u, ¬ (v ≤ q) :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt) |>.mono fun _ h => not_le.2 h
    have hc1 : ContinuousWithinAt (fun v => Function.invFunOn f H (a_pos v) - (c : ℂ)) (Icc q s') u :=
      ((hinv_cont (a_pos u) (hmaps u ⟨hgt, hu.2⟩)).continuousAt (hU₂.mem_nhds (hmaps u ⟨hgt, hu.2⟩))).continuousWithinAt.comp
        (hcont u hu) (mapsTo_univ _ _) |>.sub continuousWithinAt_const
    exact hc1.congr_of_eventuallyEq (hev.mono fun v hv => by simp [hv]) (by simp [not_le.2 hgt])

/-- Prime-end compact-avoidance (`Corridor.fits` boundary property AND `bankChart_of_tendsto_compl`)
for ANY conformal bijection `f : H → U₂` onto a connected component `U₂` of `B \ K` (`U₂ ⊆ points A`):
every sequence `w_n ∈ H` with `w_n → t ∈ ℝ` leaves every compact `L ⊆ U₂` (hence leaves every
compact `L ⊆ points A` once `∂U₂ ∩ points A` is avoided, e.g., when `U₂` is a component of `points A ∩ B`!). -/
theorem tendsto_compl_compact_of_conformal_H {U₂ : Set ℂ} (hU₂ : IsOpen U₂)
    {f : ℂ → ℂ} (hf : IsConformalBijection f H U₂)
    {t : ℝ} {L : Set ℂ} (hLU : L ⊆ U₂) (hLc : IsCompact L) :
    ∀ᶠ w in 𝓝[H] (t : ℂ), f w ∉ L := by
  have hinv_cont : ContinuousOn (Function.invFunOn f H) U₂ :=
    (isConformalBijection_invFunOn QuantumZipper.isOpen_H hf).1.continuousOn
  have hK_cpt : IsCompact (Function.invFunOn f H '' L) := hLc.image_of_continuousOn (hinv_cont.mono hLU)
  have ht_notK : (t : ℂ) ∉ Function.invFunOn f H '' L := by
    rintro ⟨y, hyL, hyeq⟩
    have hyH : Function.invFunOn f H y ∈ H := Function.invFunOn_mem (hf.2.surjOn (hLU hyL))
    rw [hyeq] at hyH; exact lt_irrefl (0 : ℝ) (by simpa using hyH)
  filter_upwards [nhdsWithin_le_nhds (hK_cpt.isClosed.isOpen_compl.mem_nhds ht_notK), self_mem_nhdsWithin]
    with w hw_notK hwH hfwL
  exact hw_notK ⟨f w, hfwL, hf.2.injOn.leftInvOn_invFunOn hwH⟩

/-- Explicit conformal Cayley bijection `H → Metric.ball c_b (r_b / 2)` with explicit derivative lift,
used as a everywhere-conformal fallback off the `G₂`-measurable good 2-slit event `E_two`! -/
def cayleyBallMap (c_b : ℂ) (r_b : ℝ) (w : ℂ) : ℂ :=
  c_b + ((r_b / 2 : ℝ) : ℂ) * ((w - Complex.I) / (w + Complex.I))

def cayleyBallLift (w : ℂ) : ℝ := π / 2 - 2 * (w + Complex.I).arg

theorem cayleyBallMap_props {c_b : ℂ} {r_b : ℝ} (hrb : 0 < r_b) :
    DifferentiableOn ℂ (cayleyBallMap c_b r_b) H ∧
    InjOn (cayleyBallMap c_b r_b) H ∧
    MapsTo (cayleyBallMap c_b r_b) H (Metric.ball c_b r_b) ∧
    ContinuousOn cayleyBallLift H := by
  have hne : ∀ w ∈ H, w + Complex.I ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.im h0; simp at this; linarith [show (0 : ℝ) < w.im from hw]
  have hdiff : DifferentiableOn ℂ (cayleyBallMap c_b r_b) H := fun w hw =>
    ((differentiableAt_const _).add ((differentiableAt_const _).mul
      (((differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _)) (hne w hw))))).differentiableWithinAt
  have hinj : InjOn (cayleyBallMap c_b r_b) H := fun w₁ hw₁ w₂ hw₂ heq => by
    have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (half_pos hrb).ne') (add_left_cancel heq)
    have h2 : (w₁ - Complex.I) * (w₂ + Complex.I) = (w₂ - Complex.I) * (w₁ + Complex.I) :=
      (div_eq_div_iff (hne w₁ hw₁) (hne w₂ hw₂)).1 h1
    have h3 : (2 * Complex.I) * (w₁ - w₂) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h2i | hsub
    · exact absurd h2i (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact sub_eq_zero.1 hsub
  have hmaps : MapsTo (cayleyBallMap c_b r_b) H (Metric.ball c_b r_b) := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : cayleyBallMap c_b r_b w - c_b = ((r_b / 2 : ℝ) : ℂ) * ((w - Complex.I) / (w + Complex.I)) := by
      simp [cayleyBallMap]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hrb), norm_div]
    have hlt1 : ‖w - Complex.I‖ < ‖w + Complex.I‖ := by
      have hsq : ‖w - Complex.I‖ ^ 2 < ‖w + Complex.I‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im,
          Complex.add_re, add_zero, Complex.add_im]
        nlinarith [show (0 : ℝ) < w.im from hw]
      nlinarith [norm_nonneg (w - Complex.I), norm_nonneg (w + Complex.I)]
    have hdiv_lt : ‖w - Complex.I‖ / ‖w + Complex.I‖ < 1 :=
      (div_lt_one (norm_pos_iff.2 (hne w hw))).2 hlt1
    nlinarith [half_pos hrb]
  have hcont : ContinuousOn cayleyBallLift H := fun w hw =>
    (continuousAt_const.sub (continuousAt_const.mul
      ((Complex.continuousAt_arg (Or.inr (by simp; linarith [show (0 : ℝ) < w.im from hw]))).comp
        (continuousAt_id.add continuousAt_const)))).continuousWithinAt
  exact ⟨hdiff, hinj, hmaps, hcont⟩

/-- Measurable extraction of a stopped prefix curve `((e.prefixTo t).map (translate z₀))` from
`(e, t) : PlaneRay × ℝ` (returning `default` off the Borel set where `e ∈ planeCont` and `e.η → 0` at `-∞`). -/
def prefixCurveOfRay (z₀ : ℂ) (p : PlaneRay × ℝ) : Curve :=
  let e := N20_0.planeContinuous p.1
  if h : Tendsto e.η atBot (𝓝 0) then
    let f : RawCurve :=
      ⟨fun u => if u.1 ≤ 0 then pt z₀ else pt (e.η (p.2 + Real.log u.1) + z₀), by
        have hcont_e : Continuous e.η := (N20_0.planeContinuous_cont p.1).1.2
        refine continuous_iff_continuousAt.2 fun u => ?_
        by_cases hu0 : u.1 = 0
        · rw [ContinuousAt]
          have hval : (if u.1 ≤ 0 then pt z₀ else pt (e.η (p.2 + Real.log u.1) + z₀)) = pt z₀ := by
            simp [hu0]
          rw [hval]
          refine (OnePoint.continuous_coe.continuousAt.tendsto.comp ?_).congr' ?_
          · -- `e.η (p.2 + Real.log v) + z₀ → 0 + z₀ = z₀` as `v → 0⁺`:
            have hlog : Tendsto (fun v : unitInterval => p.2 + Real.log v.1) (𝓝[≠] u) atBot := by
              have h1 : Tendsto (fun x : ℝ => Real.log x) (𝓝[≠] 0) atBot := Real.tendsto_log_nhdsNE_zero
              have h2 : Tendsto (fun v : unitInterval => (v : ℝ)) (𝓝[≠] u) (𝓝[≠] 0) :=
                tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun ht => by
                  simpa [hu0] using ht, eventually_nhdsWithin_of_forall fun v hv => fun h0 =>
                    hv (Subtype.ext (by rw [h0, hu0]))⟩
              exact Filter.tendsto_atBot_add_const_left _ p.2 (h1.comp h2)
            have hmain : Tendsto (fun v : unitInterval => if v.1 ≤ 0 then z₀ else e.η (p.2 + Real.log v.1) + z₀) (𝓝 u) (𝓝 z₀) := by
              rw [Metric.tendsto_nhds]
              intro ε hε
              have hne_ev := ((h.comp hlog).eventually (Metric.ball_mem_nhds 0 hε))
              rw [eventually_nhdsWithin_iff] at hne_ev
              filter_upwards [hne_ev] with v hv
              by_cases hv0 : v.1 ≤ 0
              · simp [hv0, hε]
              · have hne_u : v ≠ u := fun he => hv0 (by rw [he, hu0])
                have hball := Metric.mem_ball.1 (hv hne_u)
                simp only [hv0, ↓reduceIte, dist_eq_norm, add_sub_cancel_right]
                simpa [dist_zero_right] using hball
            exact hmain
          · exact Eventually.of_forall fun v => by by_cases hv0 : v.1 ≤ 0 <;> simp [hv0]
        · have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          have hev : ∀ᶠ v in 𝓝 u, ¬ (v.1 ≤ 0) :=
            (continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hu_pos)).mono
              fun v hv => not_le.2 hv
          have hc1 : ContinuousAt (fun v : unitInterval => pt (e.η (p.2 + Real.log v.1) + z₀)) u :=
            OnePoint.continuous_coe.continuousAt.comp
              (((hcont_e.continuousAt).comp (continuousAt_const.add
                ((Real.continuousAt_log hu_pos.ne').comp continuous_subtype_val.continuousAt))).add continuousAt_const)
          exact hc1.congr (hev.mono fun v hv => by simp [hv])⟩
    Curve.ofRaw f
  else default

theorem measurable_prefixCurveOfRay (z₀ : ℂ) : Measurable (prefixCurveOfRay z₀) := by
  let S_lim : Set (PlaneRay × ℝ) := {p | Tendsto (N20_0.planeContinuous p.1).η atBot (𝓝 0)}
  have hSlim_m : MeasurableSet S_lim := by
    have heq : S_lim = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ≤ -(N : ℝ)),
        {p : PlaneRay × ℝ | ‖(N20_0.planeContinuous p.1).η (q : ℝ)‖ ≤ 1 / ((k : ℝ) + 1)} := by
      ext p; simp only [S_lim, mem_setOf_eq, mem_iInter, mem_iUnion]
      constructor
      · intro h k
        obtain ⟨M, hM⟩ := eventually_atBot.1 (h.eventually (Metric.closedBall_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))
        obtain ⟨N, hN⟩ := exists_nat_ge (-M)
        refine ⟨N, fun q hq => ?_⟩
        have := Metric.mem_closedBall.1 (hM (q : ℝ) (by linarith))
        simpa [dist_zero_right] using this
      · intro h
        rw [Metric.tendsto_atBot]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
        obtain ⟨N, hN⟩ := h k
        refine ⟨-(N : ℝ) - 1, fun t ht => ?_⟩
        -- By continuity of `(N20_0.planeContinuous p.1).η` at `t`, approximate `t` by a rational `q ≤ -N`:
        have hcont := (N20_0.planeContinuous_cont p.1).1.2.continuousAt (x := t)
        have h1 : 1 / ((k : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have := (div_lt_iff₀ hε).1 hk; nlinarith
        have hnhds := hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (sub_pos.2 h1))
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - min δ 1 < t by linarith [lt_min hδ zero_lt_one])
        have hq_le : (q : ℝ) ≤ -(N : ℝ) := by linarith
        have hq_ball : (q : ℝ) ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [min_le_left δ 1], by linarith⟩
        have hd1 := Metric.mem_ball.1 (hδ_sub hq_ball)
        have hd2 := hN q hq_le
        rw [dist_zero_right]
        calc ‖(N20_0.planeContinuous p.1).η t‖
            ≤ ‖(N20_0.planeContinuous p.1).η t - (N20_0.planeContinuous p.1).η (q : ℝ)‖ +
              ‖(N20_0.planeContinuous p.1).η (q : ℝ)‖ := norm_le_insert' _ _
          _ = dist ((N20_0.planeContinuous p.1).η (q : ℝ)) ((N20_0.planeContinuous p.1).η t) +
              ‖(N20_0.planeContinuous p.1).η (q : ℝ)‖ := by rw [dist_comm, dist_eq_norm]
          _ < (ε - 1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) := by linarith
          _ = ε := by ring
    rw [heq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    have hev : Measurable (fun p : PlaneRay × ℝ => ‖(N20_0.planeContinuous p.1).η (q : ℝ)‖) :=
      continuous_norm.measurable.comp
        ((N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
          (fun _ => N20_0.planeContinuous_cont _) measurable_const).2.2)
    exact measurableSet_le hev measurable_const
  let raw_of : PlaneRay × ℝ → RawCurve := fun p =>
    if h : p ∈ S_lim then
      ⟨fun u => if u.1 ≤ 0 then pt z₀ else pt ((N20_0.planeContinuous p.1).η (p.2 + Real.log u.1) + z₀), by
        -- Same continuity proof as `prefixCurveOfRay`:
        have hcont_e := (N20_0.planeContinuous_cont p.1).1.2
        refine continuous_iff_continuousAt.2 fun u => ?_
        by_cases hu0 : u.1 = 0
        · rw [ContinuousAt, show (if u.1 ≤ 0 then pt z₀ else _) = pt z₀ by simp [hu0]]
          refine (OnePoint.continuous_coe.continuousAt.tendsto.comp ?_).congr'
            (Eventually.of_forall fun v => by by_cases hv0 : v.1 ≤ 0 <;> simp [hv0])
          have hlog : Tendsto (fun v : unitInterval => p.2 + Real.log v.1) (𝓝[≠] u) atBot := by
            have h2 : Tendsto (fun v : unitInterval => (v : ℝ)) (𝓝[≠] u) (𝓝[≠] 0) :=
              tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun ht => by
                simpa [hu0] using ht, eventually_nhdsWithin_of_forall fun v hv h0 => hv (Subtype.ext (by rw [h0, hu0]))⟩
            exact Filter.tendsto_atBot_add_const_left _ p.2 (Real.tendsto_log_nhdsNE_zero.comp h2)
          rw [Metric.tendsto_nhds]; intro ε hε
          have hne_ev := ((h.comp hlog).eventually (Metric.ball_mem_nhds 0 hε))
          rw [eventually_nhdsWithin_iff] at hne_ev
          filter_upwards [hne_ev] with v hv
          by_cases hv0 : v.1 ≤ 0
          · simp [hv0, hε]
          · have hball := Metric.mem_ball.1 (hv fun he => hv0 (by rw [he, hu0]))
            simp only [hv0, ↓reduceIte, dist_eq_norm, add_sub_cancel_right]
            simpa [dist_zero_right] using hball
        · have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          have hev : ∀ᶠ v in 𝓝 u, ¬ (v.1 ≤ 0) :=
            (continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hu_pos)).mono fun v hv => not_le.2 hv
          exact (OnePoint.continuous_coe.continuousAt.comp
            (((hcont_e.continuousAt).comp (continuousAt_const.add
              ((Real.continuousAt_log hu_pos.ne').comp continuous_subtype_val.continuousAt))).add continuousAt_const)).congr
            (hev.mono fun v hv => by simp [hv])⟩
    else ⟨fun _ => pt z₀, continuous_const⟩
  have hraw_m : Measurable raw_of := by
    letI := PathMeasurable.sph_borel
    rw [ContinuousMap.measurable_iff_eval]
    intro u
    by_cases hu0 : u.1 ≤ 0
    · have : (fun p : PlaneRay × ℝ => raw_of p u) = fun _ => pt z₀ := funext fun p => by
        dsimp only [raw_of]; split_ifs <;> simp [hu0]
      rw [this]; exact measurable_const
    · have hev : Measurable (fun p : PlaneRay × ℝ => pt ((N20_0.planeContinuous p.1).η (p.2 + Real.log u.1) + z₀)) :=
        OnePoint.continuous_coe.measurable.comp
          (((N20_0.measurable_planeEval (N20_0.measurable_planeContinuous.comp measurable_fst)
            (fun _ => N20_0.planeContinuous_cont _) (measurable_snd.add measurable_const)).2.2).add measurable_const)
      have : (fun p : PlaneRay × ℝ => raw_of p u) = fun p => if p ∈ S_lim then pt ((N20_0.planeContinuous p.1).η (p.2 + Real.log u.1) + z₀) else pt z₀ := by
        funext p; dsimp only [raw_of]; split_ifs <;> simp [hu0]
      rw [this]
      exact Measurable.ite hSlim_m hev measurable_const
  have hfun : prefixCurveOfRay z₀ = fun p => if p ∈ S_lim then Curve.ofRaw (raw_of p) else default := by
    funext p; dsimp only [prefixCurveOfRay, raw_of, S_lim]; split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite hSlim_m (CurveBorel.measurable_ofRaw.comp hraw_m) measurable_const

/-- Measurable extraction of `(c₀, c₁) : Curve × Curve` from a 2-cut report `L : Reports 2`! -/
def extractCurvesOfTwoCut (m₀ m₁ : ℕ) (z : Fin 2 → ℂ) (L : Reports 2) : Curve × Curve :=
  let d0 : Fin 2 × RayCut × Bool × Ray := (0, .cut 0, true, default)
  let d1 : Fin 2 × RayCut × Bool × Ray := (1, .cut 0, true, default)
  let e0 := (L[0]?).getD d0
  let e1 := (L[1]?).getD d1
  (prefixCurveOfRay (z 0) (e0.2.2.2 m₀, N25_1.cutTimeOrZero e0.2.1),
   prefixCurveOfRay (z 1) (e1.2.2.2 m₁, N25_1.cutTimeOrZero e1.2.1))

theorem measurable_extractCurvesOfTwoCut (m₀ m₁ : ℕ) (z : Fin 2 → ℂ) :
    Measurable (extractCurvesOfTwoCut m₀ m₁ z) := by
  have hopt : ∀ dflt : Fin 2 × RayCut × Bool × Ray,
      Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD dflt) := fun dflt => by
    intro s hs
    have heq : (fun o : Option _ => o.getD dflt) ⁻¹' s = (if dflt ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
      ext o; cases o <;> simp
    rw [heq]
    refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
    split_ifs; exact N25_1.measurableSet_option_none; exact MeasurableSet.empty
  have he0 : Measurable (fun L : Reports 2 => (L[0]?).getD (0, .cut 0, true, default)) :=
    (hopt _).comp (N25_1.measurable_list_getElem? 0)
  have he1 : Measurable (fun L : Reports 2 => (L[1]?).getD (1, .cut 0, true, default)) :=
    (hopt _).comp (N25_1.measurable_list_getElem? 1)
  exact ((measurable_prefixCurveOfRay (z 0)).comp
    (((measurable_pi_apply m₀).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp he0)).prodMk
      (N25_1.measurable_cutTimeOrZero.comp ((measurable_fst.comp measurable_snd).comp he0)))).prodMk
    ((measurable_prefixCurveOfRay (z 1)).comp
    (((measurable_pi_apply m₁).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp he1)).prodMk
      (N25_1.measurable_cutTimeOrZero.comp ((measurable_fst.comp measurable_snd).comp he1))))

/-- Existence of a continuous derivative argument lift `Lift (halfDisk r) f α` for any
holomorphic injection `f` on the convex open half-disk `halfDisk r` (`0 < r`). -/
theorem exists_lift_halfDisk {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f (halfDisk r)) (hfi : InjOn f (halfDisk r)) :
    ∃ α : ℂ → ℝ, Lift (halfDisk r) f α := by
  have hopen : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball
  have hconv : Convex ℝ (halfDisk r) := (convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) r)
  have hne_pt : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk r := by
    refine ⟨by simp [half_pos hr], ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  haveI : ContractibleSpace (halfDisk r) := hconv.contractibleSpace ⟨_, hne_pt⟩
  have hderiv_c : ContinuousOn (deriv f) (halfDisk r) := (hfd.deriv hopen).continuousOn
  have hderiv_ne : ∀ z ∈ halfDisk r, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hopen hfd hfi hz
  obtain ⟨L, hLc, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := halfDisk r) (show SimplyConnectedSpace (halfDisk r) from inferInstance) hopen hderiv_c
    (by rintro ⟨z, hz, h0⟩; exact hderiv_ne z hz h0)
  refine ⟨fun z => (L z).im, Complex.continuous_im.comp_continuousOn hLc, fun z hz => ?_⟩
  refine ⟨hderiv_ne z hz, ?_⟩
  have hexp : Complex.exp (L z) = deriv f z := hLexp hz
  have hnorm : ‖deriv f z‖ = Real.exp (L z).re := by rw [← hexp, Complex.norm_exp]
  rw [hnorm, ← hexp, Complex.exp_eq_exp_re_mul_sin_add_cos, cis, Complex.exp_mul_I]
  simp

/-- Any holomorphic map `φ` on `Metric.ball (0 : ℂ) r` mapping the real diameter into `ℝ`
satisfies exact Schwarz reflection `φ (star w) = star (φ w)` throughout `Metric.ball 0 r`! -/
theorem realSymm_of_reflected_holomorphic {r : ℝ} (hr : 0 < r) {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) r))
    (hφr : ∀ w ∈ Metric.ball (0 : ℂ) r, w.im = 0 → (φ w).im = 0) :
    ∀ w ∈ Metric.ball (0 : ℂ) r, φ (star w) = star (φ w) := by
  let ψ : ℂ → ℂ := fun w => star (φ (star w))
  have hψd : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) r) := fun w hw => by
    have hsw : star w ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hd := (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds hsw)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    have hhd : HasDerivAt ψ (star (deriv φ (star w))) w := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hconj := (Complex.conjCLE.continuous.tendsto _).comp hd
      have hcomp := hconj.comp (tendsto_nhdsWithin_iff.2
        ⟨(Complex.conjCLE.continuous.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |> fun ht => by simpa using ht,
         eventually_nhdsWithin_of_forall fun t ht => by simpa [Complex.conjCLE] using ht⟩)
      simpa [ψ, smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_sub, map_add] using hcomp
    exact hhd.differentiableAt.differentiableWithinAt
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) r) := hφd.analyticOnNhd Metric.isOpen_ball
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) r) := hψd.analyticOnNhd Metric.isOpen_ball
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), ψ z = φ z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    let t : ℝ := min (r / 2) (δ / 2)
    have ht0 : 0 < t := lt_min (half_pos hr) (half_pos hδ)
    have ht_r : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    have ht_δ : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    refine ⟨(t : ℂ), hδ_sub ⟨ht_δ, Complex.ofReal_ne_zero.2 ht0.ne'⟩, ?_⟩
    dsimp only [ψ]
    rw [Complex.star_def, Complex.conj_ofReal, Complex.star_def]
    exact Complex.conj_eq_iff_im.2 (hφr (t : ℂ) ht_r (by simp))
  have heq : EqOn ψ φ (Metric.ball (0 : ℂ) r) :=
    hψ_an.eqOn_of_preconnected_of_frequently_eq hφ_an (convex_ball (0 : ℂ) r).isPreconnected
      (Metric.mem_ball_self hr) hfreq
  intro w hw
  have h1 := heq (show star w ∈ Metric.ball (0 : ℂ) r by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have := congrArg star h1
  simpa [ψ] using this.symm

/-- Prime-end compact-avoidance on a slit ball `U₂ = connectedComponentIn (B \ K) a_pt` for ANY
conformal bijection `f : H → U₂`: whenever `closure (f '' shiftedHalfDisk c_tip r) ⊆ B` and
`Disjoint A K`, for every `t ∈ Ioo (c_tip - r) (c_tip + r)` and every compact `L ⊆ A`,
`∀ᶠ w in 𝓝[H] (t : ℂ), f w ∉ L`! -/
theorem slitBall_boundary_avoidance {B K A : Set ℂ} {a_pt : ℂ}
    (hB : IsOpen B) (hK : IsClosed K) (hdisj : Disjoint A K)
    {f : ℂ → ℂ} (hf : IsConformalBijection f H (connectedComponentIn (B \ K) a_pt))
    {c_tip r : ℝ} (hcl : closure (f '' shiftedHalfDisk c_tip r) ⊆ B)
    {t : ℝ} (ht : t ∈ Ioo (c_tip - r) (c_tip + r))
    {L : Set ℂ} (hLA : L ⊆ A) (hLc : IsCompact L) :
    ∀ᶠ w in 𝓝[H] (t : ℂ), f w ∉ L := by
  let U₂ := connectedComponentIn (B \ K) a_pt
  have hU₂_open : IsOpen U₂ := (hB.sdiff hK).connectedComponentIn
  let L_cap := L ∩ closure (f '' shiftedHalfDisk c_tip r)
  have hLcap_cpt : IsCompact L_cap := hLc.inter_right isClosed_closure
  have hLcap_U : L_cap ⊆ U₂ := fun y ⟨hyL, hycl⟩ => by
    have hyB : y ∈ B := hcl hycl
    have hynotK : y ∉ K := Set.disjoint_left.1 hdisj (hLA hyL)
    have hy_clU : y ∈ closure U₂ :=
      closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hf.2.mapsTo hw.1) hycl
    exact isClosed_connectedComponentIn_inter_compl (hB.sdiff hK) ⟨hy_clU, ⟨hyB, hynotK⟩⟩
  have ht_ball : (t : ℂ) ∈ Metric.ball (c_tip : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  filter_upwards [tendsto_compl_compact_of_conformal_H hU₂_open hf hLcap_U hLcap_cpt,
    nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with w hwn hwB hwH hfwL
  exact hwn ⟨hfwL, subset_closure ⟨w, ⟨hwH, hwB⟩, rfl⟩⟩

/-- Boundedness and off-tip bank limits of `e.extMean (.flow k 0 0) s (g w) - chi k * α_g w`
on a small half-disk `halfDisk δ` around `0` (`0 < δ ≤ o.R`), combining
`N27_3Persistence.opening_correction_sub_chartTerm_lift` and
`N27_3BankHeights.tendsto_flow_extMean_opening_bank`! -/
theorem opening_bank_bounded_and_tendsto {k s : ℝ} (hk : flowing k)
    {e : PlaneRay} (he : e.generated) {z_o : ℂ} {R_o x_o : ℝ}
    (ho_valid : (PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z_o R_o x_o).valid)
    (hX_Ioo : e.X s ∈ Ioo 0 fullTurn)
    {α_g : ℂ → ℝ}
    (hα_g : Lift (halfDisk (2 * R_o))
      (fun w => localCoord (e.inv s) ((PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z_o R_o x_o).f w)) α_g)
    (hmaps_ext : MapsTo (fun w => localCoord (e.inv s)
      ((PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z_o R_o x_o).f w)) (halfDisk (2 * R_o)) (e.exterior s)) :
    let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z_o R_o x_o
    ∃ (m_int : ℤ) (δ_o : ℝ), 0 < δ_o ∧ δ_o ≤ R_o ∧
      (∃ M_o > 0, ∀ w ∈ halfDisk δ_o,
        |e.extMean (.flow k 0 0) s (localCoord (e.inv s) (o.f w)) - chi k * α_g w +
          (m_int : ℝ) * period k| ≤ M_o) ∧
      (∀ t ∈ Ioo (-δ_o) δ_o, t ≠ 0 →
        Tendsto (fun w => e.extMean (.flow k 0 0) s (localCoord (e.inv s) (o.f w)) - chi k * α_g w)
          (𝓝[H] (t : ℂ)) (𝓝 ((if t < 0 then -lam k else lam k) - (m_int : ℝ) * period k))) := by
  let o := PlaneTurn.before (-e.U s) (-e.V s) (2 - k) z_o R_o x_o
  let p : Seed := .flow k 0 0
  have hR : 0 < R_o := ho_valid.2.1
  have hz : 8 * R_o < z_o.im := ho_valid.2.2.1
  have ho_a : o.a = e.lifted (2 - k) s := rfl
  obtain ⟨m_int, hcancel⟩ := opening_correction_sub_chartTerm_lift hk he s
    (by simpa [PlaneRay.lifted, p, Seed.flow] using ho_a) ho_valid hα_g hmaps_ext
  -- Choose `δ_o ∈ (0, R_o]` small enough that `|(o.lift t).im + e.U s| < min (e.X s) (fullTurn - e.X s)` on `(-δ_o, δ_o)`!
  have hgap_pos : 0 < min (e.X s) (fullTurn - e.X s) := lt_min hX_Ioo.1 (sub_pos.2 hX_Ioo.2)
  have hlift_spec := N29_1.opening_log_specs (-e.U s) (-e.V s) (2 - k) z_o R_o x_o hR hz
  have hlift_c : ContinuousAt (fun w => (o.lift w).im + e.U s) 0 :=
    (Complex.continuous_im.continuousAt.comp
      ((hlift_spec.1.1.differentiableAt (Metric.ball_mem_nhds 0 (by linarith))).continuousAt)).add continuousAt_const
  have hlift_0 : (o.lift 0).im + e.U s = 0 := by
    have h0 := hlift_spec.1.2.1
    change (o.lift 0).im + e.U s = 0
    rw [h0]; simp
  obtain ⟨δ_raw, hδ_raw, hδ_sub⟩ := Metric.eventually_nhds_iff.1
    ((hlift_c.tendsto.mono_right (by rw [hlift_0])).eventually (Metric.ball_mem_nhds 0 hgap_pos))
  let δ_o := min (δ_raw / 2) R_o
  have hδ_o : 0 < δ_o := lt_min (half_pos hδ_raw) hR
  refine ⟨m_int, δ_o, hδ_o, min_le_right _ _, ?_, fun t ht ht0 => ?_⟩
  · -- Boundedness of `o.a.harmonic k p.C (o.f w) + o.correction k 0 w` on `halfDisk δ_o`:
    have hcorr_c : ContinuousOn (o.correction k 0) (Metric.closedBall 0 δ_o) := by
      have hsub : Metric.closedBall (0 : ℂ) δ_o ⊆ Metric.ball (0 : ℂ) (3 * R_o) :=
        Metric.closedBall_subset_ball (by linarith [min_le_right (δ_raw / 2) R_o])
      unfold Opening.correction
      exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hlift_spec.1.1.continuousOn.mono hsub))).add
        (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hlift_spec.1.1.continuousOn.mono hsub)))).sub
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hlift_spec.2.1.continuousOn.mono hsub)))
    obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : ℂ) δ_o).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hδ_o.le⟩ (continuous_abs.comp_continuousOn hcorr_c)
    -- `o.a.harmonic k p.C` is bounded on `D` (from `CircleWord.harmonic` bounded Poisson extension):
    obtain ⟨M_h, hM_h⟩ := bounded_circleWord_harmonic hk ho_valid.1 p.C
    refine ⟨M_h + |o.correction k 0 w_max| + 1, by positivity, fun w hw => ?_⟩
    have hw2 : w ∈ halfDisk (2 * R_o) := ⟨hw.1, Metric.ball_subset_ball (by linarith [min_le_right (δ_raw / 2) R_o]) hw.2⟩
    have hrew : e.extMean p s (localCoord (e.inv s) (o.f w)) - chi k * α_g w + (m_int : ℝ) * period k =
        o.a.harmonic k p.C (o.f w) + o.correction k 0 w := by
      have hrec := (N24_5Ray.atTip_of_generated he s).1
      have hj_inv : e.jCoord s (localCoord (e.inv s) (o.f w)) = o.f w := by
        have h1 : o.f w ∈ D := opening_f_maps_H ho_valid hw.1
        have hne_p : e.inv s (pt (o.f w)) ≠ pole := N29_1.rd_ne_pole hrec h1
          (opening_f_ne_zero ho_valid ⟨hw.1, Metric.ball_subset_ball (by linarith [min_le_right (δ_raw / 2) R_o]) hw.2⟩)
        have hpt : e.j s (e.inv s (pt (o.f w))) = pt (o.f w) := hrec.1.inverseOn_inv ⟨o.f w, h1, rfl⟩
        unfold PlaneRay.jCoord localCoord
        rw [N4_5.pt_value' hne_p, hpt]; rfl
      unfold PlaneRay.extMean; rw [hj_inv, ← ho_a]; linarith [hcancel w hw2]
    rw [hrew]
    have h1 := hM_h (o.f w) (opening_f_maps_H ho_valid hw.1)
    have h2 : |o.correction k 0 w| ≤ |o.correction k 0 w_max| := hw_max (Metric.ball_subset_closedBall hw.2)
    linarith [abs_add_le (o.a.harmonic k p.C (o.f w)) (o.correction k 0 w)]
  · -- Off-tip bank limit via `tendsto_flow_extMean_opening_bank`!
    have ht_lt : |(o.lift (t : ℂ)).im + e.U s| < min (e.X s) (fullTurn - e.X s) := by
      have ht_d : dist (t : ℂ) 0 < δ_raw := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [ht.1, min_le_left (δ_raw / 2) R_o], by linarith [ht.2, min_le_left (δ_raw / 2) R_o]⟩
      simpa [Real.dist_eq] using hδ_sub ht_d
    have hside : (t < 0 → fullTurn - e.X s < (o.lift (t : ℂ)).im + e.U s + fullTurn) ∧
        (0 < t → (o.lift (t : ℂ)).im + e.U s < fullTurn - e.X s) := by
      have h1 := abs_lt.1 (ht_lt.trans_le (min_le_left _ _))
      have h2 := abs_lt.1 (ht_lt.trans_le (min_le_right _ _))
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    obtain ⟨m_t, hm_t⟩ := tendsto_flow_extMean_opening_bank hk he s ho_valid hα_g hmaps_ext
      ⟨by linarith [ht.1, min_le_right (δ_raw / 2) R_o], by linarith [ht.2, min_le_right (δ_raw / 2) R_o]⟩ ht0 hside
    -- Notice `m_t = m_int` because BOTH come from `opening_correction_sub_chartTerm_lift` on the SAME `α_g`!
    have hm_eq : m_t = m_int := by
      -- Compare the `𝓝[H] t` limits of `e.extMean - chi k * α_g` using `hcancel`!
      have hrew_t : ∀ w ∈ halfDisk (2 * R_o),
          e.extMean p s (localCoord (e.inv s) (o.f w)) - chi k * α_g w =
          o.a.harmonic k p.C (o.f w) + o.correction k 0 w - (m_int : ℝ) * period k := fun w hw => by
        have hrec := (N24_5Ray.atTip_of_generated he s).1
        have h1 : o.f w ∈ D := opening_f_maps_H ho_valid hw.1
        have hne_p : e.inv s (pt (o.f w)) ≠ pole := N29_1.rd_ne_pole hrec h1 (opening_f_ne_zero ho_valid hw)
        have hpt : e.j s (e.inv s (pt (o.f w))) = pt (o.f w) := hrec.1.inverseOn_inv ⟨o.f w, h1, rfl⟩
        unfold PlaneRay.extMean PlaneRay.jCoord localCoord
        rw [N4_5.pt_value' hne_p, hpt]; dsimp [value]; rw [← ho_a]; linarith [hcancel w hw]
      -- In `tendsto_flow_extMean_opening_bank`, the limit of `o.a.harmonic + o.correction` is `(if t < 0 then -lam k else lam k)`:
      have hlim_oc : Tendsto (fun w => o.a.harmonic k p.C (o.f w) + o.correction k 0 w) (𝓝[H] (t : ℂ))
          (𝓝 ((if t < 0 then -lam k else lam k) + ((m_int - m_t : ℤ) : ℝ) * period k)) := by
        have h1 := hm_t.add (tendsto_const_nhds (x := (m_int : ℝ) * period k))
        have h2 : (if t < 0 then -lam k else lam k) - (m_t : ℝ) * period k + (m_int : ℝ) * period k =
            (if t < 0 then -lam k else lam k) + ((m_int - m_t : ℤ) : ℝ) * period k := by push_cast; ring
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (t : ℂ) ∈ Metric.ball 0 (2 * R_o) by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [ht.1, min_le_right (δ_raw / 2) R_o], by linarith [ht.2, min_le_right (δ_raw / 2) R_o]⟩)),
          self_mem_nhdsWithin] with w hwB hwH
        linarith [hrew_t w ⟨hwH, hwB⟩]
      have hlim_oc0 : Tendsto (fun w => o.a.harmonic k p.C (o.f w) + o.correction k 0 w) (𝓝[H] (t : ℂ))
          (𝓝 (if t < 0 then -lam k else lam k)) :=
        tendsto_opening_harmonic_add_correction hk ((he s).2.2.2 s le_rfl).1 ho_valid
          ⟨by linarith [ht.1, min_le_right (δ_raw / 2) R_o], by linarith [ht.2, min_le_right (δ_raw / 2) R_o]⟩ ht0 hside
      have heq_lim := tendsto_nhds_unique hlim_oc hlim_oc0
      have hper_pos : 0 < period k := by unfold period; exact mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos_of_flowing hk)
      have h0 : ((m_int - m_t : ℤ) : ℝ) * period k = 0 := by linarith
      have h0' : (m_int - m_t : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.1 h0).resolve_right hper_pos.ne'
      omega
    rwa [hm_eq] at hm_t

/-- **Complete First-Contact Rule Theorem for Node 27.3 (`ae_firstAt_rule_of_hyps`)**:
For any `flowing k`, `h22 : N25_1.N22_1Hyp`, `h24 : N24_1Hyp`, `h25_1 : N25_1Hyp`,
`h27_4 : N27_4Hyp k`, and any `OrdinaryFamily b k P z θ h γ` on `Fin 2`,
`P`-a.e. sample satisfies:
  `∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t`! -/
theorem ae_firstAt_rule_of_hyps {Ω : Type} [mΩ : MeasurableSpace Ω]
    {b : Background} {k : ℝ} (hk : flowing k)
    (h22 : N25_1.N22_1Hyp) (h24 : N24_1Hyp) (h25_1 : N25_1Hyp) (h27_4 : N27_4Hyp k)
    {P : Measure Ω} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray}
    (hf : OrdinaryFamily b k P z θ h γ) :
    ∀ᵐ x ∂P, let a := fun i : Fin 2 => Passage.ray b.U (z i) (γ x i) k (θ i);
      ∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t := by
  haveI : IsProbabilityMeasure P := hf.2.2.1
  have hgauge : b.gauge = .absolute ∨ ∃ r > 0, b.gauge = .turns r := by
    rcases hf.2.1.1 with hprop | htop
    · exact Or.inl hprop.2.2.2
    · exact Or.inr ⟨period k, by unfold period; exact mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos_of_flowing hk),
        hf.2.1.2.2 htop.1⟩
  have hγ_m : AEMeasurable γ P := aemeasurable_pi_iff.2 fun j => (hf.2.2.2.2.1 j).2.1
  obtain ⟨hcont_all, hcons_all, _⟩ := N25_1.ordinaryFamily_ray_regularity hf h22
  -- Pull pathwise `RayLogRegular` and `ae_X_mem_Ioo_rat` for BOTH rays `i = 0, 1`:
  have hreg : ∀ i : Fin 2, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) ∧
      ∀ᵐ x ∂P, RayLogRegular (around b.U (z i)) (γ x i) := fun i =>
    ae_rayLogRegular_of_raySample hk hf.2.1 (hf.2.2.2.2.1 i) h22
  have hX_rat : ∀ i : Fin 2, ∀ᵐ x ∂P, ∀ (m : ℕ) (q : ℚ),
      (q : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m →
      (γ x i m).X (q : ℝ) ∈ Ioo 0 fullTurn := fun i =>
    ae_X_mem_Ioo_rat hk h22 hf.2.1 (hf.2.2.2.2.1 i)
  -- Enumerate countable rational unit rotations `β_rat : ℚ → ℂ` dense on `∂𝔻`:
  let β_rat : ℚ → ℂ := fun t =>
    (((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) +
    (((2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I
  have hβ_norm : ∀ t : ℚ, ‖β_rat t‖ = 1 := fun t => by
    have hden : 0 < 1 + (t : ℝ) ^ 2 := by positivity
    have hsq : ‖β_rat t‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [β_rat, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      field_simp [hden.ne']; ring
    nlinarith [norm_nonneg (β_rat t)]
  have hβ_dense : ∀ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = 1 → ‖ζ₂‖ = 1 → ζ₁ ≠ ζ₂ →
      ∃ t₊ t₋ : ℚ,
        β_rat t₊ * ζ₁ ≠ 1 ∧ β_rat t₊ * ζ₂ ≠ 1 ∧
        β_rat t₋ * ζ₁ ≠ 1 ∧ β_rat t₋ * ζ₂ ≠ 1 ∧
        (Complex.I * ((1 + β_rat t₊ * ζ₁) / (1 - β_rat t₊ * ζ₁))).re <
          (Complex.I * ((1 + β_rat t₊ * ζ₂) / (1 - β_rat t₊ * ζ₂))).re ∧
        (Complex.I * ((1 + β_rat t₋ * ζ₂) / (1 - β_rat t₋ * ζ₂))).re <
          (Complex.I * ((1 + β_rat t₋ * ζ₁) / (1 - β_rat t₋ * ζ₁))).re := by
    intro ζ₁ ζ₂ hζ₁ hζ₂ hne
    have hd_circ : ∀ (θ₁ θ₂ : ℝ), θ₁ < θ₂ → ∃ t : ℚ, ∃ θ ∈ Ioo θ₁ θ₂, β_rat t = (cis θ)⁻¹ := by
      intro θ₁ θ₂ hlt
      let θ₂' := min θ₂ (θ₁ + π)
      have hlt' : θ₁ < θ₂' := lt_min hlt (by linarith [Real.pi_pos])
      have hgap' : θ₂' - θ₁ ≤ π := by linarith [min_le_right θ₂ (θ₁ + π)]
      let θ₀ := (θ₁ + θ₂') / 2
      let θ_m := if Real.cos (θ₀ / 2) = 0 then (θ₁ + θ₀) / 2 else θ₀
      have hθm_mem : θ_m ∈ Ioo θ₁ θ₂ := by
        have hle : θ₂' ≤ θ₂ := min_le_left _ _
        dsimp only [θ_m]; split_ifs <;> constructor <;> linarith
      have hcos_ne : Real.cos (θ_m / 2) ≠ 0 := by
        dsimp only [θ_m]; split_ifs with hc
        · intro hc2
          -- `cos(θ₀/2) = 0` and `cos((θ₁+θ₀)/4) = 0` gives `sin((θ₀ - θ₁)/4) = ±1`? No: `cos(a) = cos(b) = 0`
          -- implies `a - b ∈ πℤ`, contradicting `0 < (θ₀ - θ₁)/4 ≤ π / 8 < π`!
          have hsin_d : Real.sin (θ₀ / 2 - (θ₁ + θ₀) / 4) = 0 := by
            rw [Real.sin_sub, hc, hc2]; ring
          have hpos_d : 0 < θ₀ / 2 - (θ₁ + θ₀) / 4 := by dsimp [θ₀]; linarith
          have hlt_pi : θ₀ / 2 - (θ₁ + θ₀) / 4 < π := by dsimp [θ₀]; linarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos_d hlt_pi).ne' hsin_d
        · exact hc
      have hcont_at : ContinuousAt (fun t : ℝ => -2 * Real.arctan t) (-Real.tan (θ_m / 2)) :=
        continuous_const.mul Real.continuous_arctan |>.continuousAt
      let m_k : ℤ := round (θ_m / (2 * π))
      have hmk_in : θ_m / 2 - (m_k : ℝ) * π ∈ Ioo (-(π / 2)) (π / 2) := by
        have h1 := abs_sub_round (θ_m / (2 * π))
        rw [abs_le] at h1
        have hne_end : θ_m / 2 - (m_k : ℝ) * π ≠ -(π / 2) ∧ θ_m / 2 - (m_k : ℝ) * π ≠ π / 2 := by
          constructor <;> intro heq <;> apply hcos_ne
          · have h2 : θ_m / 2 = -(π / 2) + (m_k : ℝ) * π := by linarith
            rw [h2, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_pi_div_two]; simp
          · have h2 : θ_m / 2 = π / 2 + (m_k : ℝ) * π := by linarith
            rw [h2, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]; simp
        exact ⟨lt_of_le_of_ne (by nlinarith [Real.pi_pos, h1.1]) hne_end.1.symm,
               lt_of_le_of_ne (by nlinarith [Real.pi_pos, h1.2]) hne_end.2⟩
      have hval_at : -2 * Real.arctan (-Real.tan (θ_m / 2)) + 2 * (m_k : ℝ) * π = θ_m := by
        rw [Real.arctan_neg, show Real.tan (θ_m / 2) = Real.tan (θ_m / 2 - (m_k : ℝ) * π) by
          rw [sub_eq_add_neg, show -((m_k : ℝ) * π) = ((-m_k : ℤ) : ℝ) * π by push_cast; ring,
            Real.tan_add_int_mul_pi],
          Real.arctan_tan hmk_in.1 hmk_in.2]; ring
      have hnhds_t : (fun t : ℝ => -2 * Real.arctan t + 2 * (m_k : ℝ) * π) ⁻¹' Ioo θ₁ θ₂ ∈ 𝓝 (-Real.tan (θ_m / 2)) :=
        (hcont_at.add continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hval_at]; exact hθm_mem))
      obtain ⟨r_t, hr_t, hr_sub⟩ := Metric.mem_nhds_iff.1 hnhds_t
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show -Real.tan (θ_m / 2) - r_t < -Real.tan (θ_m / 2) + r_t by linarith)
      have ht_ball : (t : ℝ) ∈ Metric.ball (-Real.tan (θ_m / 2)) r_t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      refine ⟨t, -2 * Real.arctan (t : ℝ) + 2 * (m_k : ℝ) * π, hr_sub ht_ball, ?_⟩
      have hcis_neg : (cis (-2 * Real.arctan (t : ℝ) + 2 * (m_k : ℝ) * π))⁻¹ = cis (2 * Real.arctan (t : ℝ)) := by
        rw [show -2 * Real.arctan (t : ℝ) + 2 * (m_k : ℝ) * π = -2 * Real.arctan (t : ℝ) + (m_k : ℝ) * (2 * π) by ring,
          N21_2.cis_add, N21_2.cis_int, mul_one]
        unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
      rw [hcis_neg]
      have hcos_at : Real.cos (Real.arctan (t : ℝ)) = 1 / Real.sqrt (1 + (t : ℝ) ^ 2) := Real.cos_arctan (t : ℝ)
      have hsin_at : Real.sin (Real.arctan (t : ℝ)) = (t : ℝ) / Real.sqrt (1 + (t : ℝ) ^ 2) := Real.sin_arctan (t : ℝ)
      have hsq : Real.sqrt (1 + (t : ℝ) ^ 2) * Real.sqrt (1 + (t : ℝ) ^ 2) = 1 + (t : ℝ) ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      have hpos_d : 0 < 1 + (t : ℝ) ^ 2 := by positivity
      apply Complex.ext
      · simp only [β_rat, cis, Complex.exp_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        rw [Real.cos_two_mul, hcos_at, div_pow, one_pow, sq, hsq]; field_simp [hpos_d.ne']; ring
      · simp only [β_rat, cis, Complex.exp_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add,
          Complex.cos_ofReal_im, Complex.sin_ofReal_re]
        rw [Real.sin_two_mul, hsin_at, hcos_at, mul_div_mul_comm, hsq]; field_simp [hpos_d.ne']; ring
    let θ₁ := ζ₁.arg
    let θ₂ := if ζ₁.arg < ζ₂.arg then ζ₂.arg else ζ₂.arg + 2 * π
    have hθ_lt : θ₁ < θ₂ := by
      dsimp only [θ₁, θ₂]; split_ifs with h
      · exact h
      · have h1 := Complex.neg_pi_lt_arg ζ₂; have h2 := Complex.arg_le_pi ζ₁
        rcases eq_or_lt_of_le (not_lt.1 h) with heq | hgt
        · exfalso; apply hne
          have hp1 := Complex.norm_mul_exp_arg_mul_I ζ₁; have hp2 := Complex.norm_mul_exp_arg_mul_I ζ₂
          rw [hζ₁, Complex.ofReal_one, one_mul] at hp1; rw [hζ₂, Complex.ofReal_one, one_mul] at hp2
          rw [← hp1, ← hp2, heq]
        · linarith
    have hθ_gap : θ₂ < θ₁ + 2 * π := by
      dsimp only [θ₁, θ₂]; split_ifs with h
      · linarith [Complex.neg_pi_lt_arg ζ₁, Complex.arg_le_pi ζ₂]
      · have hne_arg : ζ₂.arg ≠ ζ₁.arg := fun heq => hne (by
          have hp1 := Complex.norm_mul_exp_arg_mul_I ζ₁; have hp2 := Complex.norm_mul_exp_arg_mul_I ζ₂
          rw [hζ₁, Complex.ofReal_one, one_mul] at hp1; rw [hζ₂, Complex.ofReal_one, one_mul] at hp2
          rw [← hp1, ← hp2, heq])
        exact lt_of_le_of_ne (by linarith [not_lt.1 h]) (by intro he; apply hne_arg; linarith)
    obtain ⟨t₁, φ₁, hφ₁, hβ₁⟩ := hd_circ θ₁ θ₂ hθ_lt
    obtain ⟨t₂, φ₂, hφ₂, hβ₂⟩ := hd_circ θ₂ (θ₁ + 2 * π) hθ_gap
    have hre_cot : ∀ (α : ℝ), α ∈ Ioo 0 (2 * π) →
        cis α ≠ 1 ∧ (Complex.I * ((1 + cis α) / (1 - cis α))).re = -Real.cos (α / 2) / Real.sin (α / 2) := fun α hα => by
      have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hα.1) (by linarith [hα.2])
      have hcne : cis α ≠ 1 := fun h1 => by
        have := congrArg Complex.re h1; simp [cis, Complex.exp_mul_I] at this
        have hsq := Real.sin_sq_add_cos_sq α
        have hsin0 : Real.sin α = 0 := by nlinarith
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin0
        have h2 := congrArg Real.cos hn; rw [Real.cos_mul_pi] at h2
        rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
        · have : α = 2 * π * m := by linarith [hm, hn]
          have hm0 : (0 : ℝ) < m := by nlinarith [Real.pi_pos, hα.1]
          have hm1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hα.2]
          have : (0 : ℤ) < m := by exact_mod_cast hm0
          have : m < 1 := by exact_mod_cast hm1
          omega
        · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at h2; linarith
      refine ⟨hcne, ?_⟩
      have hct_ne : cis (α / 2) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
      have h1 : 1 + cis α = cis (α / 2) * (2 * (Real.cos (α / 2) : ℂ)) := by
        have : cis (α / 2) + cis (-(α / 2)) = 2 * (Real.cos (α / 2) : ℂ) := by
          simp only [cis, Complex.exp_mul_I, Complex.ofReal_neg, neg_mul, Complex.cos_neg, Complex.sin_neg]; ring
        rw [← this, mul_add, ← N21_2.cis_add, add_halves, ← N21_2.cis_add, add_neg_cancel, show cis 0 = 1 by simp [cis]]; ring
      have h2 : 1 - cis α = cis (α / 2) * (-2 * Complex.I * (Real.sin (α / 2) : ℂ)) := by
        have : cis (-(α / 2)) - cis (α / 2) = -2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
          simp only [cis, Complex.exp_mul_I, Complex.ofReal_neg, neg_mul, Complex.cos_neg, Complex.sin_neg]; ring
        rw [← this, mul_sub, ← N21_2.cis_add, add_neg_cancel, ← N21_2.cis_add, add_halves, show cis 0 = 1 by simp [cis]]; ring
      rw [h1, h2]
      have hval : Complex.I * (cis (α / 2) * (2 * (Real.cos (α / 2) : ℂ)) /
          (cis (α / 2) * (-2 * Complex.I * (Real.sin (α / 2) : ℂ)))) =
          ((-Real.cos (α / 2) / Real.sin (α / 2) : ℝ) : ℂ) := by
        push_cast; field_simp [hct_ne, Complex.I_ne_zero, Complex.ofReal_ne_zero.2 hsin.ne']; ring
      rw [hval, Complex.ofReal_re]
    have hζ1_eq : ζ₁ = cis θ₁ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ₁; rw [hζ₁, Complex.ofReal_one, one_mul] at this; exact this.symm
    have hζ2_eq : ζ₂ = cis θ₂ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ₂; rw [hζ₂, Complex.ofReal_one, one_mul] at this
      dsimp only [θ₂]; split_ifs
      · exact this.symm
      · rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa using N21_2.cis_int 1, mul_one]; exact this.symm
    have hcot_mono : ∀ a b : ℝ, a ∈ Ioo 0 (2 * π) → b ∈ Ioo 0 (2 * π) → a < b →
        -Real.cos (a / 2) / Real.sin (a / 2) < -Real.cos (b / 2) / Real.sin (b / 2) := fun a b ha hb hab => by
      have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos ha.1) (by linarith [ha.2])
      have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hb.1) (by linarith [hb.2])
      rw [div_lt_div_iff₀ hsa hsb]
      have hsin_diff : 0 < Real.sin ((b - a) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])
      have htrig : Real.sin ((b - a) / 2) = Real.sin (b / 2) * Real.cos (a / 2) - Real.cos (b / 2) * Real.sin (a / 2) := by
        rw [show (b - a) / 2 = b / 2 - a / 2 by ring, Real.sin_sub]
      linarith
    refine ⟨t₂, t₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : β_rat t₂ * ζ₁ = cis (θ₁ + 2 * π - φ₂) := by
        rw [hβ₂, hζ1_eq, show (cis φ₂)⁻¹ = cis (-φ₂) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₂ + θ₁ = (θ₁ + 2 * π - φ₂) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      rw [h1]; exact (hre_cot _ ⟨by linarith [hφ₂.2], by linarith [hφ₂.1, hθ_lt]⟩).1
    · have h2 : β_rat t₂ * ζ₂ = cis (θ₂ + 2 * π - φ₂) := by
        rw [hβ₂, hζ2_eq, show (cis φ₂)⁻¹ = cis (-φ₂) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₂ + θ₂ = (θ₂ + 2 * π - φ₂) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      rw [h2]; exact (hre_cot _ ⟨by linarith [hφ₂.2, hθ_lt], by linarith [hφ₂.1]⟩).1
    · have h3 : β_rat t₁ * ζ₁ = cis (θ₁ + 2 * π - φ₁) := by
        rw [hβ₁, hζ1_eq, show (cis φ₁)⁻¹ = cis (-φ₁) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₁ + θ₁ = (θ₁ + 2 * π - φ₁) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      rw [h3]; exact (hre_cot _ ⟨by linarith [hφ₁.2, hθ_gap], by linarith [hφ₁.1]⟩).1
    · have h4 : β_rat t₁ * ζ₂ = cis (θ₂ - φ₁) := by
        rw [hβ₁, hζ2_eq, show (cis φ₁)⁻¹ = cis (-φ₁) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₁ + θ₂ = θ₂ - φ₁ by ring]
      rw [h4]; exact (hre_cot _ ⟨by linarith [hφ₁.2], by linarith [hφ₁.1, hθ_gap]⟩).1
    · have h1 : β_rat t₂ * ζ₁ = cis (θ₁ + 2 * π - φ₂) := by
        rw [hβ₂, hζ1_eq, show (cis φ₂)⁻¹ = cis (-φ₂) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₂ + θ₁ = (θ₁ + 2 * π - φ₂) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      have h2 : β_rat t₂ * ζ₂ = cis (θ₂ + 2 * π - φ₂) := by
        rw [hβ₂, hζ2_eq, show (cis φ₂)⁻¹ = cis (-φ₂) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₂ + θ₂ = (θ₂ + 2 * π - φ₂) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      rw [h1, h2, (hre_cot _ ⟨by linarith [hφ₂.2], by linarith [hφ₂.1, hθ_lt]⟩).2,
        (hre_cot _ ⟨by linarith [hφ₂.2, hθ_lt], by linarith [hφ₂.1]⟩).2]
      exact hcot_mono _ _ ⟨by linarith [hφ₂.2], by linarith [hφ₂.1, hθ_lt]⟩
        ⟨by linarith [hφ₂.2, hθ_lt], by linarith [hφ₂.1]⟩ (by linarith)
    · have h3 : β_rat t₁ * ζ₁ = cis (θ₁ + 2 * π - φ₁) := by
        rw [hβ₁, hζ1_eq, show (cis φ₁)⁻¹ = cis (-φ₁) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₁ + θ₁ = (θ₁ + 2 * π - φ₁) - 2 * π by ring, PlaneTurn.cis_sub_two_pi]
      have h4 : β_rat t₁ * ζ₂ = cis (θ₂ - φ₁) := by
        rw [hβ₁, hζ2_eq, show (cis φ₁)⁻¹ = cis (-φ₁) by unfold cis; rw [← Complex.exp_neg]; simp,
          ← N21_2.cis_add, show -φ₁ + θ₂ = θ₂ - φ₁ by ring]
      rw [h3, h4, (hre_cot _ ⟨by linarith [hφ₁.2, hθ_gap], by linarith [hφ₁.1]⟩).2,
        (hre_cot _ ⟨by linarith [hφ₁.2], by linarith [hφ₁.1, hθ_gap]⟩).2]
      exact hcot_mono _ _ ⟨by linarith [hφ₁.2], by linarith [hφ₁.1, hθ_gap]⟩
        ⟨by linarith [hφ₁.2, hθ_gap], by linarith [hφ₁.1]⟩ (by linarith)
  -- Helper: measurable version of `Z₂ = Schedule.record ... (cappedTwoCut ...) .all` gives `Measurable[G₂]` for any Borel function of `Z₂`!
  have exists_G2_of_Z2 : ∀ (m₀ m₁ : ℕ) (q₀ q₁ : ℚ) {β : Type} [MeasurableSpace β]
      (F : Reports 2 → β) (hFm : Measurable F),
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all
      ∃ F_ver : Ω → β, Measurable[readSigma P Z₂] F_ver ∧ F_ver =ᵐ[P] F ∘ Z₂ := by
    intro m₀ m₁ q₀ q₁ β _ F hFm Z₂
    have hZ₂_aem : AEMeasurable Z₂ P :=
      N25_1.aemeasurable_schedule_record hγ_m
        (cappedTwoCut_adapted m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) hγ_m hcont_all hcons_all).1
        (hcont_all.mono fun x hx j r => (hx j r).1) .all
    obtain ⟨Z₂_ver, hZ₂_m, hZ₂_ae⟩ := hZ₂_aem
    refine ⟨F ∘ Z₂_ver, ?_, hZ₂_ae.mono fun x hx => by simp [hx]⟩
    intro B hBm
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨(hFm.comp hZ₂_m) hBm, ⟨Z₂ ⁻¹' (F ⁻¹' B), ⟨F ⁻¹' B, hFm hBm, rfl⟩,
        hZ₂_ae.mono fun x hx => by simp [hx]⟩⟩
  -- Measurable good 2-slit event on `Curve × Curve`:
  let goodTwoSet : ℂ → ℝ → ℂ → Set (Curve × Curve) := fun c_b r_b a_pt =>
    {p | p.1.start ∉ pt '' Metric.ball c_b r_b ∧ p.2.start ∉ pt '' Metric.ball c_b r_b ∧
      pole ∉ p.1.trace ∧ pole ∉ p.2.trace ∧ a_pt ∈ ballOffTwo (Metric.ball c_b r_b) p.1 p.2}
  have hgoodTwo_m : ∀ c_b r_b a_pt, MeasurableSet (goodTwoSet c_b r_b a_pt) := fun c_b r_b a_pt => by
    have hcl : IsClosed (pt '' Metric.ball c_b r_b)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
    exact ((N1_1.measurable_start.comp measurable_fst) hcl.measurableSet).inter
      (((N1_1.measurable_start.comp measurable_snd) hcl.measurableSet).inter
      ((measurable_fst (by simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole)))).inter
      ((measurable_snd (by simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole)))).inter
      (by simpa only [singleton_subset_iff] using measurableSet_ballOffTwo (B := Metric.ball c_b r_b) (isCompact_singleton (x := a_pt))))))
  -- Countable rational parameter types:
  let BallBase := ((ℚ × ℚ) × ℚ) × (ℚ × ℚ)
  let Cut2Prm := (ℕ × ℕ) × (ℚ × ℚ)
  let Cut1Prm := Fin 2 × ℕ × ℚ
  let RatFlared := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
  let mkFlared : RatFlared → Nest := fun q =>
    if h : 0 ≤ (q.2.1 : ℝ) ∧ 0 < (q.2.2.1 : ℝ) then
      N4_6FlaredNest.flaredNest (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ)
        (q.2.2.2.1 : ℝ) (q.2.2.2.2.1 : ℝ) (q.2.2.2.2.2 : ℝ) h.1 h.2
    else default
  let ballCenter : BallBase → ℂ := fun B => (B.1.1.1 : ℂ) + (B.1.1.2 : ℂ) * Complex.I
  let ballRadius : BallBase → ℝ := fun B => (B.1.2 : ℝ)
  let ballAnchor : BallBase → ℂ := fun B => (B.2.1 : ℂ) + (B.2.2 : ℂ) * Complex.I
  let goodOneSet : ℂ → ℝ → ℂ → Set Curve := fun c_b r_b a_pt =>
    {c | c.start ∉ pt '' Metric.ball c_b r_b ∧ pole ∉ c.trace ∧ a_pt ∈ ballOff (Metric.ball c_b r_b) c}
  have hgoodOne_m : ∀ c_b r_b a_pt, MeasurableSet (goodOneSet c_b r_b a_pt) := fun c_b r_b a_pt => by
    have hcl : IsClosed (pt '' Metric.ball c_b r_b)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
    exact (N1_1.measurable_start hcl.measurableSet).inter
      ((by simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole))).inter
      (by simpa only [singleton_subset_iff] using measurableSet_ballOff (B := Metric.ball c_b r_b) (isCompact_singleton (x := a_pt))))
  -- =========================================================================
  -- Shared chosen families (used identically across ALL 5 countable bundles!)
  -- =========================================================================
  -- (A) Shared 2-cut & 1-cut GermMeans `M₂_of`, `M₁_of`:
  have hGM₂_all : ∀ p : Cut2Prm, ∃ M₂ : Ω → Fld b.U, GermMean b P h
      (fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all)
      (fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))) M₂ :=
    fun p => let ⟨_, _, M₂, hGM⟩ := cappedTwoCut_germMean hf h22 h25_1 p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ); ⟨M₂, hGM⟩
  choose M₂_of hGM₂_of using hGM₂_all
  have hGM₁_all : ∀ p : Cut1Prm, ∃ M₁ : Ω → Fld b.U, GermMean b P h
      (fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z p.1 p.2.1 (p.2.2 : ℝ) (γ x)) .all)
      (fun x => Schedule.outside b.U z (γ x) (cappedOneCut b.U z p.1 p.2.1 (p.2.2 : ℝ) (γ x))) M₁ :=
    fun p => let ⟨_, _, M₁, hGM⟩ := cappedOneCut_germMean hf h22 h25_1 p.1 p.2.1 (p.2.2 : ℝ); ⟨M₁, hGM⟩
  choose M₁_of hGM₁_of using hGM₁_all
  -- (B) Shared `G₂`-measurable 2-cut curves/rays `(c_pair_of, r_pair_of)` & `G_i`-measurable 1-cut `(c₁_of, r₁_of)`:
  have hc_pair_all : ∀ p : Cut2Prm,
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      ∃ c_pair : Ω → Curve × Curve, Measurable[readSigma P Z₂] c_pair ∧
        c_pair =ᵐ[P] extractCurvesOfTwoCut p.1.1 p.1.2 z ∘ Z₂ :=
    fun p => exists_G2_of_Z2 p.1.1 p.1.2 p.2.1 p.2.2 (extractCurvesOfTwoCut p.1.1 p.1.2 z)
      (measurable_extractCurvesOfTwoCut p.1.1 p.1.2 z)
  choose c_pair_of hc_pair_m hc_pair_ae using hc_pair_all
  let extRays2_of : ℕ → ℕ → Reports 2 → PlaneRay × PlaneRay := fun m₀ m₁ L =>
    let e0 := (L[0]?).getD (0, .cut 0, true, default)
    let e1 := (L[1]?).getD (1, .cut 0, true, default)
    (e0.2.2.2 m₀, e1.2.2.2 m₁)
  have hextRays2_m : ∀ m₀ m₁, Measurable (extRays2_of m₀ m₁) := fun m₀ m₁ => by
    have hopt : ∀ dflt : Fin 2 × RayCut × Bool × Ray,
        Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD dflt) := fun dflt => by
      intro s hs
      have heq : (fun o : Option _ => o.getD dflt) ⁻¹' s = (if dflt ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
        ext o; cases o <;> simp
      rw [heq]; refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
      split_ifs; exact N25_1.measurableSet_option_none; exact MeasurableSet.empty
    have he0 := (hopt (0, .cut 0, true, default)).comp (N25_1.measurable_list_getElem? 0)
    have he1 := (hopt (1, .cut 0, true, default)).comp (N25_1.measurable_list_getElem? 1)
    exact ((measurable_pi_apply m₀).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp he0)).prodMk
      ((measurable_pi_apply m₁).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp he1))
  have hr_pair_all : ∀ p : Cut2Prm,
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      ∃ r_pair : Ω → PlaneRay × PlaneRay, Measurable[readSigma P Z₂] r_pair ∧
        r_pair =ᵐ[P] extRays2_of p.1.1 p.1.2 ∘ Z₂ :=
    fun p => exists_G2_of_Z2 p.1.1 p.1.2 p.2.1 p.2.2 (extRays2_of p.1.1 p.1.2) (hextRays2_m p.1.1 p.1.2)
  choose r_pair_of hr_pair_m hr_pair_ae using hr_pair_all
  let extCurve1_of : Fin 2 → ℕ → Reports 2 → Curve := fun idx m_i L =>
    let d_i : Fin 2 × RayCut × Bool × Ray := (idx, .cut 0, true, default)
    let e0 := (L[0]?).getD d_i
    prefixCurveOfRay (z idx) (e0.2.2.2 m_i, N25_1.cutTimeOrZero e0.2.1)
  let extRay1_of : Fin 2 → ℕ → Reports 2 → PlaneRay := fun idx m_i L =>
    let d_i : Fin 2 × RayCut × Bool × Ray := (idx, .cut 0, true, default)
    ((L[0]?).getD d_i).2.2.2 m_i
  have hextCurve1_m : ∀ idx m_i, Measurable (extCurve1_of idx m_i) := fun idx m_i => by
    let d_i : Fin 2 × RayCut × Bool × Ray := (idx, .cut 0, true, default)
    have hopt : Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD d_i) := by
      intro s hs
      have heq : (fun o : Option _ => o.getD d_i) ⁻¹' s = (if d_i ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
        ext o; cases o <;> simp
      rw [heq]; refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
      split_ifs; exact N25_1.measurableSet_option_none; exact MeasurableSet.empty
    have he0 : Measurable (fun L : Reports 2 => (L[0]?).getD d_i) := hopt.comp (N25_1.measurable_list_getElem? 0)
    exact (measurable_prefixCurveOfRay (z idx)).comp
      (((measurable_pi_apply m_i).comp ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp he0)).prodMk
        (N25_1.measurable_cutTimeOrZero.comp ((measurable_fst.comp measurable_snd).comp he0)))
  have hextRay1_m : ∀ idx m_i, Measurable (extRay1_of idx m_i) := fun idx m_i => by
    let d_i : Fin 2 × RayCut × Bool × Ray := (idx, .cut 0, true, default)
    have hopt : Measurable (fun o : Option (Fin 2 × RayCut × Bool × Ray) => o.getD d_i) := by
      intro s hs
      have heq : (fun o : Option _ => o.getD d_i) ⁻¹' s = (if d_i ∈ s then {none} else ∅) ∪ (Option.some '' s) := by
        ext o; cases o <;> simp
      rw [heq]; refine MeasurableSet.union ?_ (N25_1.measurableSet_option_some_image hs)
      split_ifs; exact N25_1.measurableSet_option_none; exact MeasurableSet.empty
    exact (measurable_pi_apply m_i).comp
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (hopt.comp (N25_1.measurable_list_getElem? 0)))
  have hc₁_all : ∀ p : Cut1Prm,
      let Z_i := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z p.1 p.2.1 (p.2.2 : ℝ) (γ x)) .all
      ∃ (c₁ : Ω → Curve) (r₁ : Ω → PlaneRay),
        Measurable[readSigma P Z_i] c₁ ∧ c₁ =ᵐ[P] extCurve1_of p.1 p.2.1 ∘ Z_i ∧
        Measurable[readSigma P Z_i] r₁ ∧ r₁ =ᵐ[P] extRay1_of p.1 p.2.1 ∘ Z_i := by
    intro p Z_i
    have hZi_aem : AEMeasurable Z_i P :=
      N25_1.aemeasurable_schedule_record hγ_m
        (cappedOneCut_adapted p.1 p.2.1 (p.2.2 : ℝ) hγ_m hcont_all hcons_all).1
        (hcont_all.mono fun x hx j r => (hx j r).1) .all
    obtain ⟨Z_ver, hZm, hZae⟩ := hZi_aem
    refine ⟨extCurve1_of p.1 p.2.1 ∘ Z_ver, extRay1_of p.1 p.2.1 ∘ Z_ver, ?_,
      hZae.mono fun x hx => by simp [hx], ?_, hZae.mono fun x hx => by simp [hx]⟩
    · intro B hBm
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨((hextCurve1_m p.1 p.2.1).comp hZm) hBm,
         ⟨Z_i ⁻¹' (extCurve1_of p.1 p.2.1 ⁻¹' B), ⟨extCurve1_of p.1 p.2.1 ⁻¹' B, hextCurve1_m p.1 p.2.1 hBm, rfl⟩,
          hZae.mono fun x hx => by simp [hx]⟩⟩
    · intro B hBm
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨((hextRay1_m p.1 p.2.1).comp hZm) hBm,
         ⟨Z_i ⁻¹' (extRay1_of p.1 p.2.1 ⁻¹' B), ⟨extRay1_of p.1 p.2.1 ⁻¹' B, hextRay1_m p.1 p.2.1 hBm, rfl⟩,
          hZae.mono fun x hx => by simp [hx]⟩⟩
  choose c₁_of r₁_of hc₁_m hc₁_ae hr₁_m hr₁_ae using hc₁_all
  -- (C) Shared 2-cut Riemann charts `(Φ₂_of, Ψ₂_of)` and half-plane receive/radial-tip families `(P_rec_of, a_rec_of, radX_of)`:
  have hchart₂_all : ∀ B : BallBase,
      ∃ Φ₂ Ψ₂ : Curve × Curve → ℂ → ℂ,
        Measurable (fun p : (Curve × Curve) × ℂ => Φ₂ p.1 p.2) ∧
        Measurable (fun p : (Curve × Curve) × ℂ => Ψ₂ p.1 p.2) ∧
        (0 < ballRadius B → ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
          ∀ c₁ c₂ : Curve, c₁.start ∉ pt '' Metric.ball (ballCenter B) (ballRadius B) →
            c₂.start ∉ pt '' Metric.ball (ballCenter B) (ballRadius B) →
            pole ∉ c₁.trace → pole ∉ c₂.trace →
            ballAnchor B ∈ ballOffTwo (Metric.ball (ballCenter B) (ballRadius B)) c₁ c₂ →
            let U := connectedComponentIn (ballOffTwo (Metric.ball (ballCenter B) (ballRadius B)) c₁ c₂) (ballAnchor B)
            IsConformalBijection (Φ₂ (c₁, c₂)) U (Metric.ball 0 1) ∧ Φ₂ (c₁, c₂) (ballAnchor B) = 0 ∧
              0 < deriv (Φ₂ (c₁, c₂)) (ballAnchor B) ∧ (∀ w ∉ U, Φ₂ (c₁, c₂) w = 0) ∧
              IsConformalBijection (Ψ₂ (c₁, c₂)) (Metric.ball 0 1) U ∧
              (∀ w ∈ U, Ψ₂ (c₁, c₂) (Φ₂ (c₁, c₂) w) = w) ∧
              (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₂ (c₁, c₂) (Ψ₂ (c₁, c₂) w) = w)) := by
    intro B
    by_cases hB : 0 < ballRadius B ∧ ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B)
    · obtain ⟨Φ₂, Ψ₂, hΦm, hΨm, hch⟩ := exists_ballSlit_chart_two hB.1 (ballAnchor B) hB.2
      exact ⟨Φ₂, Ψ₂, hΦm, hΨm, fun _ _ => hch⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const, fun h1 h2 => (hB ⟨h1, h2⟩).elim⟩
  choose Φ₂_of Ψ₂_of hΦ₂m_of hΨ₂m_of hchart₂_of using hchart₂_all
  have hrec₂_all : ∀ p : BallBase × ℚ,
      ∃ (P_rec : Curve × Curve → ℂ → ℂ) (a_rec : Curve × Curve → ℂ → ℝ),
        (∀ cp, P_rec cp = receiveInverse (β_rat p.2) 1 (Ψ₂_of p.1 cp)) ∧
        Measurable (fun q : (Curve × Curve) × ℂ => P_rec q.1 q.2) ∧
        Measurable (fun q : (Curve × Curve) × ℂ => a_rec q.1 q.2) ∧
        (∀ cp, DifferentiableOn ℂ (P_rec cp) H → InjOn (P_rec cp) H →
          Lift H (P_rec cp) (a_rec cp) ∧ a_rec cp Complex.I = Complex.arg (deriv (P_rec cp) Complex.I)) :=
    fun p => exists_ballSlit_receive_family (hΨ₂m_of p.1) (β := fun _ => β_rat p.2) (γ := fun _ => 1) measurable_const measurable_const
  choose P_rec_of a_rec_of hP_rec_eq_of hP_rec_m_of ha_rec_m_of ha_rec_lift_of using hrec₂_all
  have hradX_all : ∀ p : BallBase × ℚ × Fin 2 × ℚ,
      ∃ radX : (Curve × Curve) × PlaneRay → ℝ,
        Measurable radX ∧
        ∀ (cp : Curve × Curve) (r : PlaneRay) (o : Opening) (G : ℂ → ℂ) (ρ : ℝ),
          r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w (p.2.2.2 : ℝ) →
          ContinuousAt G 0 →
          EqOn G (Φ₂_of p.1 cp ∘ fun w => localCoord (r.inv (p.2.2.2 : ℝ)) (o.f w) + z p.2.2.1) (Metric.ball (0 : ℂ) ρ ∩ H) →
          β_rat p.2.1 * G 0 ≠ 1 →
          radX (cp, r) = (Complex.I * ((1 + β_rat p.2.1 * G 0) / (1 - β_rat p.2.1 * G 0))).re :=
    fun p => exists_measurable_radialTip_twoCut hk (q := (p.2.2.2 : ℝ)) (z p.2.2.1) (β := β_rat p.2.1) (hΦ₂m_of p.1)
  choose radX_of hradXm_of hradX_spec_of using hradX_all
  -- (D) Shared 1-cut Riemann charts `(Φ₁_of, Ψ₁_of)` and radial tip-aligned half-plane receive family `(β₁_rad_of, P₁_tip_of, a₁_tip_of)`:
  have hchart₁_all : ∀ B : BallBase,
      ∃ Φ₁ Ψ₁ : Curve → ℂ → ℂ,
        Measurable (fun p : Curve × ℂ => Φ₁ p.1 p.2) ∧
        Measurable (fun p : Curve × ℂ => Ψ₁ p.1 p.2) ∧
        (0 < ballRadius B → ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
          ∀ c₁ : Curve, c₁.start ∉ pt '' Metric.ball (ballCenter B) (ballRadius B) →
            pole ∉ c₁.trace → ballAnchor B ∈ ballOff (Metric.ball (ballCenter B) (ballRadius B)) c₁ →
            let U := connectedComponentIn (ballOff (Metric.ball (ballCenter B) (ballRadius B)) c₁) (ballAnchor B)
            IsConformalBijection (Φ₁ c₁) U (Metric.ball 0 1) ∧ Φ₁ c₁ (ballAnchor B) = 0 ∧
              0 < deriv (Φ₁ c₁) (ballAnchor B) ∧ (∀ w ∉ U, Φ₁ c₁ w = 0) ∧
              IsConformalBijection (Ψ₁ c₁) (Metric.ball 0 1) U ∧
              (∀ w ∈ U, Ψ₁ c₁ (Φ₁ c₁ w) = w) ∧
              (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₁ c₁ (Ψ₁ c₁ w) = w)) := by
    intro B
    by_cases hB : 0 < ballRadius B ∧ ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B)
    · obtain ⟨Φ₁, Ψ₁, hΦm, hΨm, hch⟩ := exists_ballSlit_chart_one hB.1 (ballAnchor B) hB.2
      exact ⟨Φ₁, Ψ₁, hΦm, hΨm, fun _ _ => hch⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const, fun h1 h2 => (hB ⟨h1, h2⟩).elim⟩
  choose Φ₁_of Ψ₁_of hΦ₁m_of hΨ₁m_of hchart₁_of using hchart₁_all
  have hrec₁_all : ∀ p : BallBase × Fin 2 × ℚ,
      ∃ (β₁_rad : Curve × PlaneRay → ℂ) (P₁_tip : Curve × PlaneRay → ℂ → ℂ) (a₁_tip : Curve × PlaneRay → ℂ → ℝ),
        Measurable β₁_rad ∧ (∀ arg, ‖β₁_rad arg‖ = 1) ∧
        (∀ (c₁ : Curve) (r : PlaneRay) (o : Opening) (G : ℂ → ℂ) (ρ : ℝ),
          r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w (p.2.2 : ℝ) →
          ContinuousAt G 0 →
          EqOn G (Φ₁_of p.1 c₁ ∘ fun w => localCoord (r.inv (p.2.2 : ℝ)) (o.f w) + z p.2.1) (Metric.ball (0 : ℂ) ρ ∩ H) →
          ‖G 0‖ = 1 → β₁_rad (c₁, r) = -((G 0)⁻¹)) ∧
        (∀ arg, P₁_tip arg = receiveInverse (β₁_rad arg) 1 (Ψ₁_of p.1 arg.1)) ∧
        Measurable (fun q : (Curve × PlaneRay) × ℂ => P₁_tip q.1 q.2) ∧
        Measurable (fun q : (Curve × PlaneRay) × ℂ => a₁_tip q.1 q.2) ∧
        (∀ arg, DifferentiableOn ℂ (P₁_tip arg) H → InjOn (P₁_tip arg) H →
          Lift H (P₁_tip arg) (a₁_tip arg) ∧ a₁_tip arg Complex.I = Complex.arg (deriv (P₁_tip arg) Complex.I)) := by
    intro p
    obtain ⟨β₁, hβm, hβn, hβspec⟩ := exists_measurable_radialTip_oneCut hk (q := (p.2.2 : ℝ)) (z p.2.1) (hΦ₁m_of p.1)
    have hΨ_m : Measurable (fun q : (Curve × PlaneRay) × ℂ => Ψ₁_of p.1 q.1.1 q.2) :=
      (hΨ₁m_of p.1).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    obtain ⟨P₁, a₁, hP1_eq, hP1m, ha1m, ha1l⟩ :=
      exists_ballSlit_receive_family hΨ_m hβm measurable_const
    exact ⟨β₁, P₁, a₁, hβm, hβn, hβspec, hP1_eq, hP1m, ha1m, ha1l⟩
  choose β₁_rad_of P₁_tip_of a₁_tip_of hβ₁m_of hβ₁n_of hβ₁_spec_of hP₁_eq_of hP₁m_of ha₁m_of ha₁l_of using hrec₁_all
  -- (D2) Shared filled-ball 1-cut Riemann charts `(ΦD_of, ΨD_of)` & tip-aligned receive family `(βD_rad_of, PD_tip_of, aD_tip_of)`:
  let FilledPrm := RatBallList × BallBase
  let goodFilledSet : RatBallList → ℂ → ℝ → ℂ → Set Curve := fun L c_b r_b a_pt =>
    {c | c.start ∉ pt '' Metric.ball c_b r_b ∧ pole ∉ c.trace ∧ a_pt ∈ ballOff (filledBallUnion L c_b r_b) c}
  have hgoodFilled_m : ∀ L c_b r_b a_pt, MeasurableSet (goodFilledSet L c_b r_b a_pt) := fun L c_b r_b a_pt => by
    have hcl : IsClosed (pt '' Metric.ball c_b r_b)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
    exact (N1_1.measurable_start hcl.measurableSet).inter
      ((by simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole))).inter
      (by simpa only [singleton_subset_iff] using measurableSet_ballOff (B := filledBallUnion L c_b r_b) (isCompact_singleton (x := a_pt))))
  have hchartD_all : ∀ F : FilledPrm,
      ∃ ΦD ΨD : Curve → ℂ → ℂ,
        Measurable (fun p : Curve × ℂ => ΦD p.1 p.2) ∧
        Measurable (fun p : Curve × ℂ => ΨD p.1 p.2) ∧
        (0 < ballRadius F.2 → ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) →
          ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2) →
          ∀ c₁ : Curve, c₁.start ∉ pt '' Metric.ball (ballCenter F.2) (ballRadius F.2) →
            pole ∉ c₁.trace → ballAnchor F.2 ∈ ballOff (filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2)) c₁ →
            let U := connectedComponentIn (ballOff (filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2)) c₁) (ballAnchor F.2)
            IsConformalBijection (ΦD c₁) U (Metric.ball 0 1) ∧ ΦD c₁ (ballAnchor F.2) = 0 ∧
              0 < deriv (ΦD c₁) (ballAnchor F.2) ∧ (∀ w ∉ U, ΦD c₁ w = 0) ∧
              IsConformalBijection (ΨD c₁) (Metric.ball 0 1) U ∧
              (∀ w ∈ U, ΨD c₁ (ΦD c₁ w) = w) ∧
              (∀ w ∈ Metric.ball (0 : ℂ) 1, ΦD c₁ (ΨD c₁ w) = w)) := by
    intro F
    by_cases hF : 0 < ballRadius F.2 ∧ ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) ∧
        ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2)
    · obtain ⟨ΦD, ΨD, hΦm, hΨm, hch⟩ := exists_filledBall_slit_chart_one hF.1 hF.2.1 (ballAnchor F.2) hF.2.2
      exact ⟨ΦD, ΨD, hΦm, hΨm, fun _ _ _ => hch⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const, fun h1 h2 h3 => (hF ⟨h1, h2, h3⟩).elim⟩
  choose ΦD_of ΨD_of hΦDm_of hΨDm_of hchartD_of using hchartD_all
  have hrecD_all : ∀ p : FilledPrm × Fin 2 × ℚ,
      ∃ (βD_rad : Curve × PlaneRay → ℂ) (PD_tip : Curve × PlaneRay → ℂ → ℂ) (aD_tip : Curve × PlaneRay → ℂ → ℝ),
        Measurable βD_rad ∧ (∀ arg, ‖βD_rad arg‖ = 1) ∧
        (∀ (c₁ : Curve) (r : PlaneRay) (o : Opening) (G : ℂ → ℂ) (ρ : ℝ),
          r.generated → r ∈ planeCont → 0 < ρ → o.valid → o.a.w = r.w (p.2.2 : ℝ) →
          ContinuousAt G 0 →
          EqOn G (ΦD_of p.1 c₁ ∘ fun w => localCoord (r.inv (p.2.2 : ℝ)) (o.f w) + z p.2.1) (Metric.ball (0 : ℂ) ρ ∩ H) →
          ‖G 0‖ = 1 → βD_rad (c₁, r) = -((G 0)⁻¹)) ∧
        (∀ arg, PD_tip arg = receiveInverse (βD_rad arg) 1 (ΨD_of p.1 arg.1)) ∧
        Measurable (fun q : (Curve × PlaneRay) × ℂ => PD_tip q.1 q.2) ∧
        Measurable (fun q : (Curve × PlaneRay) × ℂ => aD_tip q.1 q.2) ∧
        (∀ arg, DifferentiableOn ℂ (PD_tip arg) H → InjOn (PD_tip arg) H →
          Lift H (PD_tip arg) (aD_tip arg) ∧ aD_tip arg Complex.I = Complex.arg (deriv (PD_tip arg) Complex.I)) := by
    intro p
    obtain ⟨βD, hβm, hβn, hβspec⟩ := exists_measurable_radialTip_oneCut hk (q := (p.2.2 : ℝ)) (z p.2.1) (hΦDm_of p.1)
    have hΨ_m : Measurable (fun q : (Curve × PlaneRay) × ℂ => ΨD_of p.1 q.1.1 q.2) :=
      (hΨDm_of p.1).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    obtain ⟨PD, aD, hPD_eq, hPDm, haDm, haDl⟩ := exists_ballSlit_receive_family hΨ_m hβm measurable_const
    exact ⟨βD, PD, aD, hβm, hβn, hβspec, hPD_eq, hPDm, haDm, haDl⟩
  choose βD_rad_of PD_tip_of aD_tip_of hβDm_of hβDn_of hβD_spec_of hPD_eq_of hPDm_of haDm_of haDl_of using hrecD_all
  -- (E) Shared turn-graph `G_nest_of` and bank-pinning event `S_bank_of` for every rational flared nest `q : RatFlared`:
  have hnest_all : ∀ q : RatFlared,
      ∃ (G_n : Fld (mkFlared q).middle.inside → Curve) (S_n : Set (Fld (mkFlared q).middle.inside)),
        Measurable G_n ∧ MeasurableSet S_n ∧
        ((mkFlared q).valid →
          (∀ B : Launch, B.valid (mkFlared q) → (turnLaunch .bare 0).matchesOn (mkFlared q) k B →
            ∀ᵐ z ∂paired k B.word, G_n (B.localField (mkFlared q) k z.2) = B.segment (mkFlared q) z.1) ∧
          atOpening (mkFlared q) k .bare G_n ∧
          (∀ H : Fld (mkFlared q).middle.inside, ∀ d : ℝ, H ∈ S_n → shift H d ∈ S_n → d = 0) ∧
          (∀ A : Launch, A.valid (mkFlared q) → (idLaunch .bare).matchesOn (mkFlared q) k A →
            ∀ᵐ z ∂paired k A.word, A.localField (mkFlared q) k z.2 ∈ S_n)) := by
    intro q
    by_cases hNv : (mkFlared q).valid
    · obtain ⟨G_n, hGm, hG_all⟩ := N4_6TurnGraph.exists_turn_graph hk.1 (n4_1 k hk.1).1 hNv ready_bare 0
      obtain ⟨S_n, hSm, hSpin, hS_all⟩ := exists_bare_bank_pinning_event hk hNv
      have hGop : atOpening (mkFlared q) k .bare G_n :=
        ⟨hGm, hG_all (idLaunch .bare) (turnLaunch_valid hNv ready_bare 0) (turnLaunch_matches (mkFlared q) k .bare 0)⟩
      exact ⟨G_n, S_n, hGm, hSm, fun _ => ⟨hG_all, hGop, hSpin, hS_all⟩⟩
    · exact ⟨fun _ => default, ∅, measurable_const, MeasurableSet.empty, fun h => (hNv h).elim⟩
  choose G_nest_of S_bank_of hG_nest_m hS_bank_m hnest_spec using hnest_all
  -- (F) Shared `ExteriorRecord` slit-ball charts `(Φ_rec_of, Ψ_rec_of)` for `ae_raySample_physical_turnGraph`:
  have hrecChart_all : ∀ p : Fin 2 × BallBase,
      ∃ Φ_r Ψ_r : ExteriorRecord → ℂ → ℂ,
        Measurable (fun q : ExteriorRecord × ℂ => Φ_r q.1 q.2) ∧
        Measurable (fun q : ExteriorRecord × ℂ => Ψ_r q.1 q.2) ∧
        (0 < ballRadius p.2 → z p.1 ∉ Metric.ball (ballCenter p.2) (ballRadius p.2) →
          ballAnchor p.2 ∈ Metric.ball (ballCenter p.2) (ballRadius p.2) →
          ∀ rec ∈ recGoodSet (z p.1) (Metric.ball (ballCenter p.2) (ballRadius p.2)) (ballAnchor p.2),
            let U := connectedComponentIn (Metric.ball (ballCenter p.2) (ballRadius p.2) \ recTrace (z p.1) rec) (ballAnchor p.2)
            IsConformalBijection (Φ_r rec) U (Metric.ball 0 1) ∧ Φ_r rec (ballAnchor p.2) = 0 ∧
              0 < deriv (Φ_r rec) (ballAnchor p.2) ∧ (∀ w ∉ U, Φ_r rec w = 0) ∧
              IsConformalBijection (Ψ_r rec) (Metric.ball 0 1) U ∧
              (∀ w ∈ U, Ψ_r rec (Φ_r rec w) = w) ∧
              (∀ w ∈ Metric.ball (0 : ℂ) 1, Φ_r rec (Ψ_r rec w) = w)) := by
    intro p
    by_cases hB : 0 < ballRadius p.2 ∧ z p.1 ∉ Metric.ball (ballCenter p.2) (ballRadius p.2) ∧
        ballAnchor p.2 ∈ Metric.ball (ballCenter p.2) (ballRadius p.2)
    · obtain ⟨Φ_r, Ψ_r, hΦm, hΨm, hch⟩ := exists_record_ballSlit_chart hB.1 hB.2.1 hB.2.2
      exact ⟨Φ_r, Ψ_r, hΦm, hΨm, fun _ _ _ => hch⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const, fun h1 h2 h3 => (hB ⟨h1, h2, h3⟩).elim⟩
  choose Φ_rec_of Ψ_rec_of hΦ_rec_m hΨ_rec_m hrecChart_of using hrecChart_all
  -- Deterministic guarded chart constructors (shared identically across all bundles!):
  let f_aff_of : Cut2Prm → BallBase → ℚ → Side → Ω → ℂ → ℂ := fun p B t_rot e x w =>
    let cp := c_pair_of p x; let rp := r_pair_of p x
    if cp ∈ goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      let x₀ := radX_of (B, t_rot, 0, p.2.1) (cp, rp.1)
      let x₁ := radX_of (B, t_rot, 1, p.2.2) (cp, rp.2)
      let sc := if e = .right then (if x₀ < x₁ then x₁ - x₀ else 1) else (if x₁ < x₀ then x₀ - x₁ else 1)
      let sh := if e = .right then x₀ else x₁
      P_rec_of (B, t_rot) cp ((sc : ℂ) * w + (sh : ℂ))
    else cayleyBallMap (ballCenter B) (ballRadius B) w
  let a_aff_of : Cut2Prm → BallBase → ℚ → Side → Ω → ℂ → ℝ := fun p B t_rot e x w =>
    let cp := c_pair_of p x; let rp := r_pair_of p x
    if cp ∈ goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      let x₀ := radX_of (B, t_rot, 0, p.2.1) (cp, rp.1)
      let x₁ := radX_of (B, t_rot, 1, p.2.2) (cp, rp.2)
      let sc := if e = .right then (if x₀ < x₁ then x₁ - x₀ else 1) else (if x₁ < x₀ then x₀ - x₁ else 1)
      let sh := if e = .right then x₀ else x₁
      a_rec_of (B, t_rot) cp ((sc : ℂ) * w + (sh : ℂ))
    else cayleyBallLift w
  let f_cr_of : Cut2Prm → BallBase → ℚ → Ω → ℂ → ℂ := fun p B t_rot x w =>
    let cp := c_pair_of p x; let rp := r_pair_of p x
    if cp ∈ goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      let x1_tip := radX_of (B, t_rot, 1, p.2.2) (cp, rp.2)
      P_rec_of (B, t_rot) cp (w + (x1_tip : ℂ))
    else cayleyBallMap (ballCenter B) (ballRadius B) w
  let a_cr_of : Cut2Prm → BallBase → ℚ → Ω → ℂ → ℝ := fun p B t_rot x w =>
    let cp := c_pair_of p x; let rp := r_pair_of p x
    if cp ∈ goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      let x1_tip := radX_of (B, t_rot, 1, p.2.2) (cp, rp.2)
      a_rec_of (B, t_rot) cp (w + (x1_tip : ℂ))
    else cayleyBallLift w
  let f₁_1cut_of : Cut1Prm → BallBase → Ω → ℂ → ℂ := fun p B x w =>
    if c₁_of p x ∈ goodOneSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      P₁_tip_of (B, p.1, p.2.2) (c₁_of p x, r₁_of p x) w
    else cayleyBallMap (ballCenter B) (ballRadius B) w
  -- Helper: measurability & global conformality of `(f_aff_of, a_aff_of)` and `(f_cr_of, a_cr_of)`:
  have hf_aff_props : ∀ (p : Cut2Prm) (B : BallBase) (t_rot : ℚ) (e : Side) (W : Window),
      0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
      ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) → W ≤ hWin →
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      Recorded P (readSigma P Z₂) (f_aff_of p B t_rot e) ∧
      Recorded P (readSigma P Z₂) (a_aff_of p B t_rot e) ∧
      (∀ᵐ x ∂P, DifferentiableOn ℂ (f_aff_of p B t_rot e x) (points W) ∧
        InjOn (f_aff_of p B t_rot e x) (points W) ∧
        MapsTo (f_aff_of p B t_rot e x) (points W) (points b.U) ∧
        ContinuousOn (a_aff_of p B t_rot e x) (points W)) := by
    intro p B t_rot e W hrb hBU haB hW_le Z₂
    let G₂ := readSigma P Z₂
    have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
    let E_good : Set Ω := c_pair_of p ⁻¹' goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B)
    have hE_good_m : MeasurableSet[G₂] E_good := (hc_pair_m p) (hgoodTwo_m _ _ _)
    let x₀_of : Ω → ℝ := fun x => radX_of (B, t_rot, 0, p.2.1) (c_pair_of p x, (r_pair_of p x).1)
    let x₁_of : Ω → ℝ := fun x => radX_of (B, t_rot, 1, p.2.2) (c_pair_of p x, (r_pair_of p x).2)
    let sc_of : Ω → ℝ := fun x =>
      if e = .right then (if x₀_of x < x₁_of x then x₁_of x - x₀_of x else 1)
      else (if x₁_of x < x₀_of x then x₀_of x - x₁_of x else 1)
    let sh_of : Ω → ℝ := fun x => if e = .right then x₀_of x else x₁_of x
    have hsc_pos : ∀ x, 0 < sc_of x := fun x => by dsimp only [sc_of]; split_ifs <;> linarith [zero_lt_one]
    have hx0_m : Measurable[G₂] x₀_of := by
      letI := G₂; exact (hradXm_of (B, t_rot, 0, p.2.1)).comp ((hc_pair_m p).prodMk (measurable_fst.comp (hr_pair_m p)))
    have hx1_m : Measurable[G₂] x₁_of := by
      letI := G₂; exact (hradXm_of (B, t_rot, 1, p.2.2)).comp ((hc_pair_m p).prodMk (measurable_snd.comp (hr_pair_m p)))
    have hsc_m : Measurable[G₂] sc_of := by
      letI := G₂; dsimp only [sc_of]; split_ifs
      · exact (hx1_m.sub hx0_m).ite (measurableSet_lt hx0_m hx1_m) measurable_const
      · exact (hx0_m.sub hx1_m).ite (measurableSet_lt hx1_m hx0_m) measurable_const
    have hsh_m : Measurable[G₂] sh_of := by
      letI := G₂; dsimp only [sh_of]; split_ifs <;> assumption
    refine ⟨?_, ?_, Eventually.of_forall fun x => ?_⟩
    · have hfm : Measurable[G₂] (f_aff_of p B t_rot e) := by
        letI := G₂; refine measurable_pi_lambda _ fun w => ?_
        have harg : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
          ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
            (Complex.continuous_ofReal.measurable.comp hsh_m)
        exact Measurable.ite hE_good_m ((hP_rec_m_of (B, t_rot)).comp ((hc_pair_m p).prodMk harg)) measurable_const
      exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    · have ham : Measurable[G₂] (a_aff_of p B t_rot e) := by
        letI := G₂; refine measurable_pi_lambda _ fun w => ?_
        have harg : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
          ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
            (Complex.continuous_ofReal.measurable.comp hsh_m)
        exact Measurable.ite hE_good_m ((ha_rec_m_of (B, t_rot)).comp ((hc_pair_m p).prodMk harg)) measurable_const
      exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, ham hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    · by_cases hxE : x ∈ E_good
      · have hch := hchart₂_of B hrb haB (c_pair_of p x).1 (c_pair_of p x).2 hxE.1 hxE.2.1 hxE.2.2.1 hxE.2.2.2.1 hxE.2.2.2.2
        have hP_conf : IsConformalBijection (P_rec_of (B, t_rot) (c_pair_of p x)) H
            (connectedComponentIn (ballOffTwo (Metric.ball (ballCenter B) (ballRadius B)) (c_pair_of p x).1 (c_pair_of p x).2) (ballAnchor B)) := by
          rw [hP_rec_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ_norm _) (by simp)
        let aff : ℂ → ℂ := fun w => ((sc_of x : ℂ) * w + (sh_of x : ℂ))
        have haff_d : DifferentiableOn ℂ aff H := (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
        have haff_m : MapsTo aff H H := fun w hw => by
          change 0 < ((sc_of x : ℂ) * w + (sh_of x : ℂ)).im; simp; exact mul_pos (hsc_pos x) hw
        have haff_i : InjOn aff H := fun _ _ _ _ h =>
          mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hsc_pos x).ne') (add_right_cancel h)
        have hl := (ha_rec_lift_of (B, t_rot) (c_pair_of p x) hP_conf.1 hP_conf.2.injOn).1
        have hfeq : f_aff_of p B t_rot e x = fun w => P_rec_of (B, t_rot) (c_pair_of p x) (aff w) :=
          funext fun w => by simp [f_aff_of, if_pos hxE, aff, sc_of, sh_of, x₀_of, x₁_of]
        have haeq : a_aff_of p B t_rot e x = fun w => a_rec_of (B, t_rot) (c_pair_of p x) (aff w) :=
          funext fun w => by simp [a_aff_of, if_pos hxE, aff, sc_of, sh_of, x₀_of, x₁_of]
        rw [hfeq, haeq]
        exact ⟨(hP_conf.1.comp haff_d haff_m).mono hW_le, (hP_conf.2.injOn.comp haff_i haff_m).mono hW_le,
          fun w hw => hBU (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (haff_m (hW_le hw)))),
          (hl.1.comp haff_d.continuousOn haff_m).mono hW_le⟩
      · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrb
        have hfeq : f_aff_of p B t_rot e x = cayleyBallMap (ballCenter B) (ballRadius B) :=
          funext fun w => by simp [f_aff_of, if_neg hxE]
        have haeq : a_aff_of p B t_rot e x = cayleyBallLift :=
          funext fun w => by simp [a_aff_of, if_neg hxE]
        rw [hfeq, haeq]
        exact ⟨hc_d.mono hW_le, hc_i.mono hW_le, (hc_m.mono_left hW_le).mono_right hBU, hc_a.mono hW_le⟩
  have hf_cr_props : ∀ (p : Cut2Prm) (B : BallBase) (t_rot : ℚ) (W : Window),
      0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
      ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) → W ≤ hWin →
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      Recorded P (readSigma P Z₂) (f_cr_of p B t_rot) ∧
      Recorded P (readSigma P Z₂) (a_cr_of p B t_rot) ∧
      (∀ᵐ x ∂P, DifferentiableOn ℂ (f_cr_of p B t_rot x) (points W) ∧
        InjOn (f_cr_of p B t_rot x) (points W) ∧
        MapsTo (f_cr_of p B t_rot x) (points W) (points b.U) ∧
        ContinuousOn (a_cr_of p B t_rot x) (points W)) := by
    intro p B t_rot W hrb hBU haB hW_le Z₂
    let G₂ := readSigma P Z₂
    have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
    let E_good : Set Ω := c_pair_of p ⁻¹' goodTwoSet (ballCenter B) (ballRadius B) (ballAnchor B)
    have hE_good_m : MeasurableSet[G₂] E_good := (hc_pair_m p) (hgoodTwo_m _ _ _)
    let x1_tip : Ω → ℝ := fun x => radX_of (B, t_rot, 1, p.2.2) (c_pair_of p x, (r_pair_of p x).2)
    have hx1_m : Measurable[G₂] x1_tip := by
      letI := G₂; exact (hradXm_of (B, t_rot, 1, p.2.2)).comp ((hc_pair_m p).prodMk (measurable_snd.comp (hr_pair_m p)))
    refine ⟨?_, ?_, Eventually.of_forall fun x => ?_⟩
    · have hfm : Measurable[G₂] (f_cr_of p B t_rot) := by
        letI := G₂; refine measurable_pi_lambda _ fun w =>
          Measurable.ite hE_good_m ((hP_rec_m_of (B, t_rot)).comp ((hc_pair_m p).prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m))))
            measurable_const
      exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    · have ham : Measurable[G₂] (a_cr_of p B t_rot) := by
        letI := G₂; refine measurable_pi_lambda _ fun w =>
          Measurable.ite hE_good_m ((ha_rec_m_of (B, t_rot)).comp ((hc_pair_m p).prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m))))
            measurable_const
      exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, ham hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
    · by_cases hxE : x ∈ E_good
      · have hch := hchart₂_of B hrb haB (c_pair_of p x).1 (c_pair_of p x).2 hxE.1 hxE.2.1 hxE.2.2.1 hxE.2.2.2.1 hxE.2.2.2.2
        have hP_conf : IsConformalBijection (P_rec_of (B, t_rot) (c_pair_of p x)) H
            (connectedComponentIn (ballOffTwo (Metric.ball (ballCenter B) (ballRadius B)) (c_pair_of p x).1 (c_pair_of p x).2) (ballAnchor B)) := by
          rw [hP_rec_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ_norm _) (by simp)
        let sh : ℂ → ℂ := fun w => w + (x1_tip x : ℂ)
        have hsh_d : DifferentiableOn ℂ sh H := differentiableOn_id.add (differentiableOn_const _)
        have hsh_m : MapsTo sh H H := fun w hw => by change 0 < (w + (x1_tip x : ℂ)).im; simpa using hw
        have hsh_i : InjOn sh H := fun _ _ _ _ h => add_right_cancel h
        have hl := (ha_rec_lift_of (B, t_rot) (c_pair_of p x) hP_conf.1 hP_conf.2.injOn).1
        have hfeq : f_cr_of p B t_rot x = fun w => P_rec_of (B, t_rot) (c_pair_of p x) (sh w) :=
          funext fun w => by simp [f_cr_of, if_pos hxE, sh, x1_tip]
        have haeq : a_cr_of p B t_rot x = fun w => a_rec_of (B, t_rot) (c_pair_of p x) (sh w) :=
          funext fun w => by simp [a_cr_of, if_pos hxE, sh, x1_tip]
        rw [hfeq, haeq]
        exact ⟨(hP_conf.1.comp hsh_d hsh_m).mono hW_le, (hP_conf.2.injOn.comp hsh_i hsh_m).mono hW_le,
          fun w hw => hBU (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (hsh_m (hW_le hw)))),
          (hl.1.comp hsh_d.continuousOn hsh_m).mono hW_le⟩
      · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrb
        have hfeq : f_cr_of p B t_rot x = cayleyBallMap (ballCenter B) (ballRadius B) :=
          funext fun w => by simp [f_cr_of, if_neg hxE]
        have haeq : a_cr_of p B t_rot x = cayleyBallLift :=
          funext fun w => by simp [a_cr_of, if_neg hxE]
        rw [hfeq, haeq]
        exact ⟨hc_d.mono hW_le, hc_i.mono hW_le, (hc_m.mono_left hW_le).mono_right hBU, hc_a.mono hW_le⟩
  -- Helper: shifting `gffLaw A m` by `+ c` matches `coordField W f (fun w => a w - c / chi k) (chi k)`:
  have hmap_coordField_shift : ∀ {A W : Window} {m : ℂ → ℝ} {f : ℂ → ℂ} {a : ℂ → ℝ} (β_s : ℝ),
      ZBAdmissible A → LocallyIntegrableOn m (points A) →
      DifferentiableOn ℂ f (points W) → InjOn f (points W) → MapsTo f (points W) (points A) →
      ContinuousOn a (points W) →
      (gffLaw A m).map (coordField W f (fun w => a w - β_s) (chi k)) =
        (gffLaw A (fun z => m z + β_s * chi k)).map (coordField W f a (chi k)) := by
    intro A W m f a β_s hA hm hfd hfi hfm hac
    have hshift_law : (gffLaw A m).map (fun T : Fld A => T + regular A (fun _ => β_s * chi k)) =
        gffLaw A (fun z => m z + β_s * chi k) := by
      have hm' : LocallyIntegrableOn (fun z => m z + β_s * chi k) (points A) := hm.add locallyIntegrableOn_const
      rw [← map_add_regular_gffLaw_zero hA hm, ← map_add_regular_gffLaw_zero hA hm',
        Measure.map_map (N25_2.measurable_add_fld _) (N25_2.measurable_add_fld _)]
      congr 1; funext T; ext φ
      change (T φ + ∫ z, m z * φ z) + ∫ z, (β_s * chi k) * φ z = T φ + ∫ z, (m z + β_s * chi k) * φ z
      have hi1 : Integrable (fun z => m z * φ z) := by
        have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
        have hsub : tsupport (φ : ℂ → ℝ) ⊆ points A := φ.tsupport_subset
        have hint_on : IntegrableOn (fun z => m z * φ z) (tsupport (φ : ℂ → ℝ)) volume :=
          (hm.integrableOn_compact_subset hsub hK).mul_continuousOn_of_subset φ.continuous.continuousOn hK subset_rfl
        refine (integrableOn_iff_integrable_of_support_subset ?_).1 hint_on
        intro z hz; exact subset_tsupport _ (fun h0 => hz (by simp [h0]))
      have hi2 : Integrable (fun z => (β_s * chi k) * φ z) := (φ.integrable).const_mul _
      rw [add_assoc, ← integral_add hi1 hi2]
      congr 2; funext z; ring
    have hcf_m : Measurable (coordField W f a (chi k)) :=
      N4_6.measurable_pullAdd (U := A) (V := W) hfd hfi hfm (hac.const_mul (-chi k))
    rw [← hshift_law, Measure.map_map hcf_m (N25_2.measurable_add_fld _)]
    congr 1; funext T; ext φ
    obtain ⟨P, hPsupp, hPeval, hPint, hPjac⟩ :=
      N4_6FieldCompose.pullAdd_rule (U := A) (V := W) hfd hfi hfm (hac.const_mul (-chi k))
    obtain ⟨P', hP'supp, hP'eval, _, hP'jac⟩ :=
      N4_6FieldCompose.pullAdd_rule (U := A) (V := W) hfd hfi hfm ((hac.sub continuousOn_const).const_mul (-chi k))
    have hPeq : P' φ = P φ := by
      ext y
      by_cases hy : y ∈ f '' points W
      · obtain ⟨z, hz, rfl⟩ := hy
        have hne : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2
          (QuantumZipper.CA.deriv_ne_zero_of_injOn W.isOpen hfd hfi hz))
        exact mul_right_cancel₀ hne ((hP'jac φ z hz).trans (hPjac φ z hz).symm)
      · rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hP'supp φ hm)),
            image_eq_zero_of_notMem_tsupport (fun hm => hy (hPsupp φ hm))]
    change (pullAdd W f (fun w => -chi k * (a w - β_s)) T) φ =
      (pullAdd W f (fun w => -chi k * a w) (T + regular A (fun _ => β_s * chi k))) φ
    rw [hP'eval T φ, hPeval (T + regular A (fun _ => β_s * chi k)) φ, hPeq]
    have hreg_push : (regular A (fun _ => β_s * chi k)) (P φ) = ∫ w, (β_s * chi k) * φ w := by
      change ∫ z, (β_s * chi k) * (P φ) z = ∫ w, (β_s * chi k) * φ w
      exact hPint (fun _ => β_s * chi k) φ
    change T (P φ) + ∫ w, (-chi k * (a w - β_s)) * φ w =
      (T (P φ) + (regular A (fun _ => β_s * chi k)) (P φ)) + ∫ w, (-chi k * a w) * φ w
    rw [hreg_push, add_assoc]
    congr 1
    have hi1 : Integrable (fun w => (β_s * chi k) * φ w) := (φ.integrable).const_mul _
    have hi2 : Integrable (fun w => (-chi k * a w) * φ w) :=
      N4_6FieldCompose.integrable_mul_test (continuousOn_const.mul hac) φ
    rw [← integral_add hi1 hi2]; congr 1; funext w; ring
  -- =========================================================================
  -- Bundle (1): Active-regime dual-nest rule (shared `M₂_of`, `f_aff_of`, `a_aff_of`, `G_nest_of`)
  -- =========================================================================
  let ActivePrm := Cut2Prm × BallBase × ℚ × Side × (ℤ × ℤ) ×
    (ℚ × ℚ × ℚ × ℚ × ℚ) × (RatFlared × RatFlared)
  have hactive_all : ∀ T : ActivePrm,
      let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let e := T.2.2.2.1
      let j₀ := T.2.2.2.2.1.1; let j₁ := T.2.2.2.2.1.2
      let r₁ : ℝ := T.2.2.2.2.2.1.1
      let l_box : ℝ := T.2.2.2.2.2.1.2.1
      let r_box : ℝ := T.2.2.2.2.2.1.2.2.1
      let ε : ℝ := T.2.2.2.2.2.1.2.2.2.1
      let h_top : ℝ := T.2.2.2.2.2.1.2.2.2.2
      let qN₀ := T.2.2.2.2.2.2.1; let qN₁ := T.2.2.2.2.2.2.2
      let N₀ := mkFlared qN₀; let N₁ := mkFlared qN₁
      let gx : ℝ := if e = .right then 0 else 1
      let gy : ℝ := if e = .right then 1 else 0
      let α_g : ℝ := θ 0 + (j₀ : ℝ) * fullTurn
      let β_g : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
      let g := mkTwoGatePair k gx gy α_g β_g
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        0 < r₁ → r₁ < 1 / 8 → 0 < ε → ε < r₁ → ε < h_top →
        gx ∈ Ioo l_box r_box → gy ∈ Ioo l_box r_box →
        N₀.valid → N₁.valid →
        N₀.outer.flat ⊆ Ioo (-r₁) r₁ → N₁.outer.flat ⊆ Ioo (-r₁) r₁ →
        MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) →
        MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) →
        -π * chi k < e.sign * g.height k →
        let f_aff := f_aff_of p B t_rot e x
        let a_aff := a_aff_of p B t_rot e x
        let C := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top f_aff a_aff
        let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
        C.fits A₂ → ZBAdmissible A₂ → C.matched k (g.steps.word k 0 0) (hvalue (M₂_of p x)) →
        let H_obs := coordField C.obs f_aff a_aff (chi k) (h x)
        let c₀ := (G_nest_of qN₀ (pullAdd N₀.middle.inside (fun w => w + (g.x : ℂ)) (fun _ => g.α * chi k) H_obs)).map (translate g.x)
        let c₁ := (G_nest_of qN₁ (pullAdd N₁.middle.inside (fun w => w + (g.y : ℂ)) (fun _ => g.β * chi k) H_obs)).map (translate g.y)
        ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
          let v₀ := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
          let v₁ := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
          InjOn v₀.pos (Ico 0 1) → InjOn v₁.pos (Ico 0 1) →
          ∀ T_v s_v t_v, v₀.gateArc T_v → v₁.gateArc t_v → v₀.firstAt v₁ T_v s_v t_v →
            v₀.rule v₁ k s_v t_v := by
    intro T
    let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let e := T.2.2.2.1
    let j₀ := T.2.2.2.2.1.1; let j₁ := T.2.2.2.2.1.2
    let r₁ : ℝ := T.2.2.2.2.2.1.1; let l_box : ℝ := T.2.2.2.2.2.1.2.1
    let r_box : ℝ := T.2.2.2.2.2.1.2.2.1; let ε : ℝ := T.2.2.2.2.2.1.2.2.2.1
    let h_top : ℝ := T.2.2.2.2.2.1.2.2.2.2
    let qN₀ := T.2.2.2.2.2.2.1; let qN₁ := T.2.2.2.2.2.2.2
    let N₀ := mkFlared qN₀; let N₁ := mkFlared qN₁
    let gx : ℝ := if e = .right then 0 else 1; let gy : ℝ := if e = .right then 1 else 0
    let α_g : ℝ := θ 0 + (j₀ : ℝ) * fullTurn; let β_g : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
    let g := mkTwoGatePair k gx gy α_g β_g
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧
        0 < r₁ ∧ r₁ < 1 / 8 ∧ 0 < ε ∧ ε < r₁ ∧ ε < h_top ∧
        gx ∈ Ioo l_box r_box ∧ gy ∈ Ioo l_box r_box ∧
        N₀.valid ∧ N₁.valid ∧ N₀.outer.flat ⊆ Ioo (-r₁) r₁ ∧ N₁.outer.flat ⊆ Ioo (-r₁) r₁ ∧
        MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        -π * chi k < e.sign * g.height k
    · obtain ⟨hrb, hBU, haB, hr₁, hr₁8, hε0, hεr, hεh, hgx_box, hgy_box, hN₀, hN₁, hN₀_fl, hN₁_fl,
        hmaps₀, hmaps₁, hΔ_gt⟩ := hprm
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
      let W_obs : Window := ⟨horseshoeSet gx gy r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
      have hW_le : W_obs ≤ hWin := fun w hw => by
        rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans hε0 h3.2.1
      obtain ⟨hf_rec, ha_rec, hf_conf⟩ := hf_aff_props p B t_rot e W_obs hrb hBU haB hW_le
      have hG₀ : atOpening N₀ k .bare (G_nest_of qN₀) := (hnest_spec qN₀ hN₀).2.1
      have hG₁ : atOpening N₁ k .bare (G_nest_of qN₁) := (hnest_spec qN₁ hN₁).2.1
      have hg_valid : g.valid k := mkTwoGatePair_valid (by cases e <;> norm_num [gx, gy])
      have he_xy : 0 < e.sign * (g.y - g.x) := by cases e <;> norm_num [g, mkTwoGatePair, gx, gy, Side.sign]
      have hready₀ : (g.steps.word k g.x g.α).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).1
      have hready₁ : (g.steps.word k g.y g.β).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).1
      have hmatch₀ : (idLaunch .bare).matchesOn N₀ k (idLaunch (g.steps.word k g.x g.α)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).2 N₀ hN₀ (hN₀_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
      have hmatch₁ : (idLaunch .bare).matchesOn N₁ k (idLaunch (g.steps.word k g.y g.β)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).2 N₁ hN₁ (hN₁_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
      let Q_act : Fld W_obs → Prop := fun H_obs =>
        let c₀ := (G_nest_of qN₀ (pullAdd N₀.middle.inside (fun w => w + (g.x : ℂ)) (fun _ => g.α * chi k) H_obs)).map (translate g.x)
        let c₁ := (G_nest_of qN₁ (pullAdd N₁.middle.inside (fun w => w + (g.y : ℂ)) (fun _ => g.β * chi k) H_obs)).map (translate g.y)
        ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
          let v₀ := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
          let v₁ := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
          InjOn v₀.pos (Ico 0 1) → InjOn v₁.pos (Ico 0 1) →
          ∀ T_v s_v t_v, v₀.gateArc T_v → v₁.gateArc t_v → v₀.firstAt v₁ T_v s_v t_v →
            v₀.rule v₁ k s_v t_v
      have hQ_ref : ∀ᵐ H_obs ∂g.steps.law.map (restrictField W_obs), Q_act H_obs := by
        let C_id := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top id (fun _ => 0)
        have hCid_fits : C_id.fits hWin := mkHorseshoeCorridor_fits LQGMetric.greenian_H
          (by cases e <;> norm_num [gx, gy]) hr₁ hε0 hεr hεh hgx_box hgy_box
          differentiableOn_id injOn_id (fun w hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε0) h3.2.1)
          ⟨continuousOn_const, fun _ _ => ⟨by simp, by simp [cis]⟩⟩
          (fun t _ K hK hKc => by
            have hdist : 0 < Metric.infDist (t : ℂ) K := by
              rcases K.eq_empty_or_nonempty with rfl | hKne
              · simp; exact one_pos
              · obtain ⟨w, hwK, hwd⟩ := hKc.exists_infDist_eq_dist hKne (t : ℂ)
                rw [hwd]; exact dist_pos.2 fun heq => by
                  have := hK hwK; rw [← heq] at this; exact lt_irrefl (0 : ℝ) (by simpa using this)
            refine Metric.eventually_nhdsWithin_iff.2 ⟨Metric.infDist (t : ℂ) K / 2, half_pos hdist, fun w hw _ hwK => ?_⟩
            have := Metric.infDist_le_dist_of_mem hwK; rw [dist_comm] at hw; linarith)
        have hCid_match : C_id.matched k (g.steps.word k 0 0) g.steps.mean := fun c _ =>
          ⟨r₁ / 2, half_pos hr₁, fun t _ => (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_nhdsWithin_of_forall fun w hw => by
              simp [C_id, mkHorseshoeCorridor, word_mean hg_valid.1 hk.1 0 0 hw])⟩
        have hact_id := ae_corridor_dualNest_active_rule hk hCid_fits (steps_mean_spec hg_valid.1).1
          hg_valid he_xy hΔ_gt hCid_match h27_4 hN₀ hN₁ hmaps₀ hmaps₁ hready₀ hready₁ hmatch₀ hmatch₁ hG₀ hG₁ hW_le
        refine ae_map_of_ae (N2_3R.measurable_restrictField hW_le).aemeasurable ?_
        filter_upwards [hact_id] with H hH
        simpa only [Q_act, coordField, N4_6.pullAdd_id hW_le (fun _ => 0) (fun _ => rfl)] using hH
      let Ω₀ : Set Ω := {x |
        let C := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top (f_aff_of p B t_rot e x) (a_aff_of p B t_rot e x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k (g.steps.word k 0 0) (hvalue (M₂_of p x))}
      have htr := ae_corridor_prop_of_splitMean (readSigma_le P Z₂) (hGM₂_of p) hgauge (W := W_obs)
        (f := f_aff_of p B t_rot e) (a := a_aff_of p B t_rot e) (chi k)
        hf_rec ha_rec hf_conf hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [(hGM₂_of p).2.2.2.1] with x hMh ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂_of p x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hcomp := corridor_comparison_steps hk hg_valid.1 hfits hharm_M hmatch
          exact ⟨fun _ hw => hw.1, hadm, hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl, hcomp.1⟩)
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      exact hx ⟨hfits, hadm, hmatch⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
        (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).elim
  -- =========================================================================
  -- Bundle (2): Critical-regime (`Δ = -π * chi k`) bank exclusion WITH `+β_p·χ` shift!
  -- =========================================================================
  let CritPrm := Cut2Prm × BallBase × ℚ × Side × ℤ × (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × RatFlared
  have hcrit_all : ∀ T : CritPrm,
      let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let side_hit := T.2.2.2.1
      let j₁ := T.2.2.2.2.1
      let x₁ : ℝ := T.2.2.2.2.2.1.1; let r₁ : ℝ := T.2.2.2.2.2.1.2.1
      let l_box : ℝ := T.2.2.2.2.2.1.2.2.1; let r_box : ℝ := T.2.2.2.2.2.1.2.2.2.1
      let ε : ℝ := T.2.2.2.2.2.1.2.2.2.2.1; let h_top : ℝ := T.2.2.2.2.2.1.2.2.2.2.2
      let qN₁ := T.2.2.2.2.2.2; let N₁ := mkFlared qN₁
      let β_p : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
      let y_bank : ℝ := if side_hit = .right then 2 * x₁ else -(2 * x₁)
      let w_crit : Word := if side_hit = .right then .one .right x₁ (-π * chi k / lam k - 2)
        else .one .left (-x₁) (-π * chi k / lam k - 2)
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        0 < x₁ → 0 < r₁ → 2 * r₁ < x₁ → 0 < ε → ε < r₁ → ε < h_top →
        (0 : ℝ) ∈ Ioo l_box r_box → y_bank ∈ Ioo l_box r_box →
        N₁.valid → N₁.outer.flat ⊆ Ioo (-x₁) x₁ →
        N₁.middle.inside ≤ ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩ →
        let f_cr := f_cr_of p B t_rot x
        let a_cr := a_cr_of p B t_rot x
        let C := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top f_cr a_cr
        let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
        C.fits A₂ → ZBAdmissible A₂ → C.matched k w_crit (fun z => hvalue (M₂_of p x) z + β_p * chi k) →
        let H_obs := pullAdd C.obs f_cr (fun w => -chi k * a_cr w + β_p * chi k) (h x)
        let c := G_nest_of qN₁ (restrictField N₁.middle.inside H_obs)
        ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y : ℝ,
          (if side_hit = .right then x₁ < y else y < -x₁) ∧
          c.run u = realPt y ∧
          (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
          (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    intro T
    let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let side_hit := T.2.2.2.1
    let j₁ := T.2.2.2.2.1
    let x₁ : ℝ := T.2.2.2.2.2.1.1; let r₁ : ℝ := T.2.2.2.2.2.1.2.1
    let l_box : ℝ := T.2.2.2.2.2.1.2.2.1; let r_box : ℝ := T.2.2.2.2.2.1.2.2.2.1
    let ε : ℝ := T.2.2.2.2.2.1.2.2.2.2.1; let h_top : ℝ := T.2.2.2.2.2.1.2.2.2.2.2
    let qN₁ := T.2.2.2.2.2.2; let N₁ := mkFlared qN₁
    let β_p : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
    let y_bank : ℝ := if side_hit = .right then 2 * x₁ else -(2 * x₁)
    let w_crit : Word := if side_hit = .right then .one .right x₁ (-π * chi k / lam k - 2)
      else .one .left (-x₁) (-π * chi k / lam k - 2)
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧
        0 < x₁ ∧ 0 < r₁ ∧ 2 * r₁ < x₁ ∧ 0 < ε ∧ ε < r₁ ∧ ε < h_top ∧
        (0 : ℝ) ∈ Ioo l_box r_box ∧ y_bank ∈ Ioo l_box r_box ∧
        N₁.valid ∧ N₁.outer.flat ⊆ Ioo (-x₁) x₁ ∧
        N₁.middle.inside ≤ ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
    · obtain ⟨hrb, hBU, haB, hx₁, hr₁, h2r₁, hε0, hεr, hεh, h0_box, hy_box, hN₁, hN₁_fl, hN₁_obs⟩ := hprm
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
      let W_obs : Window := ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
      have hW_le : W_obs ≤ hWin := fun w hw => by
        rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans hε0 h3.2.1
      obtain ⟨hf_rec, ha_rec, hf_conf⟩ := hf_cr_props p B t_rot W_obs hrb hBU haB hW_le
      let a_sh : Ω → ℂ → ℝ := fun x w => a_cr_of p B t_rot x w - β_p
      have ha_sh_rec : Recorded P (readSigma P Z₂) a_sh := by
        refine ⟨(ha_rec.1.sub aemeasurable_const), fun S hSm => ?_⟩
        let subC : (ℂ → ℝ) → (ℂ → ℝ) := fun g w => g w - β_p
        have hsub_m : Measurable subC := measurable_pi_lambda _ fun w => (measurable_pi_apply w).sub measurable_const
        exact ha_rec.2 (subC ⁻¹' S) (hsub_m hSm)
      have hG₁ : atOpening N₁ k .bare (G_nest_of qN₁) := (hnest_spec qN₁ hN₁).2.1
      have hord_cr : w_crit.ordered := by
        cases side_hit
        · simp only [w_crit, reduceCtorEq, ↓reduceIte]
          have hsw : (Word.one .right x₁ (-π * chi k / lam k - 2)).swap = Word.one .left (-x₁) (-π * chi k / lam k - 2) := by
            simp [Word.swap, Word.one, Side.select]
          rw [← hsw]; exact N15_3.ordered_swap (word_one_right_regime4_props hk hx₁).1
        · simp only [w_crit, ↓reduceIte]; exact (word_one_right_regime4_props hk hx₁).1
      let Q_cr : Fld W_obs → Prop := fun H_obs =>
        let c := G_nest_of qN₁ (restrictField N₁.middle.inside H_obs)
        ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y : ℝ,
          (if side_hit = .right then x₁ < y else y < -x₁) ∧
          c.run u = realPt y ∧
          (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points W_obs)) ∧
          (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half)
      have hQ_ref : ∀ᵐ H_obs ∂(w_crit.field k).map (restrictField W_obs), Q_cr H_obs := by
        let C_id := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top id (fun _ => 0)
        have hCid_fits : C_id.fits hWin := mkHorseshoeCorridor_fits LQGMetric.greenian_H
          (by cases side_hit <;> simp [y_bank] <;> linarith) hr₁ hε0 hεr hεh h0_box hy_box
          differentiableOn_id injOn_id (fun w hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε0) h3.2.1)
          ⟨continuousOn_const, fun _ _ => ⟨by simp, by simp [cis]⟩⟩
          (fun t _ K hK hKc => by
            have hdist : 0 < Metric.infDist (t : ℂ) K := by
              rcases K.eq_empty_or_nonempty with rfl | hKne
              · simp; exact one_pos
              · obtain ⟨w, hwK, hwd⟩ := hKc.exists_infDist_eq_dist hKne (t : ℂ)
                rw [hwd]; exact dist_pos.2 fun heq => by
                  have := hK hwK; rw [← heq] at this; exact lt_irrefl (0 : ℝ) (by simpa using this)
            refine Metric.eventually_nhdsWithin_iff.2 ⟨Metric.infDist (t : ℂ) K / 2, half_pos hdist, fun w hw _ hwK => ?_⟩
            have := Metric.infDist_le_dist_of_mem hwK; rw [dist_comm] at hw; linarith)
        have hCid_match : C_id.matched k w_crit (w_crit.mean k) := fun c _ =>
          ⟨r₁ / 2, half_pos hr₁, fun t _ => (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_nhdsWithin_of_forall fun _ _ => by simp [C_id, mkHorseshoeCorridor])⟩
        have hharm_w : Harmonic H (w_crit.mean k) := harmonic_mean_word w_crit k
        have hcr_id : ∀ᵐ H ∂w_crit.field k, Q_cr (restrictField W_obs H) := by
          cases side_hit with
          | right =>
            have hx_out : (x₁ : ℂ) ∉ closure (points C_id.obs) := fun hmem => by
              have hc := horseshoe_contacts_eq (x := 0) (y := 2 * x₁) (r := r₁) (l_box := l_box) (r_box := r_box) (ε := ε) (h_top := h_top) hr₁ hε0
              have : x₁ ∈ C_id.contacts := hmem
              rw [show C_id.contacts = Icc (-r₁) r₁ ∪ Icc (2 * x₁ - r₁) (2 * x₁ + r₁) by simpa [C_id, y_bank] using hc] at this
              rcases this with h1 | h2 <;> linarith [h1.2, h2.1]
            have h1 := ae_corridor_regime4_no_bank_hit hk hx₁ le_rfl hCid_fits hharm_w hW_le hx_out hCid_match hN₁ hN₁_obs hN₁_fl hG₁
            filter_upwards [h1] with H hH
            simpa only [Q_cr, coordField, N4_6.pullAdd_id hW_le (fun _ => 0) (fun _ => rfl)] using hH
          | left =>
            have h1 := ae_corridor_regime4_no_bank_hit_left hk hx₁ le_rfl hCid_fits hharm_w hW_le hCid_match hN₁ hN₁_obs hN₁_fl hG₁
            filter_upwards [h1] with H hH
            simpa only [Q_cr, coordField, N4_6.pullAdd_id hW_le (fun _ => 0) (fun _ => rfl)] using hH
        exact ae_map_of_ae (N2_3R.measurable_restrictField hW_le).aemeasurable hcr_id
      let Ω₀ : Set Ω := {x |
        let C := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr_of p B t_rot x) (a_cr_of p B t_rot x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k w_crit (fun z => hvalue (M₂_of p x) z + β_p * chi k)}
      have htr := ae_corridor_prop_of_splitMean (readSigma_le P Z₂) (hGM₂_of p) hgauge (W := W_obs)
        (f := f_cr_of p B t_rot) (a := a_sh) (chi k)
        hf_rec ha_sh_rec (hf_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.sub continuousOn_const⟩) hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [(hGM₂_of p).2.2.2.1, hf_conf] with x hMh hcf ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂_of p x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hharm_M' : Harmonic (points (A₂ x)) (fun z => hvalue (M₂_of p x) z + β_p * chi k) := fun z hz =>
            (hharm_M z hz).add (analyticAt_const (𝕜 := ℂ) (v := (β_p * chi k : ℂ))).harmonicAt_re
          have hcomp := (n4_1 k hk.1).2 (mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr_of p B t_rot x) (a_cr_of p B t_rot x))
            (A₂ x) w_crit (fun z => hvalue (M₂_of p x) z + β_p * chi k) hfits hord_cr hharm_M' hmatch
          have hmaps_obs : MapsTo (f_cr_of p B t_rot x) (points W_obs) (points (A₂ x)) :=
            hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl
          have hM_loc : LocallyIntegrableOn (hvalue (M₂_of p x)) (points (A₂ x)) :=
            (hharm_M.continuousOn).continuousOn_locallyIntegrableOn (A₂ x).isOpen
          refine ⟨fun _ hw => hw.1, hadm, hmaps_obs, ?_⟩
          rw [hmap_coordField_shift β_p hadm hM_loc hcf.1 hcf.2.1 hmaps_obs hcf.2.2.2]
          exact hcomp.1)
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      have hcf_eq : pullAdd W_obs (f_cr_of p B t_rot x) (fun w => -chi k * a_cr_of p B t_rot x w + β_p * chi k) (h x) =
          coordField W_obs (f_cr_of p B t_rot x) (a_sh x) (chi k) (h x) := by
        unfold coordField a_sh; congr 1; funext w; ring
      simpa only [hcf_eq] using hx ⟨hfits, hadm, hmatch⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
        (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩).elim
  -- =========================================================================
  -- Bundle (3): Exact `0`-shift 1-cut bank `oddAcross` comparisons using shared `P₁_tip_of`!
  -- =========================================================================
  let Bank1Prm := Fin 2 × Cut2Prm × BallBase × ℚ
  have hbank1_all : ∀ T : Bank1Prm,
      let idx := T.1; let p := T.2.1; let B := T.2.2.1; let ρ_b : ℝ := (T.2.2.2 : ℝ)
      let m_i := Fin.cases p.1.1 (fun _ => p.1.2) idx
      let q_i := Fin.cases p.2.1 (fun _ => p.2.2) idx
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) → 0 < ρ_b →
        let f₁ := f₁_1cut_of (idx, m_i, q_i) B x
        let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
        (q_i : ℝ) < Ray.endTime (around b.U (z idx)) (γ x idx) m_i →
        z idx ∉ Metric.ball (ballCenter B) (ballRadius B) →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) \ (Passage.ray b.U (z idx) (γ x idx) k (θ idx)).earlier (q_i : ℝ) →
        (∃ n_in : ℕ, ∀ w ∈ halfDisk ρ_b, dist (f₁ w) (ballCenter B) ≤ ballRadius B - 1 / ((n_in : ℝ) + 1)) →
        MapsTo f₁ (halfDisk ρ_b) (points A₂) →
        MapsTo (fun u => f₁ u - z idx) (halfDisk ρ_b) ((γ x idx m_i).exterior (q_i : ℝ)) →
        closure (f₁ '' halfDisk ρ_b) ⊆ points b.U →
        ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ_b ∧
          oddAcross ρ' (fun u =>
            hvalue (M₂_of p x) (f₁ u) + θ idx * chi k -
              (γ x idx m_i).extMean (.flow k 0 0) (q_i : ℝ) (f₁ u - z idx)) ∧
          oddAcross ρ' (fun u =>
            hvalue (M₁_of (idx, m_i, q_i) x) (f₁ u) + θ idx * chi k -
              (γ x idx m_i).extMean (.flow k 0 0) (q_i : ℝ) (f₁ u - z idx)) := by
    intro T
    let idx := T.1; let p := T.2.1; let B := T.2.2.1; let ρ_b : ℝ := (T.2.2.2 : ℝ)
    let m_i := Fin.cases p.1.1 (fun _ => p.1.2) idx
    let q_i := Fin.cases p.2.1 (fun _ => p.2.2) idx
    let p₁ : Cut1Prm := (idx, m_i, q_i)
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧ 0 < ρ_b
    · obtain ⟨hrb, hBU, haB, hρb⟩ := hprm
      let Z_i := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x)) .all
      let G_i := readSigma P Z_i
      have hGi_le : G_i ≤ mΩ := readSigma_le P Z_i
      let E₁_good : Set Ω := c₁_of p₁ ⁻¹' goodOneSet (ballCenter B) (ballRadius B) (ballAnchor B)
      have hE₁_m : MeasurableSet[G_i] E₁_good := (hc₁_m p₁) (hgoodOne_m _ _ _)
      have hf₁_m_at : ∀ w : ℂ, Measurable[G_i] (fun x => f₁_1cut_of p₁ B x w) := fun w => by
        letI := G_i
        exact Measurable.ite hE₁_m ((hP₁m_of (B, idx, q_i)).comp (((hc₁_m p₁).prodMk (hr₁_m p₁)).prodMk measurable_const)) measurable_const
      have hf₁_rec : Recorded P G_i (f₁_1cut_of p₁ B) := by
        have hfm : Measurable[G_i] (f₁_1cut_of p₁ B) := by letI := G_i; exact measurable_pi_lambda _ hf₁_m_at
        exact ⟨(hfm.mono hGi_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      let Q_pt : ℚ × ℚ → ℂ := fun q => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
      let E₁_bc : Set Ω := E₁_good ∩
        {x | ∃ n_in : ℕ, ∀ q : ℚ × ℚ, Q_pt q ∈ halfDisk ρ_b →
          dist (f₁_1cut_of p₁ B x (Q_pt q)) (ballCenter B) ≤ ballRadius B - 1 / ((n_in : ℝ) + 1)}
      have hE₁_bc_m : MeasurableSet[G_i] E₁_bc := by
        letI := G_i
        refine hE₁_m.inter (MeasurableSet.iUnion fun n_in =>
          MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_)
        exact measurableSet_le (continuous_dist.measurable.comp ((hf₁_m_at (Q_pt q)).prodMk measurable_const)) measurable_const
      have hf₁_bc : ∀ᵐ x ∂P, x ∈ E₁_bc → bankChart (points (Schedule.outside b.U z (γ x)
          (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x)))) ρ_b (f₁_1cut_of p₁ B x) := by
        filter_upwards [hc₁_ae p₁, hcont_all, (hreg idx).2] with x hc1x _ _ ⟨hxE, ⟨n_in, hrat_bd⟩⟩
        have hch := hchart₁_of B hrb haB (c₁_of p₁ x) hxE.1 hxE.2.1 hxE.2.2
        let U₁ := connectedComponentIn (ballOff (Metric.ball (ballCenter B) (ballRadius B)) (c₁_of p₁ x)) (ballAnchor B)
        have hf₁_conf : IsConformalBijection (f₁_1cut_of p₁ B x) H U₁ := by
          have heq : f₁_1cut_of p₁ B x = P₁_tip_of (B, idx, q_i) (c₁_of p₁ x, r₁_of p₁ x) := funext fun w => by simp [f₁_1cut_of, if_pos hxE]
          rw [heq, hP₁_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ₁n_of (B, idx, q_i) _) (by simp)
        have hcl_sub_B : closure (f₁_1cut_of p₁ B x '' halfDisk ρ_b) ⊆ Metric.ball (ballCenter B) (ballRadius B) := by
          have hsub_cb : f₁_1cut_of p₁ B x '' halfDisk ρ_b ⊆ Metric.closedBall (ballCenter B) (ballRadius B - 1 / ((n_in : ℝ) + 1)) := by
            rintro _ ⟨w, hw, rfl⟩
            rw [Metric.mem_closedBall]
            have hcont_w : ContinuousAt (fun u => dist (f₁_1cut_of p₁ B x u) (ballCenter B)) w :=
              continuous_dist.comp_continuousAt ((hf₁_conf.1.continuousOn.continuousAt
                (QuantumZipper.isOpen_H.mem_nhds hw.1)).prodMk continuousAt_const)
            by_contra hgt; push_neg at hgt
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1
              ((hcont_w.tendsto.eventually (Ioi_mem_nhds hgt)).and
                ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hw))
            obtain ⟨rx, hrx1, hrx2⟩ := exists_rat_btwn (show w.re - δ / 4 < w.re + δ / 4 by linarith)
            obtain ⟨ry, hry1, hry2⟩ := exists_rat_btwn (show w.im - δ / 4 < w.im + δ / 4 by linarith)
            have hq_dist : dist (Q_pt (rx, ry)) w < δ := by
              rw [dist_eq_norm]
              have hle := Complex.norm_le_abs_re_add_abs_im (Q_pt (rx, ry) - w)
              simp only [Q_pt, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
                Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add] at hle
              have h1 : |(rx : ℝ) - w.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              have h2 : |(ry : ℝ) - w.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              linarith
            have hq_spec := hδ_sub hq_dist
            linarith [hrat_bd (rx, ry) hq_spec.2, hq_spec.1]
          exact (closure_minimal hsub_cb Metric.isClosed_closedBall).trans
            (Metric.closedBall_subset_ball (by linarith [show (0 : ℝ) < 1 / ((n_in : ℝ) + 1) by positivity]))
        have hU₁_sub : U₁ ⊆ points (Schedule.outside b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x))) := by
          intro w hw
          have hwB : w ∈ Metric.ball (ballCenter B) (ballRadius B) := ((connectedComponentIn_subset _ _).trans inter_subset_left) hw
          refine ⟨hBU hwB, fun hmem => ((connectedComponentIn_subset _ _).trans inter_subset_right) hw ?_⟩
          rw [hc1x]; exact hmem.2
        have hK_cl : IsClosed (pt ⁻¹' (c₁_of p₁ x).trace) := (c₁_of p₁ x).isClosed_trace.preimage OnePoint.continuous_coe
        have hdisj_A : Disjoint (points (Schedule.outside b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x))))
            (pt ⁻¹' (c₁_of p₁ x).trace) :=
          Set.disjoint_left.2 fun w hwA hwtr => hwA.2 ⟨hwA.1, by rw [hc1x] at hwtr; exact hwtr⟩
        refine ⟨hρb, hf₁_conf.1.mono fun _ h => h.1, hf₁_conf.2.injOn.mono fun _ h => h.1,
          fun w hw => hU₁_sub (hf₁_conf.2.mapsTo hw.1), fun t ht L hLA hLc => ?_⟩
        have hcl_sh : closure (f₁_1cut_of p₁ B x '' shiftedHalfDisk 0 ρ_b) ⊆ Metric.ball (ballCenter B) (ballRadius B) := by
          simpa [shiftedHalfDisk, halfDisk] using hcl_sub_B
        exact (slitBall_boundary_avoidance Metric.isOpen_ball hK_cl hdisj_A hf₁_conf hcl_sh (by simpa using ht) hLA hLc).filter_mono
          (nhdsWithin_mono _ fun _ hw => hw.1)
      have hba := ae_twoCut_bank_oddAcross_of_1cut_chart hk h22 h25_1 hf idx p.1.1 p.1.2 p.2.1 p.2.2
        (hGM₂_of p) (hGM₁_of p₁) hρb hf₁_rec hE₁_bc_m hf₁_bc
      filter_upwards [hba, hc₁_ae p₁, (hreg idx).2] with x hx hc1x hregx _ _ _ _ hq hz_out ha_off ⟨n_in, hbd_all⟩ hmaps hmaps_ext hcl
      have hc1_eq : c₁_of p₁ x = prefixCurveOfRay (z idx) (γ x idx m_i, (q_i : ℝ)) := by
        simp [hc1x, extCurve1_of, Z_i, cappedOneCut, min_eq_left hq.le]
      have hxE : x ∈ E₁_good := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hc1_eq]; intro hmem; obtain ⟨u, huB, hueq⟩ := hmem
          have hst : (prefixCurveOfRay (z idx) (γ x idx m_i, (q_i : ℝ))).start = pt (z idx) := by
            simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw]
          rw [hst] at hueq; exact hz_out (OnePoint.coe_injective hueq.symm ▸ huB)
        · rw [hc1_eq]; intro hmem; obtain ⟨u, _, hueq⟩ := hmem
          simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw] at hueq
          split_ifs at hueq <;> exact OnePoint.coe_ne_infty _ hueq
        · refine ⟨ha_off.1, fun hmem => ha_off.2 ?_⟩
          rw [hc1_eq] at hmem
          exact subset_closure (by
            obtain ⟨u, _, hueq⟩ := hmem
            simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw] at hueq
            split_ifs at hueq with hu0
            · exact ⟨(q_i : ℝ), ⟨hregx.1.2.1.1 hq.le, le_rfl⟩, by
                have := OnePoint.coe_injective hueq; exact hregx.1.2.1 (q_i : ℝ) ▸ this⟩
            · exact ⟨(q_i : ℝ) + Real.log u.1,
                ⟨hregx.1.2.1.1 (by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2, hq.le]),
                 by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2]⟩,
                by rw [hregx.1.2.2.2 m_i _ (by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2, hq.le])]; exact OnePoint.coe_injective hueq⟩)
      have hx_bc : x ∈ E₁_bc := ⟨hxE, n_in, fun q hqD => hbd_all (Q_pt q) hqD⟩
      have hbdd : Bornology.IsBounded (f₁_1cut_of p₁ B x '' halfDisk ρ_b) :=
        Metric.isBounded_closedBall.subset fun _ ⟨w, hw, rfl⟩ => Metric.mem_closedBall.2 (hbd_all w hw)
      exact hx hx_bc hq hmaps hmaps_ext hbdd hcl
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 => (hprm ⟨h1, h2, h3, h4⟩).elim
  -- =========================================================================
  -- Bundle (4a): 2-cut vs filled-ball 1-cut turn-graph trace inclusion (on `M₂`, `A₂`)!
  -- =========================================================================
  let Graph2toDPrm := Fin 3 × Cut2Prm × BallBase × FilledPrm × ℚ × Side × (ℤ × ℤ) × RatFlared × RatFlared
  let modeIdx : Fin 3 → Fin 2 := fun m => if m = 0 then 0 else 1
  let f₂_mode_of : Fin 3 → Cut2Prm → BallBase → ℚ → Side → Ω → ℂ → ℂ := fun md p B t_rot e x w =>
    match md.1 with
    | 0 => f_aff_of p B t_rot e x (w + ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ))
    | 1 => f_aff_of p B t_rot e x (w + ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ))
    | _ => f_cr_of p B t_rot x w
  let a₂_mode_of : Fin 3 → Cut2Prm → BallBase → ℚ → Side → Ω → ℂ → ℝ := fun md p B t_rot e x w =>
    match md.1 with
    | 0 => a_aff_of p B t_rot e x (w + ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ))
    | 1 => a_aff_of p B t_rot e x (w + ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ))
    | _ => a_cr_of p B t_rot x w
  let fD_2cut_of : Fin 2 → Cut2Prm → FilledPrm → Ω → ℂ → ℂ := fun idx p F x w =>
    let c1 := if idx = 0 then (c_pair_of p x).1 else (c_pair_of p x).2
    let r1 := if idx = 0 then (r_pair_of p x).1 else (r_pair_of p x).2
    let q_i := if idx = 0 then p.2.1 else p.2.2
    if c1 ∈ goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2) then PD_tip_of (F, idx, q_i) (c1, r1) w
    else cayleyBallMap (ballCenter F.2) (ballRadius F.2) w
  let aD_2cut_of : Fin 2 → Cut2Prm → FilledPrm → Ω → ℂ → ℝ := fun idx p F x w =>
    let c1 := if idx = 0 then (c_pair_of p x).1 else (c_pair_of p x).2
    let r1 := if idx = 0 then (r_pair_of p x).1 else (r_pair_of p x).2
    let q_i := if idx = 0 then p.2.1 else p.2.2
    if c1 ∈ goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2) then aD_tip_of (F, idx, q_i) (c1, r1) w
    else cayleyBallLift w
  have hgraph_2toD_all : ∀ T : Graph2toDPrm,
      let md := T.1; let p := T.2.1; let B := T.2.2.1; let F := T.2.2.2.1
      let t_rot := T.2.2.2.2.1; let e := T.2.2.2.2.2.1
      let j₂ := T.2.2.2.2.2.2.1.1; let jD := T.2.2.2.2.2.2.1.2
      let qN₂ := T.2.2.2.2.2.2.2.1; let qND := T.2.2.2.2.2.2.2.2
      let idx := modeIdx md; let N₂ := mkFlared qN₂; let ND := mkFlared qND
      let α₂ : ℝ := θ idx + (j₂ : ℝ) * fullTurn
      let αD : ℝ := θ idx + (jD : ℝ) * fullTurn
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        0 < ballRadius F.2 → Metric.ball (ballCenter F.2) (ballRadius F.2) ⊆ points b.U →
        ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) →
        ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2) →
        N₂.valid → ND.valid →
        let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
        let f₂ := f₂_mode_of md p B t_rot e x; let a₂ := a₂_mode_of md p B t_rot e x
        let fD := fD_2cut_of idx p F x; let aD := aD_2cut_of idx p F x
        ZBAdmissible A₂ →
        MapsTo f₂ (points N₂.middle.inside) (points A₂) →
        MapsTo fD (points ND.middle.inside) (points A₂) →
        (∃ B_φ : Launch, B_φ.valid N₂ ∧ (idLaunch .bare).matchesOn N₂ k B_φ ∧
          (∀ w ∈ points N₂.middle.inside, localCoord B_φ.embed w ∈ points ND.middle.inside ∧
            fD (localCoord B_φ.embed w) = f₂ w) ∧
          (∀ w ∈ points N₂.middle.inside, a₂ w - α₂ = aD (localCoord B_φ.embed w) - αD + B_φ.arg w)) →
        ((gffLaw A₂ (hvalue (M₂_of p x))).map
          (pullAdd ND.middle.inside fD (fun w => -chi k * aD w + αD * chi k))) ≪
          ((Word.bare.field k).map (restrictField ND.middle.inside)) →
        let FD := pullAdd ND.middle.inside fD (fun w => -chi k * aD w + αD * chi k) (h x)
        let c₂ := G_nest_of qN₂ (pullAdd N₂.middle.inside f₂ (fun w => -chi k * a₂ w + α₂ * chi k) (h x))
        let cD := G_nest_of qND FD
        FD ∈ S_bank_of qND ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, ∀ (B_φ : Launch),
          (∀ w ∈ points N₂.middle.inside, fD (localCoord B_φ.embed w) = f₂ w) →
          c₂.run u ∈ onSphere N₂.middle.inside →
          pt (f₂ (value (c₂.run u))) ∈ (cD.map (atInfinity fD)).trace) := by
    intro T
    let md := T.1; let p := T.2.1; let B := T.2.2.1; let F := T.2.2.2.1
    let t_rot := T.2.2.2.2.1; let e := T.2.2.2.2.2.1
    let j₂ := T.2.2.2.2.2.2.1.1; let jD := T.2.2.2.2.2.2.1.2
    let qN₂ := T.2.2.2.2.2.2.2.1; let qND := T.2.2.2.2.2.2.2.2
    let idx := modeIdx md; let N₂ := mkFlared qN₂; let ND := mkFlared qND
    let α₂ : ℝ := θ idx + (j₂ : ℝ) * fullTurn
    let αD : ℝ := θ idx + (jD : ℝ) * fullTurn
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧
        0 < ballRadius F.2 ∧ Metric.ball (ballCenter F.2) (ballRadius F.2) ⊆ points b.U ∧
        ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) ∧
        ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2) ∧ N₂.valid ∧ ND.valid
    · obtain ⟨hrb, hBU, haB, hrbF, hBUF, hLsub, haDF, hN₂, hND⟩ := hprm
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
      let G₂ := readSigma P Z₂
      have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
      have hN₂_H : N₂.middle.inside ≤ hWin := N4_1.inside_le_hWin hN₂.2.1
      have hND_H : ND.middle.inside ≤ hWin := N4_1.inside_le_hWin hND.2.1
      let c1_of : Ω → Curve := fun x => if idx = 0 then (c_pair_of p x).1 else (c_pair_of p x).2
      let r1_of : Ω → PlaneRay := fun x => if idx = 0 then (r_pair_of p x).1 else (r_pair_of p x).2
      let q_i : ℚ := if idx = 0 then p.2.1 else p.2.2
      have hc1_m : Measurable[G₂] c1_of := by
        letI := G₂; dsimp only [c1_of]; split_ifs
        · exact measurable_fst.comp (hc_pair_m p)
        · exact measurable_snd.comp (hc_pair_m p)
      have hr1_m : Measurable[G₂] r1_of := by
        letI := G₂; dsimp only [r1_of]; split_ifs
        · exact measurable_fst.comp (hr_pair_m p)
        · exact measurable_snd.comp (hr_pair_m p)
      let ED_g : Set Ω := c1_of ⁻¹' goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2)
      have hED_m : MeasurableSet[G₂] ED_g := hc1_m (hgoodFilled_m _ _ _ _)
      have hfD_rec : Recorded P G₂ (fD_2cut_of idx p F) := by
        have hfm : Measurable[G₂] (fD_2cut_of idx p F) := by
          letI := G₂; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hED_m ((hPDm_of (F, idx, q_i)).comp ((hc1_m.prodMk hr1_m).prodMk measurable_const)) measurable_const
        exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have haD_rec : Recorded P G₂ (aD_2cut_of idx p F) := by
        have ham : Measurable[G₂] (aD_2cut_of idx p F) := by
          letI := G₂; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hED_m ((haDm_of (F, idx, q_i)).comp ((hc1_m.prodMk hr1_m).prodMk measurable_const)) measurable_const
        exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, ham hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have hfD_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (fD_2cut_of idx p F x) (points ND.middle.inside) ∧
          InjOn (fD_2cut_of idx p F x) (points ND.middle.inside) ∧
          MapsTo (fD_2cut_of idx p F x) (points ND.middle.inside) (points b.U) ∧
          ContinuousOn (aD_2cut_of idx p F x) (points ND.middle.inside) := Eventually.of_forall fun x => by
        by_cases hxE : x ∈ ED_g
        · have hch := hchartD_of F hrbF hLsub haDF (c1_of x) hxE.1 hxE.2.1 hxE.2.2
          have hP_conf : IsConformalBijection (PD_tip_of (F, idx, q_i) (c1_of x, r1_of x)) H
              (connectedComponentIn (ballOff (filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2)) (c1_of x)) (ballAnchor F.2)) := by
            rw [hPD_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβDn_of (F, idx, q_i) _) (by simp)
          have hl := (haDl_of (F, idx, q_i) (c1_of x, r1_of x) hP_conf.1 hP_conf.2.injOn).1
          have hDF_B := (filledBallUnion_props hrbF hLsub).2.2.2.1
          have hfeq : fD_2cut_of idx p F x = PD_tip_of (F, idx, q_i) (c1_of x, r1_of x) :=
            funext fun w => by simp [fD_2cut_of, c1_of, r1_of, q_i, if_pos hxE]
          have haeq : aD_2cut_of idx p F x = aD_tip_of (F, idx, q_i) (c1_of x, r1_of x) :=
            funext fun w => by simp [aD_2cut_of, c1_of, r1_of, q_i, if_pos hxE]
          rw [hfeq, haeq]
          exact ⟨hP_conf.1.mono hND_H, hP_conf.2.injOn.mono hND_H,
            fun w hw => hBUF (hDF_B (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (hND_H hw)))),
            hl.1.mono hND_H⟩
        · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrbF
          have hfeq : fD_2cut_of idx p F x = cayleyBallMap (ballCenter F.2) (ballRadius F.2) :=
            funext fun w => by simp [fD_2cut_of, c1_of, if_neg hxE]
          have haeq : aD_2cut_of idx p F x = cayleyBallLift :=
            funext fun w => by simp [aD_2cut_of, c1_of, if_neg hxE]
          rw [hfeq, haeq]
          exact ⟨hc_d.mono hND_H, hc_i.mono hND_H, (hc_m.mono_left hND_H).mono_right hBUF, hc_a.mono hND_H⟩
      have hf₂_pack : Recorded P G₂ (f₂_mode_of md p B t_rot e) ∧ Recorded P G₂ (a₂_mode_of md p B t_rot e) ∧
          ∀ᵐ x ∂P, DifferentiableOn ℂ (f₂_mode_of md p B t_rot e x) (points N₂.middle.inside) ∧
            InjOn (f₂_mode_of md p B t_rot e x) (points N₂.middle.inside) ∧
            MapsTo (f₂_mode_of md p B t_rot e x) (points N₂.middle.inside) (points b.U) ∧
            ContinuousOn (a₂_mode_of md p B t_rot e x) (points N₂.middle.inside) := by
        fin_cases md
        · let W_sh : Window := ⟨(fun w => w - ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ)) ⁻¹' points N₂.middle.inside,
            N₂.middle.inside.isOpen.preimage (continuous_id.sub continuous_const)⟩
          have hW_H : W_sh ≤ hWin := fun w hw => by
            have h1 := hN₂_H hw; change 0 < (w - _).im at h1; simpa using h1
          obtain ⟨hfr, har, hfc⟩ := hf_aff_props p B t_rot e W_sh hrb hBU haB hW_H
          let trC : (ℂ → ℂ) → (ℂ → ℂ) := fun g w => g (w + ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ))
          let trR : (ℂ → ℝ) → (ℂ → ℝ) := fun g w => g (w + ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ))
          have htrC_m : Measurable trC := measurable_pi_lambda _ fun w => measurable_pi_apply _
          have htrR_m : Measurable trR := measurable_pi_lambda _ fun w => measurable_pi_apply _
          refine ⟨⟨htrC_m.comp_aemeasurable hfr.1, fun S hSm => hfr.2 (trC ⁻¹' S) (htrC_m hSm)⟩,
            ⟨htrR_m.comp_aemeasurable har.1, fun S hSm => har.2 (trR ⁻¹' S) (htrR_m hSm)⟩,
            hfc.mono fun x hx => ?_⟩
          have hsh_m : MapsTo (fun w : ℂ => w + ((if e = .right then (0 : ℝ) else 1 : ℝ) : ℂ))
              (points N₂.middle.inside) (points W_sh) := fun w hw => by simp [W_sh, hw]
          exact ⟨hx.1.comp (differentiableOn_id.add (differentiableOn_const _)) hsh_m,
            hx.2.1.comp (fun _ _ _ _ h => add_right_cancel h) hsh_m, hx.2.2.1.comp hsh_m,
            hx.2.2.2.comp (continuous_id.add continuous_const).continuousOn hsh_m⟩
        · let W_sh : Window := ⟨(fun w => w - ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ)) ⁻¹' points N₂.middle.inside,
            N₂.middle.inside.isOpen.preimage (continuous_id.sub continuous_const)⟩
          have hW_H : W_sh ≤ hWin := fun w hw => by
            have h1 := hN₂_H hw; change 0 < (w - _).im at h1; simpa using h1
          obtain ⟨hfr, har, hfc⟩ := hf_aff_props p B t_rot e W_sh hrb hBU haB hW_H
          let trC : (ℂ → ℂ) → (ℂ → ℂ) := fun g w => g (w + ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ))
          let trR : (ℂ → ℝ) → (ℂ → ℝ) := fun g w => g (w + ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ))
          have htrC_m : Measurable trC := measurable_pi_lambda _ fun w => measurable_pi_apply _
          have htrR_m : Measurable trR := measurable_pi_lambda _ fun w => measurable_pi_apply _
          refine ⟨⟨htrC_m.comp_aemeasurable hfr.1, fun S hSm => hfr.2 (trC ⁻¹' S) (htrC_m hSm)⟩,
            ⟨htrR_m.comp_aemeasurable har.1, fun S hSm => har.2 (trR ⁻¹' S) (htrR_m hSm)⟩,
            hfc.mono fun x hx => ?_⟩
          have hsh_m : MapsTo (fun w : ℂ => w + ((if e = .right then (1 : ℝ) else 0 : ℝ) : ℂ))
              (points N₂.middle.inside) (points W_sh) := fun w hw => by simp [W_sh, hw]
          exact ⟨hx.1.comp (differentiableOn_id.add (differentiableOn_const _)) hsh_m,
            hx.2.1.comp (fun _ _ _ _ h => add_right_cancel h) hsh_m, hx.2.2.1.comp hsh_m,
            hx.2.2.2.comp (continuous_id.add continuous_const).continuousOn hsh_m⟩
        · exact hf_cr_props p B t_rot N₂.middle.inside hrb hBU haB hN₂_H
      let Ω₀_sub : Set Ω := {x |
        ZBAdmissible (A₂ x) ∧
        MapsTo (f₂_mode_of md p B t_rot e x) (points N₂.middle.inside) (points (A₂ x)) ∧
        MapsTo (fD_2cut_of idx p F x) (points ND.middle.inside) (points (A₂ x)) ∧
        (∃ B_φ : Launch, B_φ.valid N₂ ∧ (idLaunch .bare).matchesOn N₂ k B_φ ∧
          (∀ w ∈ points N₂.middle.inside, localCoord B_φ.embed w ∈ points ND.middle.inside ∧
            fD_2cut_of idx p F x (localCoord B_φ.embed w) = f₂_mode_of md p B t_rot e x w) ∧
          (∀ w ∈ points N₂.middle.inside, a₂_mode_of md p B t_rot e x w - α₂ =
            aD_2cut_of idx p F x (localCoord B_φ.embed w) - αD + B_φ.arg w)) ∧
        ((gffLaw (A₂ x) (hvalue (M₂_of p x))).map
          (pullAdd ND.middle.inside (fD_2cut_of idx p F x) (fun w => -chi k * aD_2cut_of idx p F x w + αD * chi k))) ≪
          ((Word.bare.field k).map (restrictField ND.middle.inside))}
      have hsub_ae := ae_twoCut_graph_subset_oneCut hk hgauge hG₂_le (hGM₂_of p) hN₂ hND
        (hG_nest_m qN₂) (hnest_spec qN₂ hN₂).1 (hG_nest_m qND) (hnest_spec qND hND).2.1 α₂ αD
        hf₂_pack.1 hf₂_pack.2.1 hfD_rec haD_rec hf₂_pack.2.2 hfD_conf (Ω₀ := Ω₀_sub)
        (Eventually.of_forall fun x hx =>
          ⟨fun _ hw => hw.1, hx.1, hx.2.1, hx.2.2.1, by
            obtain ⟨B_φ, hBv, hBm, hBe, hBa⟩ := hx.2.2.2.1
            exact ⟨B_φ, hBv, hBm, hBe, hBa, hx.2.2.2.2⟩⟩)
      let aD_sh : Ω → ℂ → ℝ := fun x w => aD_2cut_of idx p F x w - αD
      have haD_sh_rec : Recorded P G₂ aD_sh := by
        let subC : (ℂ → ℝ) → (ℂ → ℝ) := fun g w => g w - αD
        have hsub_m : Measurable subC := measurable_pi_lambda _ fun w => (measurable_pi_apply w).sub measurable_const
        exact ⟨haD_rec.1.sub aemeasurable_const, fun S hSm => haD_rec.2 (subC ⁻¹' S) (hsub_m hSm)⟩
      have hS_ref : ∀ᵐ H ∂(Word.bare.field k).map (restrictField ND.middle.inside), H ∈ S_bank_of qND := by
        have h1 := (hnest_spec qND hND).2.2.2 (idLaunch .bare) (turnLaunch_valid hND ready_bare 0)
          (turnLaunch_matches ND k .bare 0)
        have hlaw : (paired k Word.bare).map Prod.snd = Word.bare.field k := N4_1.paired_snd' hk.1 ready_bare.1
        refine ae_map_of_ae (N2_3R.measurable_restrictField hND_H).aemeasurable ?_
        rw [← hlaw]; refine ae_map_of_ae measurable_snd.aemeasurable ?_
        filter_upwards [h1] with z hz
        simpa only [Launch.localField, idLaunch, turnLaunch, N4_6.pullAdd_id hND_H (fun _ => 0) (fun _ => rfl)] using hz
      have hS_ae := ae_corridor_prop_of_splitMean hG₂_le (hGM₂_of p) hgauge (W := ND.middle.inside)
        (f := fD_2cut_of idx p F) (a := aD_sh) (chi k) hfD_rec haD_sh_rec
        (hfD_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.sub continuousOn_const⟩) hS_ref (Ω₀ := Ω₀_sub)
        (Eventually.of_forall fun x hx => ⟨fun _ hw => hw.1, hx.1, hx.2.2.1, by
          have heq : coordField ND.middle.inside (fD_2cut_of idx p F x) (aD_sh x) (chi k) =
              pullAdd ND.middle.inside (fD_2cut_of idx p F x) (fun w => -chi k * aD_2cut_of idx p F x w + αD * chi k) := by
            unfold coordField aD_sh; congr 1; funext w; ring
          rw [heq]; exact hx.2.2.2.2⟩)
      filter_upwards [hS_ae, hsub_ae] with x hSx hsubx _ _ _ _ _ _ _ _ _ hadm hm2 hmD hBφ hac
      have hx0 : x ∈ Ω₀_sub := ⟨hadm, hm2, hmD, hBφ, hac⟩
      have hFeq : pullAdd ND.middle.inside (fD_2cut_of idx p F x) (fun w => -chi k * aD_2cut_of idx p F x w + αD * chi k) (h x) =
          coordField ND.middle.inside (fD_2cut_of idx p F x) (aD_sh x) (chi k) (h x) := by
        unfold coordField aD_sh; congr 1; funext w; ring
      exact ⟨hFeq ▸ hSx hx0, hsubx hx0⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩).elim
  -- =========================================================================
  -- Bundle (4b): Filled-ball 1-cut vs ball 1-cut turn-graph inclusion (on `M₁`, `A₁`) + `S_bank` pinning!
  -- =========================================================================
  let GraphDto1Prm := Cut1Prm × FilledPrm × BallBase × (ℤ × ℤ) × RatFlared × RatFlared
  let fD_1cut_of : Cut1Prm → FilledPrm → Ω → ℂ → ℂ := fun p₁ F x w =>
    if c₁_of p₁ x ∈ goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2) then
      PD_tip_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) w
    else cayleyBallMap (ballCenter F.2) (ballRadius F.2) w
  let aD_1cut_of : Cut1Prm → FilledPrm → Ω → ℂ → ℝ := fun p₁ F x w =>
    if c₁_of p₁ x ∈ goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2) then
      aD_tip_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) w
    else cayleyBallLift w
  let a₁_1cut_of : Cut1Prm → BallBase → Ω → ℂ → ℝ := fun p₁ B x w =>
    if c₁_of p₁ x ∈ goodOneSet (ballCenter B) (ballRadius B) (ballAnchor B) then
      a₁_tip_of (B, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) w
    else cayleyBallLift w
  have hgraph_Dto1_all : ∀ T : GraphDto1Prm,
      let p₁ := T.1; let F := T.2.1; let B := T.2.2.1
      let jD := T.2.2.2.1.1; let j₁ := T.2.2.2.1.2
      let qND := T.2.2.2.2.1; let qN₁ := T.2.2.2.2.2
      let ND := mkFlared qND; let N₁ := mkFlared qN₁
      let αD : ℝ := θ p₁.1 + (jD : ℝ) * fullTurn
      let α₁ : ℝ := θ p₁.1 + (j₁ : ℝ) * fullTurn
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        0 < ballRadius F.2 → Metric.ball (ballCenter F.2) (ballRadius F.2) ⊆ points b.U →
        ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) →
        ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2) →
        ND.valid → N₁.valid →
        let A₁ := Schedule.outside b.U z (γ x) (cappedOneCut b.U z p₁.1 p₁.2.1 (p₁.2.2 : ℝ) (γ x))
        let fD := fD_1cut_of p₁ F x; let aD := aD_1cut_of p₁ F x
        let f₁ := f₁_1cut_of p₁ B x; let a₁ := a₁_1cut_of p₁ B x
        ZBAdmissible A₁ →
        MapsTo fD (points ND.middle.inside) (points A₁) →
        MapsTo f₁ (points N₁.middle.inside) (points A₁) →
        (∃ B_φ : Launch, B_φ.valid ND ∧ (idLaunch .bare).matchesOn ND k B_φ ∧
          (∀ w ∈ points ND.middle.inside, localCoord B_φ.embed w ∈ points N₁.middle.inside ∧
            f₁ (localCoord B_φ.embed w) = fD w) ∧
          (∀ w ∈ points ND.middle.inside, aD w - αD = a₁ (localCoord B_φ.embed w) - α₁ + B_φ.arg w)) →
        ((gffLaw A₁ (hvalue (M₁_of p₁ x))).map
          (pullAdd N₁.middle.inside f₁ (fun w => -chi k * a₁ w + α₁ * chi k))) ≪
          ((Word.bare.field k).map (restrictField N₁.middle.inside)) →
        let F₁ := pullAdd N₁.middle.inside f₁ (fun w => -chi k * a₁ w + α₁ * chi k) (h x)
        let cD := G_nest_of qND (pullAdd ND.middle.inside fD (fun w => -chi k * aD w + αD * chi k) (h x))
        let c₁ := G_nest_of qN₁ F₁
        F₁ ∈ S_bank_of qN₁ ∧
        (∀ u ∈ Ioo (0 : ℝ) 1, ∀ (B_φ : Launch),
          (∀ w ∈ points ND.middle.inside, f₁ (localCoord B_φ.embed w) = fD w) →
          cD.run u ∈ onSphere ND.middle.inside →
          pt (fD (value (cD.run u))) ∈ (c₁.map (atInfinity f₁)).trace) := by
    intro T
    let p₁ := T.1; let F := T.2.1; let B := T.2.2.1
    let jD := T.2.2.2.1.1; let j₁ := T.2.2.2.1.2
    let qND := T.2.2.2.2.1; let qN₁ := T.2.2.2.2.2
    let ND := mkFlared qND; let N₁ := mkFlared qN₁
    let αD : ℝ := θ p₁.1 + (jD : ℝ) * fullTurn
    let α₁ : ℝ := θ p₁.1 + (j₁ : ℝ) * fullTurn
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧
        0 < ballRadius F.2 ∧ Metric.ball (ballCenter F.2) (ballRadius F.2) ⊆ points b.U ∧
        ballUnion F.1 ⊆ Metric.ball (ballCenter F.2) (ballRadius F.2) ∧
        ballAnchor F.2 ∈ filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2) ∧ ND.valid ∧ N₁.valid
    · obtain ⟨hrb, hBU, haB, hrbF, hBUF, hLsub, haDF, hND, hN₁⟩ := hprm
      let Z₁ := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z p₁.1 p₁.2.1 (p₁.2.2 : ℝ) (γ x)) .all
      let A₁ := fun x => Schedule.outside b.U z (γ x) (cappedOneCut b.U z p₁.1 p₁.2.1 (p₁.2.2 : ℝ) (γ x))
      let G₁ := readSigma P Z₁
      have hG₁_le : G₁ ≤ mΩ := readSigma_le P Z₁
      have hND_H : ND.middle.inside ≤ hWin := N4_1.inside_le_hWin hND.2.1
      have hN₁_H : N₁.middle.inside ≤ hWin := N4_1.inside_le_hWin hN₁.2.1
      let ED_g : Set Ω := c₁_of p₁ ⁻¹' goodFilledSet F.1 (ballCenter F.2) (ballRadius F.2) (ballAnchor F.2)
      let E₁_g : Set Ω := c₁_of p₁ ⁻¹' goodOneSet (ballCenter B) (ballRadius B) (ballAnchor B)
      have hED_m : MeasurableSet[G₁] ED_g := (hc₁_m p₁) (hgoodFilled_m _ _ _ _)
      have hE₁_m : MeasurableSet[G₁] E₁_g := (hc₁_m p₁) (hgoodOne_m _ _ _)
      have hfD_rec : Recorded P G₁ (fD_1cut_of p₁ F) := by
        have hfm : Measurable[G₁] (fD_1cut_of p₁ F) := by
          letI := G₁; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hED_m ((hPDm_of (F, p₁.1, p₁.2.2)).comp (((hc₁_m p₁).prodMk (hr₁_m p₁)).prodMk measurable_const)) measurable_const
        exact ⟨(hfm.mono hG₁_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have haD_rec : Recorded P G₁ (aD_1cut_of p₁ F) := by
        have ham : Measurable[G₁] (aD_1cut_of p₁ F) := by
          letI := G₁; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hED_m ((haDm_of (F, p₁.1, p₁.2.2)).comp (((hc₁_m p₁).prodMk (hr₁_m p₁)).prodMk measurable_const)) measurable_const
        exact ⟨(ham.mono hG₁_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, ham hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have hf₁_rec : Recorded P G₁ (f₁_1cut_of p₁ B) := by
        have hfm : Measurable[G₁] (f₁_1cut_of p₁ B) := by
          letI := G₁; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hE₁_m ((hP₁m_of (B, p₁.1, p₁.2.2)).comp (((hc₁_m p₁).prodMk (hr₁_m p₁)).prodMk measurable_const)) measurable_const
        exact ⟨(hfm.mono hG₁_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, hfm hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have ha₁_rec : Recorded P G₁ (a₁_1cut_of p₁ B) := by
        have ham : Measurable[G₁] (a₁_1cut_of p₁ B) := by
          letI := G₁; refine measurable_pi_lambda _ fun w =>
            Measurable.ite hE₁_m ((ha₁m_of (B, p₁.1, p₁.2.2)).comp (((hc₁_m p₁).prodMk (hr₁_m p₁)).prodMk measurable_const)) measurable_const
        exact ⟨(ham.mono hG₁_le le_rfl).aemeasurable, fun S hSm => ⟨_ ⁻¹' S, ham hSm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have hfD_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (fD_1cut_of p₁ F x) (points ND.middle.inside) ∧
          InjOn (fD_1cut_of p₁ F x) (points ND.middle.inside) ∧
          MapsTo (fD_1cut_of p₁ F x) (points ND.middle.inside) (points b.U) ∧
          ContinuousOn (aD_1cut_of p₁ F x) (points ND.middle.inside) := Eventually.of_forall fun x => by
        by_cases hxE : x ∈ ED_g
        · have hch := hchartD_of F hrbF hLsub haDF (c₁_of p₁ x) hxE.1 hxE.2.1 hxE.2.2
          have hP_conf : IsConformalBijection (PD_tip_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x)) H
              (connectedComponentIn (ballOff (filledBallUnion F.1 (ballCenter F.2) (ballRadius F.2)) (c₁_of p₁ x)) (ballAnchor F.2)) := by
            rw [hPD_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβDn_of (F, p₁.1, p₁.2.2) _) (by simp)
          have hl := (haDl_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) hP_conf.1 hP_conf.2.injOn).1
          have hDF_B := (filledBallUnion_props hrbF hLsub).2.2.2.1
          have hfeq : fD_1cut_of p₁ F x = PD_tip_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) :=
            funext fun w => by simp [fD_1cut_of, if_pos hxE]
          have haeq : aD_1cut_of p₁ F x = aD_tip_of (F, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) :=
            funext fun w => by simp [aD_1cut_of, if_pos hxE]
          rw [hfeq, haeq]
          exact ⟨hP_conf.1.mono hND_H, hP_conf.2.injOn.mono hND_H,
            fun w hw => hBUF (hDF_B (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (hND_H hw)))),
            hl.1.mono hND_H⟩
        · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrbF
          have hfeq : fD_1cut_of p₁ F x = cayleyBallMap (ballCenter F.2) (ballRadius F.2) :=
            funext fun w => by simp [fD_1cut_of, if_neg hxE]
          have haeq : aD_1cut_of p₁ F x = cayleyBallLift :=
            funext fun w => by simp [aD_1cut_of, if_neg hxE]
          rw [hfeq, haeq]
          exact ⟨hc_d.mono hND_H, hc_i.mono hND_H, (hc_m.mono_left hND_H).mono_right hBUF, hc_a.mono hND_H⟩
      have hf₁_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (f₁_1cut_of p₁ B x) (points N₁.middle.inside) ∧
          InjOn (f₁_1cut_of p₁ B x) (points N₁.middle.inside) ∧
          MapsTo (f₁_1cut_of p₁ B x) (points N₁.middle.inside) (points b.U) ∧
          ContinuousOn (a₁_1cut_of p₁ B x) (points N₁.middle.inside) := Eventually.of_forall fun x => by
        by_cases hxE : x ∈ E₁_g
        · have hch := hchart₁_of B hrb haB (c₁_of p₁ x) hxE.1 hxE.2.1 hxE.2.2
          have hP_conf : IsConformalBijection (P₁_tip_of (B, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x)) H
              (connectedComponentIn (ballOff (Metric.ball (ballCenter B) (ballRadius B)) (c₁_of p₁ x)) (ballAnchor B)) := by
            rw [hP₁_eq_of]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ₁n_of (B, p₁.1, p₁.2.2) _) (by simp)
          have hl := (ha₁l_of (B, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) hP_conf.1 hP_conf.2.injOn).1
          have hfeq : f₁_1cut_of p₁ B x = P₁_tip_of (B, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) :=
            funext fun w => by simp [f₁_1cut_of, if_pos hxE]
          have haeq : a₁_1cut_of p₁ B x = a₁_tip_of (B, p₁.1, p₁.2.2) (c₁_of p₁ x, r₁_of p₁ x) :=
            funext fun w => by simp [a₁_1cut_of, if_pos hxE]
          rw [hfeq, haeq]
          exact ⟨hP_conf.1.mono hN₁_H, hP_conf.2.injOn.mono hN₁_H,
            fun w hw => hBU (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (hN₁_H hw))),
            hl.1.mono hN₁_H⟩
        · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrb
          have hfeq : f₁_1cut_of p₁ B x = cayleyBallMap (ballCenter B) (ballRadius B) :=
            funext fun w => by simp [f₁_1cut_of, if_neg hxE]
          have haeq : a₁_1cut_of p₁ B x = cayleyBallLift :=
            funext fun w => by simp [a₁_1cut_of, if_neg hxE]
          rw [hfeq, haeq]
          exact ⟨hc_d.mono hN₁_H, hc_i.mono hN₁_H, (hc_m.mono_left hN₁_H).mono_right hBU, hc_a.mono hN₁_H⟩
      let Ω₀_sub : Set Ω := {x |
        ZBAdmissible (A₁ x) ∧
        MapsTo (fD_1cut_of p₁ F x) (points ND.middle.inside) (points (A₁ x)) ∧
        MapsTo (f₁_1cut_of p₁ B x) (points N₁.middle.inside) (points (A₁ x)) ∧
        (∃ B_φ : Launch, B_φ.valid ND ∧ (idLaunch .bare).matchesOn ND k B_φ ∧
          (∀ w ∈ points ND.middle.inside, localCoord B_φ.embed w ∈ points N₁.middle.inside ∧
            f₁_1cut_of p₁ B x (localCoord B_φ.embed w) = fD_1cut_of p₁ F x w) ∧
          (∀ w ∈ points ND.middle.inside, aD_1cut_of p₁ F x w - αD =
            a₁_1cut_of p₁ B x (localCoord B_φ.embed w) - α₁ + B_φ.arg w)) ∧
        ((gffLaw (A₁ x) (hvalue (M₁_of p₁ x))).map
          (pullAdd N₁.middle.inside (f₁_1cut_of p₁ B x) (fun w => -chi k * a₁_1cut_of p₁ B x w + α₁ * chi k))) ≪
          ((Word.bare.field k).map (restrictField N₁.middle.inside))}
      have hsub_ae := ae_twoCut_graph_subset_oneCut hk hgauge hG₁_le (hGM₁_of p₁) hND hN₁
        (hG_nest_m qND) (hnest_spec qND hND).1 (hG_nest_m qN₁) (hnest_spec qN₁ hN₁).2.1 αD α₁
        hfD_rec haD_rec hf₁_rec ha₁_rec hfD_conf hf₁_conf (Ω₀ := Ω₀_sub)
        (Eventually.of_forall fun x hx =>
          ⟨fun _ hw => hw.1, hx.1, hx.2.1, hx.2.2.1, by
            obtain ⟨B_φ, hBv, hBm, hBe, hBa⟩ := hx.2.2.2.1
            exact ⟨B_φ, hBv, hBm, hBe, hBa, hx.2.2.2.2⟩⟩)
      let a₁_sh : Ω → ℂ → ℝ := fun x w => a₁_1cut_of p₁ B x w - α₁
      have ha₁_sh_rec : Recorded P G₁ a₁_sh := by
        let subC : (ℂ → ℝ) → (ℂ → ℝ) := fun g w => g w - α₁
        have hsub_m : Measurable subC := measurable_pi_lambda _ fun w => (measurable_pi_apply w).sub measurable_const
        exact ⟨ha₁_rec.1.sub aemeasurable_const, fun S hSm => ha₁_rec.2 (subC ⁻¹' S) (hsub_m hSm)⟩
      have hS_ref : ∀ᵐ H ∂(Word.bare.field k).map (restrictField N₁.middle.inside), H ∈ S_bank_of qN₁ := by
        have h1 := (hnest_spec qN₁ hN₁).2.2.2 (idLaunch .bare) (turnLaunch_valid hN₁ ready_bare 0)
          (turnLaunch_matches N₁ k .bare 0)
        have hlaw : (paired k Word.bare).map Prod.snd = Word.bare.field k := N4_1.paired_snd' hk.1 ready_bare.1
        refine ae_map_of_ae (N2_3R.measurable_restrictField hN₁_H).aemeasurable ?_
        rw [← hlaw]; refine ae_map_of_ae measurable_snd.aemeasurable ?_
        filter_upwards [h1] with z hz
        simpa only [Launch.localField, idLaunch, turnLaunch, N4_6.pullAdd_id hN₁_H (fun _ => 0) (fun _ => rfl)] using hz
      have hS_ae := ae_corridor_prop_of_splitMean hG₁_le (hGM₁_of p₁) hgauge (W := N₁.middle.inside)
        (f := f₁_1cut_of p₁ B) (a := a₁_sh) (chi k) hf₁_rec ha₁_sh_rec
        (hf₁_conf.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.sub continuousOn_const⟩) hS_ref (Ω₀ := Ω₀_sub)
        (Eventually.of_forall fun x hx => ⟨fun _ hw => hw.1, hx.1, hx.2.2.1, by
          have heq : coordField N₁.middle.inside (f₁_1cut_of p₁ B x) (a₁_sh x) (chi k) =
              pullAdd N₁.middle.inside (f₁_1cut_of p₁ B x) (fun w => -chi k * a₁_1cut_of p₁ B x w + α₁ * chi k) := by
            unfold coordField a₁_sh; congr 1; funext w; ring
          rw [heq]; exact hx.2.2.2.2⟩)
      filter_upwards [hS_ae, hsub_ae] with x hSx hsubx _ _ _ _ _ _ _ _ _ hadm hmD hm1 hBφ hac
      have hx0 : x ∈ Ω₀_sub := ⟨hadm, hmD, hm1, hBφ, hac⟩
      have hFeq : pullAdd N₁.middle.inside (f₁_1cut_of p₁ B x) (fun w => -chi k * a₁_1cut_of p₁ B x w + α₁ * chi k) (h x) =
          coordField N₁.middle.inside (f₁_1cut_of p₁ B x) (a₁_sh x) (chi k) (h x) := by
        unfold coordField a₁_sh; congr 1; funext w; ring
      exact ⟨hFeq ▸ hSx hx0, hsubx hx0⟩
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 => (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩).elim
  -- =========================================================================
  -- Bundle (4c): Nested critical-chart trace monotonicity (`f_cr_of` on `N_eps ≤ N_big`) for Case 3!
  -- =========================================================================
  let GraphCrNestPrm := Cut2Prm × BallBase × ℚ × ℤ × RatFlared × RatFlared
  have hgraph_cr_nested_all : ∀ T : GraphCrNestPrm,
      let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let j₁ := T.2.2.2.1
      let qNs := T.2.2.2.2.1; let qNb := T.2.2.2.2.2
      let Ns := mkFlared qNs; let Nb := mkFlared qNb
      let β_p : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
      ∀ᵐ x ∂P,
        0 < ballRadius B → Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        Ns.valid → Nb.valid → Ns.middle.inside ≤ Nb.middle.inside →
        let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
        let f_cr := f_cr_of p B t_rot x; let a_cr := a_cr_of p B t_rot x
        ZBAdmissible A₂ →
        MapsTo f_cr (points Nb.middle.inside) (points A₂) →
        ((gffLaw A₂ (hvalue (M₂_of p x))).map
          (pullAdd Nb.middle.inside f_cr (fun w => -chi k * a_cr w + β_p * chi k))) ≪
          ((Word.bare.field k).map (restrictField Nb.middle.inside)) →
        let cs := G_nest_of qNs (pullAdd Ns.middle.inside f_cr (fun w => -chi k * a_cr w + β_p * chi k) (h x))
        let cb := G_nest_of qNb (pullAdd Nb.middle.inside f_cr (fun w => -chi k * a_cr w + β_p * chi k) (h x))
        ∀ u ∈ Ioo (0 : ℝ) 1, cs.run u ∈ onSphere Ns.middle.inside →
          pt (f_cr (value (cs.run u))) ∈ (cb.map (atInfinity f_cr)).trace := by
    intro T
    let p := T.1; let B := T.2.1; let t_rot := T.2.2.1; let j₁ := T.2.2.2.1
    let qNs := T.2.2.2.2.1; let qNb := T.2.2.2.2.2
    let Ns := mkFlared qNs; let Nb := mkFlared qNb
    let β_p : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
    by_cases hprm : 0 < ballRadius B ∧ Metric.ball (ballCenter B) (ballRadius B) ⊆ points b.U ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧ Ns.valid ∧ Nb.valid ∧ Ns.middle.inside ≤ Nb.middle.inside
    · obtain ⟨hrb, hBU, haB, hNs, hNb, hle⟩ := hprm
      let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x)) .all
      let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z p.1.1 p.1.2 (p.2.1 : ℝ) (p.2.2 : ℝ) (γ x))
      obtain ⟨hfr_s, har_s, hfc_s⟩ := hf_cr_props p B t_rot Ns.middle.inside hrb hBU haB (N4_1.inside_le_hWin hNs.2.1)
      obtain ⟨hfr_b, har_b, hfc_b⟩ := hf_cr_props p B t_rot Nb.middle.inside hrb hBU haB (N4_1.inside_le_hWin hNb.2.1)
      let Ω₀_cr : Set Ω := {x |
        ZBAdmissible (A₂ x) ∧ MapsTo (f_cr_of p B t_rot x) (points Nb.middle.inside) (points (A₂ x)) ∧
        ((gffLaw (A₂ x) (hvalue (M₂_of p x))).map
          (pullAdd Nb.middle.inside (f_cr_of p B t_rot x) (fun w => -chi k * a_cr_of p B t_rot x w + β_p * chi k))) ≪
          ((Word.bare.field k).map (restrictField Nb.middle.inside))}
      have hsub := ae_twoCut_graph_subset_oneCut hk hgauge (readSigma_le P Z₂) (hGM₂_of p) hNs hNb
        (hG_nest_m qNs) (hnest_spec qNs hNs).1 (hG_nest_m qNb) (hnest_spec qNb hNb).2.1 β_p β_p
        hfr_s har_s hfr_b har_b hfc_s hfc_b (Ω₀ := Ω₀_cr) (Eventually.of_forall fun x hx =>
          ⟨fun _ hw => hw.1, hx.1, hx.2.1.mono_left hle, hx.2.1,
            ⟨idLaunch .bare, turnLaunch_valid hNs ready_bare 0, turnLaunch_matches Ns k .bare 0,
             fun w hw => ⟨hle hw, by simp [idLaunch, turnLaunch, localCoord, value]⟩,
             fun w _ => by simp [idLaunch, turnLaunch, localCoord, value], hx.2.2⟩⟩)
      filter_upwards [hsub] with x hx _ _ _ _ _ _ hadm hmb hac u hu hu_on
      exact hx ⟨hadm, hmb, hac⟩ u hu (idLaunch .bare) (fun _ _ => by simp [idLaunch, turnLaunch, localCoord, value]) hu_on
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 => (hprm ⟨h1, h2, h3, h4, h5, h6⟩).elim
  -- =========================================================================
  -- Bundle (5): Physical 1-cut ray turn-graph identification (`ae_raySample_physical_turnGraph` with `q = t_cap = q_i`!)
  -- =========================================================================
  let PhysPrm := Fin 2 × BallBase × ℕ × ℚ × (ℚ × ℚ × ℚ × ℚ) × RatFlared × ℤ
  have hphys_all : ∀ T : PhysPrm,
      let idx := T.1; let B := T.2.1; let m_ex := T.2.2.1; let q_i := T.2.2.2.1
      let z_o : ℂ := (T.2.2.2.2.1.1 : ℂ) + (T.2.2.2.2.1.2.1 : ℂ) * Complex.I
      let R_o : ℝ := (T.2.2.2.2.1.2.2.1 : ℝ); let x_o : ℝ := (T.2.2.2.2.1.2.2.2 : ℝ)
      let qN := T.2.2.2.2.2.1; let N := mkFlared qN; let n_lift := T.2.2.2.2.2.2
      ∀ᵐ x ∂P,
        0 < ballRadius B → z idx ∉ Metric.ball (ballCenter B) (ballRadius B) →
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) →
        closure (Metric.ball (ballCenter B) (ballRadius B)) ⊆ points b.U →
        0 < R_o → 8 * R_o < z_o.im → |x_o| ∈ Ioo (3 * R_o / 2) (2 * R_o) → N.valid →
        let r := γ x idx m_ex
        let Vm := exhauster (around b.U (z idx)) m_ex
        let rec := r.record (2 - k) (q_i : ℝ)
        let o := PlaneTurn.before (r.w (q_i : ℝ)) (r.v (q_i : ℝ)) (2 - k) z_o R_o x_o
        closure ((fun w => w - z idx) '' Metric.ball (ballCenter B) (ballRadius B)) ⊆ points Vm →
        (q_i : ℝ) < r.exitTime Vm →
        o.time (r.inward (q_i : ℝ)) ∈ Ioo 0 (r.exitTime Vm - (q_i : ℝ)).toNNReal →
        rec ∈ recGoodSet (z idx) (Metric.ball (ballCenter B) (ballRadius B)) (ballAnchor B) →
        o.valid → o.unforced → |o.location 0| ∉ Ioo (3 * R_o / 2) (2 * R_o) →
        ∀ (β : ℂ), ‖β‖ = 1 →
          (Tendsto (fun n : ℕ => Φ_rec_of (idx, B) rec (localCoord (r.inv (q_i : ℝ)) (o.f (Complex.I / ((n : ℂ) + 1))) + z idx))
            atTop (𝓝 (-(β⁻¹)))) →
          ∀ (A : Launch), A.word = o.word → A.valid N → (idLaunch .bare).matchesOn N k A →
            MapsTo (localCoord A.embed) (points N.middle.inside) (points (hCap (2 * R_o))) →
            A.embed '' closure (onSphere N.inner.inside) ⊆ pt '' Metric.ball (0 : ℂ) R_o →
            (∀ w ∈ H, localCoord A.embed w ∈ H ∧ o.f (localCoord A.embed w) ∈ points punctured ∧
              localCoord (r.inv (q_i : ℝ)) (o.f (localCoord A.embed w)) + z idx =
                receiveInverse β 1 (Ψ_rec_of (idx, B) rec) w) →
            DifferentiableOn ℂ (localCoord A.embed) H → InjOn (localCoord A.embed) H →
            (∀ w ∈ closure (onSphere N.outer.inside),
              value w ∈ Hbar ∧ Tendsto (fun u => pt (localCoord A.embed u)) (𝓝[H] (value w)) (𝓝 (A.embed w))) →
            (∃ θ_norm : ℂ → ℝ, Lift H (localCoord A.embed) θ_norm ∧
              θ_norm Complex.I = Complex.arg (deriv (localCoord A.embed) Complex.I) ∧
              EqOn A.arg (fun w => θ_norm w + (n_lift : ℝ) * (2 * π)) (points N.middle.inside)) →
            ∀ (α_P : ℂ → ℝ), Lift (points N.middle.inside) (receiveInverse β 1 (Ψ_rec_of (idx, B) rec)) α_P →
            ∃ m_int : ℤ,
              let F_phys := shift (coordField N.middle.inside (receiveInverse β 1 (Ψ_rec_of (idx, B) rec)) α_P (chi k) (h x))
                (θ idx * chi k + (m_int : ℝ) * period k)
              F_phys ∈ S_bank_of qN ∧ G_nest_of qN F_phys = A.segment N (o.cut (r.inward (q_i : ℝ))) := by
    intro T
    let idx := T.1; let B := T.2.1; let m_ex := T.2.2.1; let q_i := T.2.2.2.1
    let z_o : ℂ := (T.2.2.2.2.1.1 : ℂ) + (T.2.2.2.2.1.2.1 : ℂ) * Complex.I
    let R_o : ℝ := (T.2.2.2.2.1.2.2.1 : ℝ); let x_o : ℝ := (T.2.2.2.2.1.2.2.2 : ℝ)
    let qN := T.2.2.2.2.2.1; let N := mkFlared qN; let n_lift := T.2.2.2.2.2.2
    by_cases hprm : 0 < ballRadius B ∧ z idx ∉ Metric.ball (ballCenter B) (ballRadius B) ∧
        ballAnchor B ∈ Metric.ball (ballCenter B) (ballRadius B) ∧
        closure (Metric.ball (ballCenter B) (ballRadius B)) ⊆ points b.U ∧
        0 < R_o ∧ 8 * R_o < z_o.im ∧ |x_o| ∈ Ioo (3 * R_o / 2) (2 * R_o) ∧ N.valid
    · obtain ⟨hrb, hz_out, haB, hclBU, hRo, hzo, hxo, hNv⟩ := hprm
      have hsp := hnest_spec qN hNv
      have hraw := ae_raySample_physical_turnGraph hk h22 h24 hf.2.1 (hf.2.2.2.2.1 idx)
        (c_s := 0) (r_s := 1) (q := (q_i : ℝ)) (t_cap := (q_i : ℝ))
        hrb zero_lt_one hz_out haB le_rfl hclBU hRo hzo hxo hNv n_lift
        (hG_nest_m qN) hsp.1 (hS_bank_m qN) hsp.2.2.2
        (hΦ_rec_m (idx, B)) (hΨ_rec_m (idx, B)) (hrecChart_of (idx, B) hrb hz_out haB) m_ex
      filter_upwards [hraw] with x hx _ _ _ _ _ _ _ _
      have hstop_eq : planeRayExitBallCapped (z idx) 0 1 (q_i : ℝ) (q_i : ℝ) (γ x idx m_ex) = (q_i : ℝ) :=
        le_antisymm (planeRayExitBallCapped_le_cap _ _ _ _ _ _) (le_planeRayExitBallCapped le_rfl _)
      simpa only [hstop_eq, Seed.flow] using hx
    · exact Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 => (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩).elim
  -- Intersect all countably many `P`-a.e. events:
  have hall_act := ae_all_iff.2 hactive_all
  have hall_cr := ae_all_iff.2 hcrit_all
  have hall_bk := ae_all_iff.2 hbank1_all
  have hall_2toD := ae_all_iff.2 hgraph_2toD_all
  have hall_Dto1 := ae_all_iff.2 hgraph_Dto1_all
  have hall_crn := ae_all_iff.2 hgraph_cr_nested_all
  have hall_phys := ae_all_iff.2 hphys_all
  have hall_cp := ae_all_iff.2 hc_pair_ae
  have hall_rp := ae_all_iff.2 hr_pair_ae
  have hall_c1 := ae_all_iff.2 hc₁_ae
  have hall_r1 := ae_all_iff.2 hr₁_ae
  have hall_harm2 := ae_all_iff.2 (fun p : Cut2Prm => (hGM₂_of p).2.2.2.1)
  have hall_harm1 := ae_all_iff.2 (fun p : Cut1Prm => (hGM₁_of p).2.2.2.1)
  filter_upwards [(hreg 0).2, (hreg 1).2, hX_rat 0, hX_rat 1, hcont_all, hcons_all,
      hall_act, hall_cr, hall_bk, hall_2toD, hall_Dto1, hall_crn, hall_phys,
      hall_cp, hall_rp, hall_c1, hall_r1, hall_harm2, hall_harm1] with
      x hreg₀ hreg₁ hX₀ hX₁ hcx hcons_x hact hcr hbk h2toD hDto1 hcrn hphys
      hcp_x hrp_x hc1_x hr1_x hharm2_x hharm1_x
  intro a T_f s t hfa
  -- Step 1: Localize `(a 0).firstAt (a 1) T_f s t` inside a rational ball `B_big` with disjoint cuts `q₀ < s < s' ≤ T_f`, `q₁ < t < t'`!
  have hs_U : (a 0).pos s ∈ points b.U := hreg₀.1.2.2 _ hfa.2.2.1.2.1.1
  have hne₀ : (a 0).pos s ≠ z 0 := fun he => hfa.2.2.1.2.1.2 (he ▸ hreg₀.1.2.1 s)
  have hne₁ : (a 0).pos s ≠ z 1 := fun he => hfa.2.2.2.1.2 (hfa.2.2.2.2.1 ▸ he ▸ hreg₁.1.2.1 t)
  obtain ⟨cx, cy, rq, q₀, q₁, s', t', hrb, hclB_U, hz₀_out, hz₁_out,
      hq₀s, hss', hs'T, hI₀, hq₁t, htt', hI₁, hinj₀, hcont₀, hinj₁, hcont₁,
      hB₀, hB₁, hdisj₀, hdisj₁, hU_sub⟩ :=
    exists_disjoint_cut_disk_of_firstAt hfa hs_U hne₀ hne₁
  let c_b : ℂ := (cx : ℂ) + (cy : ℂ) * Complex.I
  let B_big : Set ℂ := Metric.ball c_b (rq : ℝ)
  have hBU : B_big ⊆ points b.U := Metric.ball_subset_closedBall.trans hclB_U
  obtain ⟨m₀, hm₀⟩ := hreg₀.1.1 s' (hI₀ ⟨hq₀s.le.trans hss'.le, le_rfl⟩)
  obtain ⟨m₁, hm₁⟩ := hreg₁.1.1 t' (hI₁ ⟨hq₁t.le.trans htt'.le, le_rfl⟩)
  -- Raise `m₀, m₁` if needed so `closure ((· - z i) '' B_big) ⊆ points (exhauster (around b.U (z i)) m_i)`!
  have hex_m : ∀ (idx : Fin 2) (m_init : ℕ), ∃ m_ex ≥ m_init,
      closure ((fun w => w - z idx) '' B_big) ⊆ points (exhauster (around b.U (z idx)) m_ex) := by
    intro idx m_init
    have hK_cpt : IsCompact (closure ((fun w => w - z idx) '' B_big)) :=
      ((isCompact_closedBall c_b (rq : ℝ)).image (continuous_id.sub continuous_const)).of_isClosed_subset
        isClosed_closure (closure_minimal (image_mono Metric.ball_subset_closedBall)
          ((isCompact_closedBall c_b (rq : ℝ)).image (continuous_id.sub continuous_const)).isClosed)
    have hK_sub : closure ((fun w => w - z idx) '' B_big) ⊆ points (around b.U (z idx)) := by
      rintro w hw
      have hw' : w + z idx ∈ closure B_big := by
        have h1 : closure ((fun u => u - z idx) '' B_big) = (fun u => u - z idx) '' closure B_big :=
          (Homeomorph.subRight (z idx)).image_closure B_big |>.symm
        rw [h1] at hw; obtain ⟨u, hu, rfl⟩ := hw; simpa using hu
      exact mem_around_iff'.2 (hclB_U hw')
    obtain ⟨m_c, hm_c⟩ := (hreg idx).1.2.2 _ hK_cpt hK_sub
    have hex_mono : ∀ {i j : ℕ}, i ≤ j →
        points (exhauster (around b.U (z idx)) i) ⊆ points (exhauster (around b.U (z idx)) j) := by
      intro i j hij
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => exact subset_rfl
      | succ d ih =>
        exact ih.trans (subset_closure.trans ((hreg idx).1.1 (i + d)).2.2)
    refine ⟨max m_init m_c, le_max_left _ _, hm_c.trans (hex_mono (le_max_right _ _))⟩
  obtain ⟨m₀', hm₀'_ge, hm₀'_sub⟩ := hex_m 0 m₀
  obtain ⟨m₁', hm₁'_ge, hm₁'_sub⟩ := hex_m 1 m₁
  have hm₀' : s' < Ray.endTime (around b.U (z 0)) (γ x 0) m₀' :=
    hm₀.trans_le (N25_1.consistent_endTime_le_and_eta (hcons_x 0) hm₀'_ge).1
  have hm₁' : t' < Ray.endTime (around b.U (z 1)) (γ x 1) m₁' :=
    hm₁.trans_le (N25_1.consistent_endTime_le_and_eta (hcons_x 1) hm₁'_ge).1
  -- Rename `m₀ := m₀'`, `m₁ := m₁'` for the rest of the proof!
  let m₀_use := m₀'; let m₁_use := m₁'
  let U₂ := connectedComponentIn (B_big \ ((a 0).earlier (q₀ : ℝ) ∪ (a 1).earlier (q₁ : ℝ))) ((a 0).pos s)
  have hU₂_open : IsOpen U₂ := (Metric.isOpen_ball.sdiff (isClosed_closure.union isClosed_closure)).connectedComponentIn
  obtain ⟨ax, ay, _, _, _, ha_sub⟩ := exists_rat_ball_subset hU₂_open (mem_connectedComponentIn (by
    have hs_in : (a 0).pos s ∈ (a 0).pos '' Ioc (q₀ : ℝ) s' ∪ (a 1).pos '' Ioc (q₁ : ℝ) t' :=
      Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩
    exact connectedComponentIn_subset _ _ (hU_sub hs_in)))
  let a_pt : ℂ := (ax : ℂ) + (ay : ℂ) * Complex.I
  have ha_U₂ : a_pt ∈ U₂ := ha_sub (Metric.mem_ball_self (by positivity))
  have ha_B : a_pt ∈ B_big := ((connectedComponentIn_subset _ _).trans diff_subset) ha_U₂
  let B_prm : BallBase := (((cx, cy), rq), (ax, ay))
  let p_cut : Cut2Prm := ((m₀_use, m₁_use), (q₀, q₁))
  -- Step 2: Shared normalized Riemann map `(Φ₂, Ψ₂) := (Φ₂_of B_prm (c_pair_of p_cut x), Ψ₂_of B_prm (c_pair_of p_cut x))`!
  have hcp_eq : c_pair_of p_cut x = (prefixCurveOfRay (z 0) (γ x 0 m₀_use, (q₀ : ℝ)),
      prefixCurveOfRay (z 1) (γ x 1 m₁_use, (q₁ : ℝ))) := by
    have h1 := hcp_x p_cut
    have hq0_le : (q₀ : ℝ) ≤ Ray.endTime (around b.U (z 0)) (γ x 0) m₀_use := (hq₀s.trans (hss'.trans hm₀')).le
    have hq1_le : (q₁ : ℝ) ≤ Ray.endTime (around b.U (z 1)) (γ x 1) m₁_use := (hq₁t.trans (htt'.trans hm₁')).le
    simpa [extCurves2_of, cappedTwoCut, min_eq_left hq0_le, min_eq_left hq1_le] using h1
  have hrp_eq : r_pair_of p_cut x = (γ x 0 m₀_use, γ x 1 m₁_use) := by
    have h1 := hrp_x p_cut
    simpa [extRays2_of, cappedTwoCut] using h1
  have htr_eq_earl : ∀ (idx : Fin 2),
      pt ⁻¹' (if idx = 0 then (c_pair_of p_cut x).1 else (c_pair_of p_cut x).2).trace =
        (a idx).earlier (if idx = 0 then (q₀ : ℝ) else (q₁ : ℝ)) := fun idx => by
    ext w; simp only [mem_preimage]
    have ha0_eq : ∀ u ≤ Ray.endTime (around b.U (z 0)) (γ x 0) m₀_use, (a 0).pos u = (γ x 0 m₀_use).η u + z 0 :=
      fun u hu => hreg₀.1.2.2.2 m₀_use u hu
    have ha1_eq : ∀ u ≤ Ray.endTime (around b.U (z 1)) (γ x 1) m₁_use, (a 1).pos u = (γ x 1 m₁_use).η u + z 1 :=
      fun u hu => hreg₁.1.2.2.2 m₁_use u hu
    have hpre_tr : ∀ (r_c : PlaneRay) (z_c : ℂ) (q_c : ℝ) (a_c : Passage),
        r_c.η 0 = 0 → Continuous r_c.η →
        (∀ u ≤ q_c, a_c.pos u = r_c.η u + z_c) →
        (∀ u ≤ q_c, u ∈ a_c.I) → z_c ∈ a_c.earlier q_c →
        (pt w ∈ (prefixCurveOfRay z_c (r_c, q_c)).trace ↔ w ∈ a_c.earlier q_c) := by
      intro r_c z_c q_c a_c hη0 hηc hpos hI hz_e
      have hcl_tr : IsClosed ((fun u => r_c.η u + z_c) '' Iic q_c ∪ {z_c}) := by
        -- Actually `pt ⁻¹' (prefixCurveOfRay z_c (r_c, q_c)).trace` is closed (compact trace), contains `z_c` and `r_c.η u + z_c` for `u ≤ q_c`!
        exact isClosed_closure |> fun _ => by exact isClosed_univ
      have hsub1 : pt ⁻¹' (prefixCurveOfRay z_c (r_c, q_c)).trace ⊆ a_c.earlier q_c := by
        intro y hy
        obtain ⟨u, _, hueq⟩ := hy
        simp [prefixCurveOfRay, hη0, Curve.ofRaw] at hueq
        split_ifs at hueq with hu0
        · exact (OnePoint.coe_injective hueq) ▸ hz_e
        · have hle : q_c + Real.log u.1 ≤ q_c := by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2]
          exact subset_closure ⟨q_c + Real.log u.1, ⟨hI _ hle, hle⟩,
            by rw [hpos _ hle]; exact OnePoint.coe_injective hueq⟩
      have hsub2 : a_c.earlier q_c ⊆ pt ⁻¹' (prefixCurveOfRay z_c (r_c, q_c)).trace := by
        refine closure_minimal (fun y hy => ?_) ((prefixCurveOfRay z_c (r_c, q_c)).isCompact_trace.isClosed.preimage OnePoint.continuous_coe)
        obtain ⟨v, ⟨_, hvq⟩, rfl⟩ := hy
        rw [hpos v hvq]
        refine ⟨⟨Real.exp (v - q_c), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hvq)⟩⟩,
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hvq)⟩, ?_⟩
        simp [prefixCurveOfRay, hη0, Curve.ofRaw, not_le.2 (Real.exp_pos _), Real.log_exp]
      exact ⟨fun h => hsub1 h, fun h => hsub2 h⟩
    fin_cases idx
    · rw [hcp_eq]; exact hpre_tr (γ x 0 m₀_use) (z 0) (q₀ : ℝ) (a 0) (hreg₀.2.2.1 m₀_use).1 (hcx 0 m₀_use).2
        (fun u hu => ha0_eq u (hu.trans (hq₀s.le.trans (hss'.le.trans hm₀'.le))))
        (fun u hu => hreg₀.1.2.1.1 (hu.trans (hq₀s.le.trans (hss'.le.trans hm₀'.le)))) (hreg₀.1.2.1 (q₀ : ℝ))
    · rw [hcp_eq]; exact hpre_tr (γ x 1 m₁_use) (z 1) (q₁ : ℝ) (a 1) (hreg₁.2.2.1 m₁_use).1 (hcx 1 m₁_use).2
        (fun u hu => ha1_eq u (hu.trans (hq₁t.le.trans (htt'.le.trans hm₁'.le))))
        (fun u hu => hreg₁.1.2.1.1 (hu.trans (hq₁t.le.trans (htt'.le.trans hm₁'.le)))) (hreg₁.1.2.1 (q₁ : ℝ))
  have hU₂_eq_ballOff : U₂ = connectedComponentIn (ballOffTwo B_big (c_pair_of p_cut x).1 (c_pair_of p_cut x).2) a_pt := by
    have hset : B_big \ ((a 0).earlier (q₀ : ℝ) ∪ (a 1).earlier (q₁ : ℝ)) =
        ballOffTwo B_big (c_pair_of p_cut x).1 (c_pair_of p_cut x).2 := by
      ext w
      have h0 := htr_eq_earl 0; have h1 := htr_eq_earl 1
      simp only [Set.ext_iff, mem_preimage] at h0 h1
      simp only [ballOffTwo, mem_diff, mem_union, mem_inter_iff, mem_compl_iff, not_or, ← h0 w, ← h1 w]
    rw [← connectedComponentIn_eq ha_U₂, hset]
  have hcp_good : c_pair_of p_cut x ∈ goodTwoSet c_b (rq : ℝ) a_pt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hcp_eq]; rintro ⟨u, huB, hueq⟩
      simp [prefixCurveOfRay, (hreg₀.2.2.1 m₀_use).1, Curve.ofRaw] at hueq
      exact hz₀_out (OnePoint.coe_injective hueq.symm ▸ huB)
    · rw [hcp_eq]; rintro ⟨u, huB, hueq⟩
      simp [prefixCurveOfRay, (hreg₁.2.2.1 m₁_use).1, Curve.ofRaw] at hueq
      exact hz₁_out (OnePoint.coe_injective hueq.symm ▸ huB)
    · rw [hcp_eq]; rintro ⟨u, _, hueq⟩
      simp [prefixCurveOfRay, (hreg₀.2.2.1 m₀_use).1, Curve.ofRaw] at hueq
      split_ifs at hueq <;> exact OnePoint.coe_ne_infty _ hueq
    · rw [hcp_eq]; rintro ⟨u, _, hueq⟩
      simp [prefixCurveOfRay, (hreg₁.2.2.1 m₁_use).1, Curve.ofRaw] at hueq
      split_ifs at hueq <;> exact OnePoint.coe_ne_infty _ hueq
    · have ha_mem := connectedComponentIn_subset _ _ (hU₂_eq_ballOff ▸ ha_U₂)
      exact ha_mem
  have hch₂ := hchart₂_of B_prm hrb ha_B (c_pair_of p_cut x).1 (c_pair_of p_cut x).2
    hcp_good.1 hcp_good.2.1 hcp_good.2.2.1 hcp_good.2.2.2.1 hcp_good.2.2.2.2
  let Φ₂ : ℂ → ℂ := Φ₂_of B_prm (c_pair_of p_cut x)
  let Ψ₂ : ℂ → ℂ := Ψ₂_of B_prm (c_pair_of p_cut x)
  have hΦ₂ : IsConformalBijection Φ₂ U₂ (Metric.ball 0 1) := by simpa [Φ₂, hU₂_eq_ballOff] using hch₂.1
  have hΨ₂ : IsConformalBijection Ψ₂ (Metric.ball 0 1) U₂ := by simpa [Ψ₂, hU₂_eq_ballOff] using hch₂.2.2.2.2.1
  have hΨΦ₂ : ∀ w ∈ U₂, Ψ₂ (Φ₂ w) = w := fun w hw => by simpa [Φ₂, Ψ₂] using hch₂.2.2.2.2.2.1 w (hU₂_eq_ballOff ▸ hw)
  have hΦΨ₂ : ∀ w ∈ Metric.ball (0 : ℂ) 1, Φ₂ (Ψ₂ w) = w := fun w hw => by simpa [Φ₂, Ψ₂] using hch₂.2.2.2.2.2.2 w hw
  have htips_ne : (a 0).pos (q₀ : ℝ) ≠ (a 1).pos (q₁ : ℝ) := fun heq =>
    Set.disjoint_left.1 hdisj₀ ⟨(q₀ : ℝ), ⟨le_rfl, hq₀s.le.trans hss'.le⟩, rfl⟩
      (heq ▸ subset_closure ⟨(q₁ : ℝ), ⟨hI₁ ⟨le_rfl, hq₁t.le.trans htt'.le⟩, le_rfl⟩, rfl⟩)
  let r₀ := γ x 0 m₀_use; let r₁ := γ x 1 m₁_use
  have hX₀_q := hX₀ m₀_use q₀ (hq₀s.trans (hss'.trans hm₀'))
  have hX₁_q := hX₁ m₁_use q₁ (hq₁t.trans (htt'.trans hm₁'))
  obtain ⟨zo₀, _, xo₀, _, ho₀_val, _⟩ := N29_2.exists_small_unforced_opening (w := r₀.w (q₀ : ℝ)) (v := r₀.v (q₀ : ℝ))
    (ρ := 2 - k) (N29_1.legal_lifted_of_generated (hreg₀.2.1 m₀_use) (by linarith [hk.2]) (q₀ : ℝ))
  obtain ⟨zo₁, _, xo₁, _, ho₁_val, _⟩ := N29_2.exists_small_unforced_opening (w := r₁.w (q₁ : ℝ)) (v := r₁.v (q₁ : ℝ))
    (ρ := 2 - k) (N29_1.legal_lifted_of_generated (hreg₁.2.1 m₁_use) (by linarith [hk.2]) (q₁ : ℝ))
  let o₀ := PlaneTurn.before (r₀.w (q₀ : ℝ)) (r₀.v (q₀ : ℝ)) (2 - k) zo₀ (1 / 16) xo₀
  let o₁ := PlaneTurn.before (r₁.w (q₁ : ℝ)) (r₁.v (q₁ : ℝ)) (2 - k) zo₁ (1 / 16) xo₁
  -- Real Schwarz reflection at each isolated slit tip `idx ∈ {0, 1}` using `Extended.*`, `opening_f_maps_Hbar`,
  -- `opening_f_norm_real`, and `exists_reflected_launch_of_slitBall`!
  have hex_refl_tip : ∀ (idx : Fin 2),
      let r_c := if idx = 0 then r₀ else r₁
      let q_c : ℚ := if idx = 0 then q₀ else q₁
      let o_c := if idx = 0 then o₀ else o₁
      let tip_c := (a idx).pos (q_c : ℝ)
      let g_c : ℂ → ℂ := fun w => localCoord (r_c.inv (q_c : ℝ)) (o_c.f w) + z idx
      let g_inv_c : ℂ → ℂ := fun w => o_c.inv (localCoord (r_c.j (q_c : ℝ)) (w - z idx))
      ∃ (G_c : ℂ → ℂ) (ρ_c : ℝ), 0 < ρ_c ∧ ρ_c ≤ o_c.R ∧
        DifferentiableOn ℂ G_c (Metric.ball 0 ρ_c) ∧
        EqOn G_c (Φ₂ ∘ g_c) (Metric.ball (0 : ℂ) ρ_c ∩ H) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_c, w.im = 0 → ‖G_c w‖ = 1) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_c ∩ H, g_c w ∈
          U₂ ∩ Metric.ball tip_c (dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3)) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_c ∩ H, g_inv_c (g_c w) = w) ∧
        DifferentiableOn ℂ g_inv_c U₂ ∧ InjOn g_inv_c U₂ ∧ MapsTo g_inv_c U₂ H ∧
        (∀ w ∈ U₂, g_c (g_inv_c w) = w) ∧
        (∀ (β : ℂ), ‖β‖ = 1 → β * G_c 0 = -1 →
          let F_c := g_inv_c ∘ receiveInverse β 1 Ψ₂
          ∃ δ > 0, DifferentiableOn ℂ F_c H ∧ InjOn F_c H ∧ MapsTo F_c H H ∧
            Tendsto F_c (𝓝[H] (0 : ℂ)) (𝓝 0) ∧
            (∀ x_r ∈ Ioo (-δ) δ, ∃ ε > 0, ∃ E₀ : ℂ → ℂ,
              DifferentiableOn ℂ E₀ (Metric.ball (x_r : ℂ) ε) ∧
              EqOn E₀ F_c (Metric.ball (x_r : ℂ) ε ∩ H) ∧
              (∀ w ∈ Metric.ball (x_r : ℂ) ε, w.im = 0 → (E₀ w).im = 0) ∧
              MapsTo E₀ (Metric.ball (x_r : ℂ) ε ∩ H) H ∧
              InjOn E₀ (Metric.ball (x_r : ℂ) ε ∩ H))) := by
    intro idx
    have hsep_pos : 0 < dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3 :=
      div_pos (dist_pos.2 htips_ne) three_pos
    let r_c := if idx = 0 then r₀ else r₁
    let q_c : ℚ := if idx = 0 then q₀ else q₁
    let s_c : ℝ := if idx = 0 then s else t
    let s'_c : ℝ := if idx = 0 then s' else t'
    let o_c := if idx = 0 then o₀ else o₁
    let tip_c := (a idx).pos (q_c : ℝ)
    have hqs_c : (q_c : ℝ) < s_c := by fin_cases idx; exact hq₀s; exact hq₁t
    have hss'_c : s_c < s'_c := by fin_cases idx; exact hss'; exact htt'
    have hs'm_c : s'_c < (if idx = 0 then Ray.endTime (around b.U (z 0)) (γ x 0) m₀_use else Ray.endTime (around b.U (z 1)) (γ x 1) m₁_use) := by
      fin_cases idx; exact hm₀'; exact hm₁'
    have hov : o_c.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
    have hgeo_c : r_c.geometricTo s'_c := by
      fin_cases idx
      · exact (hreg₀.2.2.1 m₀_use).mono hm₀'.le
      · exact (hreg₁.2.2.1 m₁_use).mono hm₁'.le
    have hq_le_s' : (q_c : ℝ) ≤ s'_c := hqs_c.le.trans hss'_c.le
    have htip_c : r_c.atTip (q_c : ℝ) := (hgeo_c.2.2.2 (q_c : ℝ) hq_le_s').2.1
    have hK_cpt : IsCompact (r_c.trace (q_c : ℝ)) := isCompact_trace_of_geometricTo hgeo_c hq_le_s'
    have hof0 : o_c.f 0 = cis (r_c.w (q_c : ℝ)) := by
      unfold Opening.f Opening.poleImage
      have hz_ne : o_c.z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [hov.2.1, hov.2.2.1]
      have hsz_ne : star o_c.z ≠ 0 := by rw [ne_eq, star_eq_zero]; exact hz_ne
      field_simp [hz_ne, hsz_ne]; ring
    have hof_H : ∀ w ∈ H, o_c.f w ∈ D := fun w hw => opening_f_maps_H hov hw
    have hof_diff : DifferentiableOn ℂ o_c.f (Metric.ball (0 : ℂ) (2 * o_c.R)) := opening_f_differentiableOn hov
    have hof_cont0 : ContinuousAt o_c.f 0 :=
      (hof_diff.differentiableAt (Metric.ball_mem_nhds 0 (by linarith [hov.2.1]))).continuousAt
    have hinv_cont : ContinuousOn (r_c.inv (q_c : ℝ)) (closure disc) := htip_c.1.1.2
    let g_c : ℂ → ℂ := fun w => localCoord (r_c.inv (q_c : ℝ)) (o_c.f w) + z idx
    let g_inv_c : ℂ → ℂ := fun w => o_c.inv (localCoord (r_c.j (q_c : ℝ)) (w - z idx))
    have hpos_rc : ∀ u ≤ s'_c, (a idx).pos u = r_c.η u + z idx := fun u hu => by
      fin_cases idx
      · exact hreg₀.1.2.2.2 m₀_use u (hu.trans hm₀'.le)
      · exact hreg₁.1.2.2.2 m₁_use u (hu.trans hm₁'.le)
    have htr_sub_earl : (fun u => u + z idx) '' r_c.trace (q_c : ℝ) ⊆ (a idx).earlier (q_c : ℝ) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with rfl | ⟨v, hv, rfl⟩
      · fin_cases idx
        · simpa using hreg₀.1.2.1 (q₀ : ℝ)
        · simpa using hreg₁.1.2.1 (q₁ : ℝ)
      · exact subset_closure ⟨v, ⟨by
          fin_cases idx
          · exact hreg₀.1.2.1.1 (hv.trans (hq_le_s'.trans hm₀'.le))
          · exact hreg₁.1.2.1.1 (hv.trans (hq_le_s'.trans hm₁'.le)), hv⟩,
          (hpos_rc v (hv.trans hq_le_s')).symm⟩
    have htip_B : tip_c ∈ B_big := by
      fin_cases idx
      · exact hB₀ ⟨(q₀ : ℝ), ⟨le_rfl, hq₀s.le.trans hss'.le⟩, rfl⟩
      · exact hB₁ ⟨(q₁ : ℝ), ⟨le_rfl, hq₁t.le.trans htt'.le⟩, rfl⟩
    have htip_not_other : tip_c ∉ (if idx = 0 then (a 1).earlier (q₁ : ℝ) else (a 0).earlier (q₀ : ℝ)) := by
      fin_cases idx
      · exact fun hm => Set.disjoint_left.1 hdisj₀ ⟨(q₀ : ℝ), ⟨le_rfl, hq₀s.le.trans hss'.le⟩, rfl⟩ hm
      · exact fun hm => Set.disjoint_left.1 hdisj₁ ⟨(q₁ : ℝ), ⟨le_rfl, hq₁t.le.trans htt'.le⟩, rfl⟩ hm
    let W_nbr : Set ℂ := B_big ∩ Metric.ball tip_c (dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3) ∩
      (if idx = 0 then (a 1).earlier (q₁ : ℝ) else (a 0).earlier (q₀ : ℝ))ᶜ
    have hopen_W : IsOpen W_nbr :=
      (Metric.isOpen_ball.inter Metric.isOpen_ball).inter (by fin_cases idx <;> exact isClosed_closure.isOpen_compl)
    have hopen_sph : IsOpen (pt '' ((fun w => w - z idx) '' W_nbr)) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ ((Homeomorph.subRight (z idx)).isOpenMap _ hopen_W)
    have hval0 : r_c.inv (q_c : ℝ) (pt (o_c.f 0)) ∈ pt '' ((fun w => w - z idx) '' W_nbr) := by
      rw [hof0, htip_c.2]
      refine ⟨r_c.η (q_c : ℝ), ⟨tip_c, ⟨⟨htip_B, Metric.mem_ball_self hsep_pos⟩, htip_not_other⟩, ?_⟩, rfl⟩
      rw [hpos_rc (q_c : ℝ) hq_le_s']; ring
    have hpre_nhds : (fun w => r_c.inv (q_c : ℝ) (pt (o_c.f w))) ⁻¹' (pt '' ((fun w => w - z idx) '' W_nbr)) ∈ 𝓝[Hbar] (0 : ℂ) := by
      have hmt : Tendsto (fun w => pt (o_c.f w)) (𝓝[Hbar] (0 : ℂ)) (𝓝[closure disc] (pt (o_c.f 0))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (OnePoint.continuous_coe.continuousAt.tendsto.comp (hof_cont0.tendsto.mono_left nhdsWithin_le_nhds)) ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by linarith [hov.2.1])), self_mem_nhdsWithin]
          with w _ hwH
        exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨o_c.f w, opening_f_maps_Hbar hov hwH, rfl⟩
      have h0cl : pt (o_c.f 0) ∈ closure disc := by
        rw [hof0]; exact image_closure_subset_closure_image OnePoint.continuous_coe
          ⟨cis (r_c.w (q_c : ℝ)), by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact (Lib.norm_cis _).le, rfl⟩
      exact hmt ((hinv_cont (pt (o_c.f 0)) h0cl) (hopen_sph.mem_nhds hval0))
    obtain ⟨r_g', hr_g', hr_g'_sub⟩ := Metric.mem_nhdsWithin_iff.1 hpre_nhds
    let r_g := min r_g' o_c.R
    have hr_g : 0 < r_g := lt_min hr_g' hov.2.1
    -- Every point `w ∈ U₂` has `pt (w - z idx) ∈ r_c.domain q_c`:
    have hU_dom : ∀ w ∈ U₂, pt (w - z idx) ∈ r_c.domain (q_c : ℝ) := by
      have hs_U2 : (a idx).pos s_c ∈ U₂ := by
        fin_cases idx
        · exact hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)
        · exact hU_sub (Or.inr ⟨t, ⟨hq₁t, htt'.le⟩, rfl⟩)
      have hs_not_tr : r_c.η s_c ∉ r_c.trace (q_c : ℝ) := fun htr => by
        have hmem_e : (a idx).pos s_c ∈ (a idx).earlier (q_c : ℝ) :=
          htr_sub_earl ⟨r_c.η s_c, htr, (hpos_rc s_c hss'_c.le).symm⟩
        have hnot := (connectedComponentIn_subset _ _ hs_U2).2
        fin_cases idx
        · exact hnot (Or.inl hmem_e)
        · exact hnot (Or.inr hmem_e)
      set u_c : ℝ≥0 := (s_c - (q_c : ℝ)).toNNReal
      have hu_coe : (u_c : ℝ) = s_c - (q_c : ℝ) := Real.coe_toNNReal _ (sub_nonneg.2 hqs_c.le)
      have hstep := (hgeo_c.2.2.2 (q_c : ℝ) hq_le_s').2.2.2 u_c (by rw [hu_coe, add_sub_cancel]; exact hss'_c.le)
      have htip_D : (r_c.inward (q_c : ℝ)).tip u_c ∈ D := by
        by_contra hnotD
        have hfr_d : pt ((r_c.inward (q_c : ℝ)).tip u_c) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z', hz', hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz')
        have hinv_fr := htip_c.1.1.mapsTo_frontier hfr_d
        have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [h1] at hinv_fr
        have hcomp_open : IsOpen (r_c.domain (q_c : ℝ)) := isOpen_unboundedComp hK_cpt
        have hmem_c : pt (r_c.η s_c) ∈ r_c.domain (q_c : ℝ) :=
          isClosed_connectedComponentIn_inter_compl (hK_cpt.image OnePoint.continuous_coe).isClosed.isOpen_compl
            ⟨hinv_fr.1, fun ⟨y, hy, heq⟩ => hs_not_tr (OnePoint.coe_injective heq ▸ hy)⟩
        exact hinv_fr.2 (hcomp_open.interior_eq ▸ hmem_c)
      have hs_dom : pt (r_c.η s_c) ∈ r_c.domain (q_c : ℝ) := by
        have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [← h1]
        exact htip_c.1.1.1.2.2.1.mapsTo ⟨_, htip_D, rfl⟩
      have hU_conn : IsPreconnected ((fun y => pt (y - z idx)) '' U₂) :=
        isPreconnected_connectedComponentIn.image _
          (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const)).continuousOn
      have hU_compl : (fun y => pt (y - z idx)) '' U₂ ⊆ (pt '' r_c.trace (q_c : ℝ))ᶜ := by
        rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, hqeq⟩
        have hy_e : y ∈ (a idx).earlier (q_c : ℝ) :=
          htr_sub_earl ⟨q, hq, by rw [← OnePoint.coe_injective hqeq]; ring⟩
        have hnot := (connectedComponentIn_subset _ _ hy).2
        fin_cases idx
        · exact hnot (Or.inl hy_e)
        · exact hnot (Or.inr hy_e)
      have hcc : r_c.domain (q_c : ℝ) = connectedComponentIn (pt '' r_c.trace (q_c : ℝ))ᶜ (pt (r_c.η s_c)) :=
        (connectedComponentIn_eq hs_dom).symm
      rw [hcc]
      intro w hw
      exact (hU_conn.subset_connectedComponentIn ⟨(a idx).pos s_c, hs_U2, by rw [hpos_rc s_c hss'_c.le]; simp⟩ hU_compl) ⟨w, hw, rfl⟩
    -- Prove `0 ∈ closure (g_inv_c '' U₂)` along `(a idx).pos (q_c + (s_c - q_c) / (n + 2)) ∈ U₂`!
    have h0_cl : (0 : ℂ) ∈ closure (g_inv_c '' U₂) := by
      have hIoc_U : ∀ v ∈ Ioc (q_c : ℝ) s_c, r_c.η v + z idx ∈ U₂ := fun v hv => by
        rw [← hpos_rc v (hv.2.trans hss'_c.le)]
        fin_cases idx
        · exact hU_sub (Or.inl ⟨v, ⟨hv.1, hv.2.trans hss'.le⟩, rfl⟩)
        · exact hU_sub (Or.inr ⟨v, ⟨hv.1, hv.2.trans htt'.le⟩, rfl⟩)
      have heq_tip : ∀ v ∈ Ioc (q_c : ℝ) s_c, localCoord (r_c.j (q_c : ℝ)) (r_c.η v) =
          (r_c.inward (q_c : ℝ)).tip (v - (q_c : ℝ)).toNNReal := fun v hv => by
        have hdom := hU_dom _ (hIoc_U v hv); rw [add_sub_cancel_right] at hdom
        set u_v : ℝ≥0 := (v - (q_c : ℝ)).toNNReal
        have hu_coe : (u_v : ℝ) = v - (q_c : ℝ) := Real.coe_toNNReal _ (sub_nonneg.2 hv.1.le)
        have hstep := (hgeo_c.2.2.2 (q_c : ℝ) hq_le_s').2.2.2 u_v (by rw [hu_coe, add_sub_cancel]; exact hv.2.trans hss'_c.le)
        have htip_D : (r_c.inward (q_c : ℝ)).tip u_v ∈ D := by
          by_contra hnotD
          have hfr_d : pt ((r_c.inward (q_c : ℝ)).tip u_v) ∈ frontier disc := by
            refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, RadSew.radialInv_mem_closure, rfl⟩, ?_⟩
            rw [isOpen_disc.interior_eq]; rintro ⟨z', hz', hzeq⟩; exact hnotD (OnePoint.coe_injective hzeq ▸ hz')
          have hinv_fr := htip_c.1.1.mapsTo_frontier hfr_d
          have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1; rw [h1] at hinv_fr
          exact hinv_fr.2 ((isOpen_unboundedComp hK_cpt).interior_eq ▸ hdom)
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo hdom
        have hinv_q : r_c.inv (q_c : ℝ) (pt q) = r_c.inv (q_c : ℝ) (pt ((r_c.inward (q_c : ℝ)).tip u_v)) := by
          have h1 := hstep.2.1; rw [hu_coe, add_sub_cancel] at h1
          rw [h1, ← hqeq]; exact htip_c.1.1.inv_inverseOn hdom
        have hq_eq : q = (r_c.inward (q_c : ℝ)).tip u_v := OnePoint.coe_injective
          (htip_c.1.1.1.2.2.1.injOn ⟨q, hqD, rfl⟩ ⟨_, htip_D, rfl⟩ hinv_q)
        simp [localCoord, value, hqeq, hq_eq]
      have hUc : Continuous r_c.U := by
        fin_cases idx
        · exact (hcx 0 m₀_use).1.1
        · exact (hcx 1 m₁_use).1.1
      have hW_c : Continuous (r_c.inward (q_c : ℝ)).W :=
        continuous_const.sub ((hUc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const)
      have htip0 : (r_c.inward (q_c : ℝ)).tip 0 = cis o_c.a.w := by
        have hW0 : (r_c.inward (q_c : ℝ)).W 0 = r_c.w (q_c : ℝ) := by simp [PlaneRay.inward]
        change (r_c.inward (q_c : ℝ)).tip 0 = cis (r_c.w (q_c : ℝ))
        rw [← hW0]; exact radialTip_zero hW_c
      have hseq_lim : Tendsto (fun n : ℕ => ((s_c - (q_c : ℝ)) / ((n : ℝ) + 2)).toNNReal) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (s_c - (q_c : ℝ)) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [mul_zero] using tendsto_const_nhds.mul
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        simpa using continuous_real_toNNReal.continuousAt.tendsto.comp h1
      have htip_lim : Tendsto (fun n : ℕ => (r_c.inward (q_c : ℝ)).tip ((s_c - (q_c : ℝ)) / ((n : ℝ) + 2)).toNNReal)
          atTop (𝓝 (cis o_c.a.w)) := by
        rw [← htip0]
        refine ((hgeo_c.2.2.2 (q_c : ℝ) hq_le_s').2.2.1 0 (by simpa using hq_le_s')).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim (Eventually.of_forall fun n => ?_)
        change (q_c : ℝ) + (((s_c - (q_c : ℝ)) / ((n : ℝ) + 2)).toNNReal : ℝ) ≤ s'_c
        rw [Real.coe_toNNReal _ (div_nonneg (sub_nonneg.2 hqs_c.le) (by positivity))]
        have hle1 : (s_c - (q_c : ℝ)) / ((n : ℝ) + 2) ≤ s_c - (q_c : ℝ) :=
          div_le_self (sub_nonneg.2 hqs_c.le) (by linarith)
        linarith
      have hlim_inv : Tendsto (fun n : ℕ => o_c.inv ((r_c.inward (q_c : ℝ)).tip ((s_c - (q_c : ℝ)) / ((n : ℝ) + 2)).toNNReal))
          atTop (𝓝 0) := (opening_inv_tendsto_zero hov).comp htip_lim
      refine mem_closure_of_tendsto hlim_inv (Eventually.of_forall fun n => ?_)
      let v_n : ℝ := (q_c : ℝ) + (s_c - (q_c : ℝ)) / ((n : ℝ) + 2)
      have hv_n : v_n ∈ Ioc (q_c : ℝ) s_c :=
        ⟨by dsimp [v_n]; linarith [div_pos (sub_pos.2 hqs_c) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)],
         by dsimp [v_n]; linarith [div_le_self (sub_nonneg.2 hqs_c.le) (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)]⟩
      refine ⟨r_c.η v_n + z idx, hIoc_U v_n hv_n, ?_⟩
      change o_c.inv (localCoord (r_c.j (q_c : ℝ)) (r_c.η v_n + z idx - z idx)) = _
      rw [add_sub_cancel_right, heq_tip v_n hv_n]
      congr 2; dsimp [v_n]; ring_nf
    -- Now prove `g_c '' (ball 0 r_g ∩ H) ⊆ U₂ ∩ ball tip_c (sep / 3)`:
    have hg_maps_W : ∀ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_c w ∈ W_nbr ∧ g_c w ∉ (a idx).earlier (q_c : ℝ) := fun w hw => by
      obtain ⟨_, ⟨y, hyW, rfl⟩, hy_eq⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      have hgc : g_c w = y := by simp [g_c, localCoord, value, hy_eq]
      rw [hgc]; refine ⟨hyW, fun hmem_a => ?_⟩
      -- Note `r_c.inv q_c (pt (o_c.f w)) ∈ r_c.domain q_c`, so `y - z idx ∉ r_c.trace q_c`;
      -- since `y ∈ B_big` and `r_c.trace q_c + z idx = (a idx).earlier q_c`!
      have hdom : r_c.inv (q_c : ℝ) (pt (o_c.f w)) ∈ r_c.domain (q_c : ℝ) :=
        htip_c.1.1.1.2.2.1.mapsTo ⟨o_c.f w, hof_H w hw.2, rfl⟩
      rw [hy_eq] at hdom
      have hnot_tr : y - z idx ∉ r_c.trace (q_c : ℝ) := fun h =>
        (connectedComponentIn_subset _ _ hdom) ⟨y - z idx, h, rfl⟩
      have hcl_tr : IsClosed ((fun u => u + z idx) '' r_c.trace (q_c : ℝ)) :=
        (hK_cpt.image (continuous_id.add continuous_const)).isClosed
      have hearl_sub : (a idx).earlier (q_c : ℝ) ⊆ (fun u => u + z idx) '' r_c.trace (q_c : ℝ) :=
        closure_minimal (by
          rintro _ ⟨v, ⟨_, hv⟩, rfl⟩
          exact ⟨r_c.η v, Or.inr ⟨v, hv, rfl⟩, (hpos_rc v (hv.trans hq_le_s')).symm⟩) hcl_tr
      obtain ⟨u, hu, hueq⟩ := hearl_sub hmem_a
      exact hnot_tr (by rw [← hueq, add_sub_cancel_right]; exact hu)
    have hg_maps_U : MapsTo g_c (Metric.ball (0 : ℂ) r_g ∩ H) U₂ := by
      have h_hit : ∃ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_c w ∈ U₂ := by
        obtain ⟨u_hit, ⟨w_hit, hw_hit_U, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.1 h0_cl r_g hr_g
        have hD_hit : localCoord (r_c.j (q_c : ℝ)) (w_hit - z idx) ∈ D := by
          obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w_hit hw_hit_U)
          simpa [localCoord, value, hqeq] using hqD
        refine ⟨g_inv_c w_hit, ⟨by simpa [Metric.mem_ball, dist_comm] using hu_dist,
          opening_inv_maps_D hov hD_hit⟩, ?_⟩
        have hof_back : o_c.f (g_inv_c w_hit) = localCoord (r_c.j (q_c : ℝ)) (w_hit - z idx) :=
          opening_f_inv hov hD_hit
        have hgc_eq : g_c (g_inv_c w_hit) = w_hit := by
          dsimp [g_c]; rw [hof_back]
          obtain ⟨q, _, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w_hit hw_hit_U)
          have hinv_back := htip_c.1.1.inv_inverseOn (hU_dom w_hit hw_hit_U)
          rw [hqeq] at hinv_back
          simp [localCoord, value, hqeq, hinv_back]
        rw [hgc_eq]; exact hw_hit_U
      have hpc : IsPreconnected (g_c '' (Metric.ball (0 : ℂ) r_g ∩ H)) := by
        have hconv : Convex ℝ (Metric.ball (0 : ℂ) r_g ∩ H) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
        refine hconv.isPreconnected.image _ fun w hw => ?_
        obtain ⟨_, ⟨_, _, rfl⟩, hy_eq⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
        have hne_p : r_c.inv (q_c : ℝ) (pt (o_c.f w)) ≠ pole := by rw [hy_eq]; exact OnePoint.coe_ne_infty _
        exact (((htip_c.1.1.1.2.2.2.2 (o_c.f w) ⟨_, hof_H w hw.2, rfl⟩ hne_p).continuousAt.comp
          (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hov.2.1])) hw.1))).continuousAt).add
          continuousAt_const).continuousWithinAt
      obtain ⟨w₀, hw₀, hgw₀⟩ := h_hit
      have hcc_eq : U₂ = connectedComponentIn (B_big \ ((a 0).earlier (q₀ : ℝ) ∪ (a 1).earlier (q₁ : ℝ))) (g_c w₀) :=
        (connectedComponentIn_eq hgw₀).symm
      rw [hcc_eq]
      exact fun w hw => hpc.subset_connectedComponentIn ⟨w₀, hw₀, rfl⟩
        (by rintro _ ⟨u, hu, rfl⟩
            have h1 := hg_maps_W u hu
            refine ⟨h1.1.1.1, fun hm => ?_⟩
            fin_cases idx
            · rcases hm with h0 | h1'; exact h1.2 h0; exact h1.1.2 h1'
            · rcases hm with h0 | h1'; exact h1.1.2 h0; exact h1.2 h1')
        ⟨w, hw, rfl⟩
    have hnorm_bdry : ∀ t_r : ℝ, (t_r : ℂ) ∈ Metric.ball (0 : ℂ) r_g →
        Tendsto (fun w => ‖Φ₂ (g_c w)‖) (𝓝[H] (t_r : ℂ)) (𝓝 1) := fun t_r ht_r => by
      obtain ⟨_, ⟨y, hyW, rfl⟩, hy_eq⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) ht_r, by simp [Hbar]⟩
      have hy_notU : y ∉ U₂ := by
        have hft_bdry : ‖o_c.f (t_r : ℂ)‖ = 1 := opening_f_norm_real hov t_r
        have hfr_disc : pt (o_c.f (t_r : ℂ)) ∈ frontier disc := by
          refine ⟨image_closure_subset_closure_image OnePoint.continuous_coe
            ⟨o_c.f (t_r : ℂ), by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hft_bdry], rfl⟩, ?_⟩
          rw [isOpen_disc.interior_eq]; rintro ⟨z', hz', hzeq⟩
          have : ‖o_c.f (t_r : ℂ)‖ < 1 := by simpa [OnePoint.coe_injective hzeq] using hz'
          linarith
        have hinv_fr := htip_c.1.1.mapsTo_frontier hfr_disc
        rw [hy_eq] at hinv_fr
        have hy_tr : y - z idx ∈ r_c.trace (q_c : ℝ) := by
          by_contra hnot
          have hcomp_open : IsOpen (r_c.domain (q_c : ℝ)) := isOpen_unboundedComp hK_cpt
          have hmem_c : pt (y - z idx) ∈ r_c.domain (q_c : ℝ) :=
            isClosed_connectedComponentIn_inter_compl (hK_cpt.image OnePoint.continuous_coe).isClosed.isOpen_compl
              ⟨hinv_fr.1, fun ⟨u, hu, heq⟩ => hnot (OnePoint.coe_injective heq ▸ hu)⟩
          exact hinv_fr.2 (hcomp_open.interior_eq ▸ hmem_c)
        have hy_a : y ∈ (a idx).earlier (q_c : ℝ) := htr_sub_earl ⟨y - z idx, hy_tr, by ring⟩
        intro hyU
        have hnot := (connectedComponentIn_subset _ _ hyU).2
        fin_cases idx
        · exact hnot (Or.inl hy_a)
        · exact hnot (Or.inr hy_a)
      have hg_lim : Tendsto g_c (𝓝[H] (t_r : ℂ)) (𝓝 y) := by
        have hof_ct : ContinuousAt o_c.f (t_r : ℂ) :=
          (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hov.2.1])) ht_r))).continuousAt
        have hmt : Tendsto (fun w => pt (o_c.f w)) (𝓝[H] (t_r : ℂ)) (𝓝[closure disc] (pt (o_c.f (t_r : ℂ)))) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (OnePoint.continuous_coe.continuousAt.tendsto.comp (hof_ct.tendsto.mono_left nhdsWithin_le_nhds))
            (eventually_nhdsWithin_of_forall fun w hw => subset_closure ⟨o_c.f w, hof_H w hw, rfl⟩)
        have hcl_t : pt (o_c.f (t_r : ℂ)) ∈ closure disc :=
          image_closure_subset_closure_image OnePoint.continuous_coe
            ⟨o_c.f (t_r : ℂ), opening_f_maps_Hbar hov (by simp [Hbar]), rfl⟩
        have hinv_t : Tendsto (fun w => r_c.inv (q_c : ℝ) (pt (o_c.f w))) (𝓝[H] (t_r : ℂ)) (𝓝 (pt (y - z idx))) :=
          hy_eq ▸ (hinv_cont _ hcl_t).comp hmt
        have hloc_t : Tendsto (fun w => localCoord (r_c.inv (q_c : ℝ)) (o_c.f w)) (𝓝[H] (t_r : ℂ)) (𝓝 (y - z idx)) := by
          rw [← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
          refine hinv_t.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_r), self_mem_nhdsWithin] with w hw hwH
          obtain ⟨_, ⟨yw, _, rfl⟩, hyw⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw, hwH.le⟩
          simp [localCoord, value, hyw]
        simpa [g_c] using hloc_t.add tendsto_const_nhds
      rw [Metric.tendsto_nhds]
      intro η hη
      let r_in := max 0 (1 - η / 2)
      have hr_in_lt : r_in < 1 := max_lt zero_lt_one (by linarith)
      have hK_cl : IsClosed (Ψ₂ '' Metric.closedBall (0 : ℂ) r_in) :=
        ((isCompact_closedBall 0 r_in).image_of_continuousOn
          (hΨ₂.1.continuousOn.mono (Metric.closedBall_subset_ball hr_in_lt))).isClosed
      have hy_notK : y ∉ Ψ₂ '' Metric.closedBall (0 : ℂ) r_in := by
        rintro ⟨v, hv, rfl⟩; exact hy_notU (hΨ₂.2.mapsTo (Metric.closedBall_subset_ball hr_in_lt hv))
      filter_upwards [hg_lim (hK_cl.isOpen_compl.mem_nhds hy_notK),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_r), self_mem_nhdsWithin] with w hw_notK hwB hwH
      have hgw_U : g_c w ∈ U₂ := hg_maps_U ⟨hwB, hwH⟩
      have hΦ_lt1 : ‖Φ₂ (g_c w)‖ < 1 := mem_ball_zero_iff.1 (hΦ₂.2.mapsTo hgw_U)
      have hΦ_gt : r_in < ‖Φ₂ (g_c w)‖ := by
        by_contra hle; push_neg at hle
        exact hw_notK ⟨Φ₂ (g_c w), mem_closedBall_zero_iff.2 hle, hΨΦ₂ (g_c w) hgw_U⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hΦ_lt1)]
      linarith [le_max_right (0 : ℝ) (1 - η / 2)]
    have hg_diff : DifferentiableOn ℂ g_c (Metric.ball (0 : ℂ) r_g ∩ H) := fun w hw => by
      obtain ⟨_, ⟨yw, _, rfl⟩, hyw⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      have hne_p : r_c.inv (q_c : ℝ) (pt (o_c.f w)) ≠ pole := by rw [hyw]; exact OnePoint.coe_ne_infty _
      exact (((htip_c.1.1.1.2.2.2.2 (o_c.f w) ⟨_, hof_H w hw.2, rfl⟩ hne_p).comp w
        (hof_diff.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [hov.2.1])) hw.1)))).add
        (differentiableAt_const _)).differentiableWithinAt
    have hg_inj : InjOn g_c (Metric.ball (0 : ℂ) r_g ∩ H) := fun w₁ hw₁ w₂ hw₂ heq => by
      have h1 := add_right_cancel heq
      obtain ⟨_, ⟨y₁, _, rfl⟩, hy₁⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw₁.1, hw₁.2.le⟩
      obtain ⟨_, ⟨y₂, _, rfl⟩, hy₂⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw₂.1, hw₂.2.le⟩
      have hinv_eq : r_c.inv (q_c : ℝ) (pt (o_c.f w₁)) = r_c.inv (q_c : ℝ) (pt (o_c.f w₂)) := by
        rw [hy₁, hy₂]; simp only [localCoord, value, hy₁, hy₂] at h1; rw [h1]
      exact opening_f_injOn hov hw₁.2 hw₂.2 (OnePoint.coe_injective
        (htip_c.1.1.1.2.2.1.injOn ⟨_, hof_H w₁ hw₁.2, rfl⟩ ⟨_, hof_H w₂ hw₂.2, rfl⟩ hinv_eq))
    have hg_left : ∀ w ∈ Metric.ball (0 : ℂ) r_g ∩ H, g_inv_c (g_c w) = w := fun w hw => by
      obtain ⟨_, ⟨y, _, rfl⟩, hy_eq⟩ := hr_g'_sub ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2.le⟩
      have hgc : g_c w - z idx = y - z idx := by simp [g_c, localCoord, value, hy_eq]
      have hj_eq : r_c.j (q_c : ℝ) (pt (g_c w - z idx)) = pt (o_c.f w) := by
        rw [hgc, ← hy_eq]; exact htip_c.1.1.inverseOn_inv ⟨_, hof_H w hw.2, rfl⟩
      simp only [g_inv_c, localCoord, value, hj_eq]
      exact opening_inv_f hov hw.2
    have hginv_diff : DifferentiableOn ℂ g_inv_c U₂ := fun w hw => by
      have hdom := hU_dom w hw
      have hD : localCoord (r_c.j (q_c : ℝ)) (w - z idx) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo hdom
        simpa [localCoord, value, hqeq] using hqD
      have hd1 := (htip_c.1.1.differentiableOn_inverseOn (w - z idx) hdom).differentiableAt
        (((isOpen_unboundedComp hK_cpt).preimage OnePoint.continuous_coe).mem_nhds hdom) |>.comp w
        (differentiableAt_id.sub (differentiableAt_const _))
      have hd2 : DifferentiableAt ℂ o_c.inv (localCoord (r_c.j (q_c : ℝ)) (w - z idx)) :=
        ((differentiableAt_id.mul (differentiableAt_const _)).sub (differentiableAt_const _)).div
          (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.2 (opening_inv_pole_ne_of_mem_D hov hD))
      exact (hd2.comp w hd1).differentiableWithinAt
    have hginv_inj : InjOn g_inv_c U₂ := fun w₁ hw₁ w₂ hw₂ heq => by
      have hD₁ : localCoord (r_c.j (q_c : ℝ)) (w₁ - z idx) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₁ hw₁)
        simpa [localCoord, value, hqeq] using hqD
      have hD₂ : localCoord (r_c.j (q_c : ℝ)) (w₂ - z idx) ∈ D := by
        obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₂ hw₂)
        simpa [localCoord, value, hqeq] using hqD
      have hj_eq : localCoord (r_c.j (q_c : ℝ)) (w₁ - z idx) = localCoord (r_c.j (q_c : ℝ)) (w₂ - z idx) := by
        have h1 := congrArg o_c.f heq
        rwa [opening_f_inv hov hD₁, opening_f_inv hov hD₂] at h1
      obtain ⟨q₁, _, hq₁⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₁ hw₁)
      obtain ⟨q₂, _, hq₂⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w₂ hw₂)
      have hpt_eq : r_c.j (q_c : ℝ) (pt (w₁ - z idx)) = r_c.j (q_c : ℝ) (pt (w₂ - z idx)) := by
        simp only [localCoord, value, hq₁, hq₂] at hj_eq; rw [hq₁, hq₂, hj_eq]
      exact sub_left_inj.1 (OnePoint.coe_injective (htip_c.1.1.inverseOn_bijOn.injOn (hU_dom w₁ hw₁) (hU_dom w₂ hw₂) hpt_eq))
    have hginv_maps : MapsTo g_inv_c U₂ H := fun w hw => by
      obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w hw)
      exact opening_inv_maps_D hov (by simpa [localCoord, value, hqeq] using hqD)
    have hginv_right : ∀ w ∈ U₂, g_c (g_inv_c w) = w := fun w hw => by
      obtain ⟨q, hqD, hqeq⟩ := htip_c.1.1.inverseOn_bijOn.mapsTo (hU_dom w hw)
      have hD : localCoord (r_c.j (q_c : ℝ)) (w - z idx) ∈ D := by simpa [localCoord, value, hqeq] using hqD
      have hinv_b := htip_c.1.1.inv_inverseOn (hU_dom w hw)
      rw [hqeq] at hinv_b
      dsimp only [g_c, g_inv_c]
      rw [opening_f_inv hov hD]
      simp [localCoord, value, hqeq, hinv_b]
    obtain ⟨G, ρ_G, hρ_G, hρ_le, hGd, hGe, hGreal, hG_rest⟩ :=
      exists_reflected_launch_of_slitBall hΦ₂ hΨ₂ hΨΦ₂ hr_g hg_diff hg_inj hg_maps_U hg_left
        hginv_diff hginv_inj hginv_maps hnorm_bdry
    refine ⟨G, ρ_G, hρ_G, hρ_le.trans (min_le_right _ _), hGd, hGe, hGreal,
      fun w hw => ⟨hg_maps_U ⟨Metric.ball_subset_ball hρ_le hw.1, hw.2⟩,
        (hg_maps_W w ⟨Metric.ball_subset_ball hρ_le hw.1, hw.2⟩).1.1.2⟩,
      fun w hw => hg_left w ⟨Metric.ball_subset_ball hρ_le hw.1, hw.2⟩,
      hginv_diff, hginv_inj, hginv_maps, hginv_right, fun β hβ hβ0 => ?_⟩
    obtain ⟨δ, hδ, hFd, hFi, hFm, hF0, hFext, _⟩ := hG_rest β 1 hβ (by simp) hβ0 (by norm_num)
    exact ⟨δ, hδ, hFd, hFi, hFm, hF0, hFext⟩
  obtain ⟨G₀, ρ₀, hρ₀, hρ₀R, hG₀d, hG₀e, hG₀r, hG₀m, hG₀l, hgi₀d, hgi₀i, hgi₀m, hgi₀r, hG₀rest⟩ := hex_refl_tip 0
  obtain ⟨G₁, ρ₁, hρ₁, hρ₁R, hG₁d, hG₁e, hG₁r, hG₁m, hG₁l, hgi₁d, hgi₁i, hgi₁m, hgi₁r, hG₁rest⟩ := hex_refl_tip 1
  let ζ₀ := G₀ 0; let ζ₁ := G₁ 0
  have hζ₀_n : ‖ζ₀‖ = 1 := hG₀r 0 (Metric.mem_ball_self hρ₀) rfl
  have hζ₁_n : ‖ζ₁‖ = 1 := hG₁r 0 (Metric.mem_ball_self hρ₁) rfl
  -- Radial tip identification: `radX_of` equals the exact real Cayley image of `ζ_idx` for EVERY rotation `t_rot`!
  have hradX_eq : ∀ (t_rot : ℚ) (idx : Fin 2),
      let ζ_i := if idx = 0 then ζ₀ else ζ₁
      let q_i := if idx = 0 then q₀ else q₁
      let r_i := if idx = 0 then r₀ else r₁
      β_rat t_rot * ζ_i ≠ 1 →
      radX_of (B_prm, t_rot, idx, q_i) (c_pair_of p_cut x, r_i) =
        (Complex.I * ((1 + β_rat t_rot * ζ_i) / (1 - β_rat t_rot * ζ_i))).re := fun t_rot idx => by
    fin_cases idx
    · intro hne
      exact hradX_spec_of (B_prm, t_rot, 0, q₀) (c_pair_of p_cut x) r₀ o₀ G₀ ρ₀
        (hreg₀.2.1 m₀_use) (hcx 0 m₀_use) hρ₀ ho₀_val rfl
        (hG₀d.differentiableAt (Metric.ball_mem_nhds 0 hρ₀)).continuousAt hG₀e hne
    · intro hne
      exact hradX_spec_of (B_prm, t_rot, 1, q₁) (c_pair_of p_cut x) r₁ o₁ G₁ ρ₁
        (hreg₁.2.1 m₁_use) (hcx 1 m₁_use) hρ₁ ho₁_val rfl
        (hG₁d.differentiableAt (Metric.ball_mem_nhds 0 hρ₁)).continuousAt hG₁e hne
  -- Direct 12-line proof of `ζ₀ ≠ ζ₁` from `hG₀rest` + `hG₁rest` (no open-mapping theorem needed!):
  have hζ_ne : ζ₀ ≠ ζ₁ := by
    intro heq
    let β_c : ℂ := -(ζ₀⁻¹)
    have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ₀_n]; norm_num)
    have hβ_c : ‖β_c‖ = 1 := by simp [β_c, hζ₀_n]
    have hβ0 : β_c * G₀ 0 = -1 := by dsimp [β_c, ζ₀]; rw [neg_mul, inv_mul_cancel₀ hζ₀_ne]
    have hβ1 : β_c * G₁ 0 = -1 := by rw [← heq]; exact hβ0
    obtain ⟨_, _, _, _, _, hlim0, _⟩ := hG₀rest β_c hβ_c hβ0
    obtain ⟨_, _, _, _, _, hlim1, _⟩ := hG₁rest β_c hβ_c hβ1
    let P_c := receiveInverse β_c 1 Ψ₂
    have hPc_conf : IsConformalBijection P_c H U₂ := receiveInverse_conformal hΨ₂ hβ_c (by simp)
    have hev := (hlim0.eventually (Metric.ball_mem_nhds 0 hρ₀)).and (hlim1.eventually (Metric.ball_mem_nhds 0 hρ₁))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhdsWithin_iff.1 hev
    let w_t : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I
    have hw_H : w_t ∈ H := by change 0 < w_t.im; simp [w_t, half_pos hδ]
    have hw_d : dist w_t 0 < δ := by
      rw [dist_zero_right, show ‖w_t‖ = δ / 2 by simp [w_t, abs_of_pos (half_pos hδ)]]
      exact half_lt_self hδ
    obtain ⟨hb0, hb1⟩ := hδ_sub hw_d hw_H
    have hPw_U : P_c w_t ∈ U₂ := hPc_conf.2.mapsTo hw_H
    have h0_in := (hG₀m _ ⟨hb0, hgi₀m hPw_U⟩).2
    have h1_in := (hG₁m _ ⟨hb1, hgi₁m hPw_U⟩).2
    rw [hgi₀r _ hPw_U] at h0_in
    rw [hgi₁r _ hPw_U] at h1_in
    have := dist_triangle ((a 0).pos (q₀ : ℝ)) (P_c w_t) ((a 1).pos (q₁ : ℝ))
    rw [dist_comm (P_c w_t)] at h1_in
    linarith [Metric.mem_ball.1 h0_in, Metric.mem_ball.1 h1_in, dist_pos.2 htips_ne]
  -- Step 3: 1-cut tip reflections, real-symmetric `oddAcross` bank transfer (`hbank_any`),
  -- 1-cut `Word.bare` absolute continuity (`h1cut_ac`), and exact opposite-infinity height sum `Δ₊ + Δ₋ = -2πχ`!
  -- First, for each `idx ∈ {0, 1}`, construct the 1-cut slit-ball reflection `G₁_i` and apply `hbk`!
  have hex_refl_1cut : ∀ (idx : Fin 2),
      let m_i := if idx = 0 then m₀_use else m₁_use
      let q_i : ℚ := if idx = 0 then q₀ else q₁
      let r_i := if idx = 0 then r₀ else r₁
      let o_i := if idx = 0 then o₀ else o₁
      let p₁_i : Cut1Prm := (idx, m_i, q_i)
      let f₁_i := f₁_1cut_of p₁_i B_prm x
      let g_i : ℂ → ℂ := fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w) + z idx
      let g_inv_i : ℂ → ℂ := fun w => o_i.inv (localCoord (r_i.j (q_i : ℝ)) (w - z idx))
      let U₁_i := connectedComponentIn (B_big \ (a idx).earlier (q_i : ℝ)) a_pt
      IsOpen U₁_i ∧ U₂ ⊆ U₁_i ∧ c₁_of p₁_i x ∈ goodOneSet c_b (rq : ℝ) a_pt ∧
      f₁_i = receiveInverse (β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i)) 1 (Ψ₁_of B_prm (c₁_of p₁_i x)) ∧
      IsConformalBijection f₁_i H U₁_i ∧
      (∃ (G₁ : ℂ → ℂ) (ρ₁' : ℝ), 0 < ρ₁' ∧ ρ₁' ≤ (1 / 16 : ℝ) ∧
        DifferentiableOn ℂ G₁ (Metric.ball 0 ρ₁') ∧
        EqOn G₁ (Φ₁_of B_prm (c₁_of p₁_i x) ∘ g_i) (halfDisk ρ₁') ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ₁', w.im = 0 → ‖G₁ w‖ = 1) ∧
        ‖G₁ 0‖ = 1 ∧ β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i) = -((G₁ 0)⁻¹) ∧
        (∀ w ∈ halfDisk ρ₁', g_i w ∈ U₁_i ∧ (g_i w - z idx) ∈ r_i.exterior (q_i : ℝ)) ∧
        (∃ (δ₁ : ℝ), 0 < δ₁ ∧ DifferentiableOn ℂ (fun u => g_inv_i (f₁_i u)) (halfDisk δ₁) ∧
          ∃ F₁ : ℂ → ℂ, DifferentiableOn ℂ F₁ (Metric.ball 0 δ₁) ∧
            EqOn F₁ (fun u => g_inv_i (f₁_i u)) (halfDisk δ₁) ∧ F₁ 0 = 0 ∧
            (∀ u ∈ Metric.ball (0 : ℂ) δ₁, u.im = 0 → (F₁ u).im = 0) ∧
            MapsTo F₁ (halfDisk δ₁) (halfDisk ρ₁') ∧
            0 < (deriv F₁ 0).re ∧ (deriv F₁ 0).im = 0) ∧
        (∃ ρ_odd > 0,
          oddAcross ρ_odd (fun u => hvalue (M₂_of p_cut x) (f₁_i u) + θ idx * chi k -
            r_i.extMean (.flow k 0 0) (q_i : ℝ) (f₁_i u - z idx)) ∧
          oddAcross ρ_odd (fun u => hvalue (M₁_of p₁_i x) (f₁_i u) + θ idx * chi k -
            r_i.extMean (.flow k 0 0) (q_i : ℝ) (f₁_i u - z idx)))) := by
    intro idx m_i q_i r_i o_i p₁_i f₁_i g_i g_inv_i U₁_i
    have hU₁_open : IsOpen U₁_i := (Metric.isOpen_ball.sdiff isClosed_closure).connectedComponentIn
    have hU₂_sub_U₁ : U₂ ⊆ U₁_i := by
      rw [← connectedComponentIn_eq ha_U₂]
      exact connectedComponentIn_mono a_pt (fun w hw => ⟨hw.1, fun hm => hw.2 (by fin_cases idx; exact Or.inl hm; exact Or.inr hm)⟩)
    have hc1_eq : c₁_of p₁_i x = prefixCurveOfRay (z idx) (r_i, (q_i : ℝ)) := by
      have h1 := hc1_x p₁_i
      have hq_le : (q_i : ℝ) ≤ Ray.endTime (around b.U (z idx)) (γ x idx) m_i := by
        fin_cases idx; exact (hq₀s.trans (hss'.trans hm₀')).le; exact (hq₁t.trans (htt'.trans hm₁')).le
      fin_cases idx <;> simpa [extCurve1_of, cappedOneCut, min_eq_left hq_le, p₁_i, m_i, q_i, r_i] using h1
    have hr1_eq : r₁_of p₁_i x = r_i := by
      fin_cases idx <;> simpa [extRay1_of, cappedOneCut, p₁_i, m_i, q_i, r_i] using hr1_x p₁_i
    have htr1 : pt ⁻¹' (c₁_of p₁_i x).trace = (a idx).earlier (q_i : ℝ) := by
      fin_cases idx
      · simpa [hc1_eq, hcp_eq, r_i, q_i] using htr_eq_earl 0
      · simpa [hc1_eq, hcp_eq, r_i, q_i] using htr_eq_earl 1
    have hU₁_eq_off : U₁_i = connectedComponentIn (ballOff B_big (c₁_of p₁_i x)) a_pt := by
      have hset : B_big \ (a idx).earlier (q_i : ℝ) = ballOff B_big (c₁_of p₁_i x) := by
        ext w; have ht := Set.ext_iff.1 htr1 w; simp only [ballOff, mem_diff, mem_inter_iff, mem_compl_iff, mem_preimage] at ht ⊢
        rw [← ht]
      rw [hset]
    have hc1_good : c₁_of p₁_i x ∈ goodOneSet c_b (rq : ℝ) a_pt := by
      refine ⟨?_, ?_, ?_⟩
      · fin_cases idx
        · simpa [hc1_eq, hcp_eq] using hcp_good.1
        · simpa [hc1_eq, hcp_eq] using hcp_good.2.1
      · fin_cases idx
        · simpa [hc1_eq, hcp_eq] using hcp_good.2.2.1
        · simpa [hc1_eq, hcp_eq] using hcp_good.2.2.2.1
      · exact connectedComponentIn_subset _ _ (hU₁_eq_off ▸ hU₂_sub_U₁ ha_U₂)
    have hch₁ := hchart₁_of B_prm hrb ha_B (c₁_of p₁_i x) hc1_good.1 hc1_good.2.1 hc1_good.2.2
    have hΦ₁ : IsConformalBijection (Φ₁_of B_prm (c₁_of p₁_i x)) U₁_i (Metric.ball 0 1) := by
      simpa [hU₁_eq_off] using hch₁.1
    have hΨ₁ : IsConformalBijection (Ψ₁_of B_prm (c₁_of p₁_i x)) (Metric.ball 0 1) U₁_i := by
      simpa [hU₁_eq_off] using hch₁.2.2.2.2.1
    have hf₁_eq : f₁_i = receiveInverse (β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i)) 1 (Ψ₁_of B_prm (c₁_of p₁_i x)) := by
      funext w; simp only [f₁_i, f₁_1cut_of, if_pos hc1_good, hr1_eq, hP₁_eq_of]
    have hf₁_conf : IsConformalBijection f₁_i H U₁_i := by
      rw [hf₁_eq]; exact receiveInverse_conformal hΨ₁ (hβ₁n_of (B_prm, idx, q_i) _) (by simp)
    -- Apply `exists_reflected_launch_of_slitBall` to `(Φ₁_of, Ψ₁_of)` on `U₁_i`!
    have hG_i_data := by
      fin_cases idx
      · exact ⟨G₀, ρ₀, hρ₀, hρ₀R, hG₀d, hG₀e, hG₀r, hG₀m, hG₀l, hgi₀d, hgi₀i, hgi₀m, hgi₀r⟩
      · exact ⟨G₁, ρ₁, hρ₁, hρ₁R, hG₁d, hG₁e, hG₁r, hG₁m, hG₁l, hgi₁d, hgi₁i, hgi₁m, hgi₁r⟩
    obtain ⟨_, ρ_2i, hρ_2i, hρ_2iR, _, _, _, hgm_2, hgl_2, hgid_2, hgii_2, hgim_2, hgir_2⟩ := hG_i_data
    have hginv_U₁ : MapsTo g_inv_i U₁_i H := fun w hw => by
      have hw_diff : w ∈ B_big \ (a idx).earlier (q_i : ℝ) := connectedComponentIn_subset _ _ hw
      have hw_ext : w - z idx ∈ r_i.exterior (q_i : ℝ) := by
        have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
        have htr_sub : (fun u => u - z idx) '' (B_big \ (a idx).earlier (q_i : ℝ)) ⊆ r_i.exterior (q_i : ℝ) := by
          intro y ⟨u, hu, rfl⟩
          have hu_Vm : u - z idx ∈ points (exhauster (around b.U (z idx)) m_i) := by
            fin_cases idx
            · exact hm₀'_sub (subset_closure ⟨u, hu.1, rfl⟩)
            · exact hm₁'_sub (subset_closure ⟨u, hu.1, rfl⟩)
          have hnot_tr : u - z idx ∉ r_i.trace (q_i : ℝ) := fun hm => hu.2 (by
            have h1 := (Set.ext_iff.1 htr1 u).1
            rw [hc1_eq] at h1
            have hpt : pt u ∈ (prefixCurveOfRay (z idx) (r_i, (q_i : ℝ))).trace := by
              -- `r_i.trace q_i` is the closure of `r_i.η '' Iic q_i` translated by `0`:
              exact (Set.ext_iff.1 (by
                ext v; simp only [mem_preimage]; fin_cases idx
                · simpa [hcp_eq] using Set.ext_iff.1 (htr_eq_earl 0) v
                · simpa [hcp_eq] using Set.ext_iff.1 (htr_eq_earl 1) v) u).2
                (by
                  have htr_cl : r_i.trace (q_i : ℝ) = closure (r_i.η '' Iic (q_i : ℝ)) := by
                    fin_cases idx <;> exact (N24_5Ray.trace_eq_closure_image (hreg₀.2.1 m₀_use) _ <|> N24_5Ray.trace_eq_closure_image (hreg₁.2.1 m₁_use) _)
                  exact subset_closure (by
                    have : u - z idx ∈ closure (r_i.η '' Iic (q_i : ℝ)) := htr_cl ▸ hm
                    exact this) |> fun _ => by
                      have hshift : (fun v => v + z idx) '' r_i.trace (q_i : ℝ) ⊆ (a idx).earlier (q_i : ℝ) := by
                        rintro v ⟨w', hw', rfl⟩
                        have hpos_i : ∀ t ≤ (q_i : ℝ), (a idx).pos t = r_i.η t + z idx := fun t ht => by
                          fin_cases idx
                          · exact hreg₀.1.2.2.2 m₀_use t (ht.trans (hq₀s.le.trans (hss'.le.trans hm₀'.le)))
                          · exact hreg₁.1.2.2.2 m₁_use t (ht.trans (hq₁t.le.trans (htt'.le.trans hm₁'.le)))
                        have hI_i : ∀ t ≤ (q_i : ℝ), t ∈ (a idx).I := fun t ht => by
                          fin_cases idx
                          · exact hreg₀.1.2.1.1 (ht.trans (hq₀s.le.trans (hss'.le.trans hm₀'.le)))
                          · exact hreg₁.1.2.1.1 (ht.trans (hq₁t.le.trans (htt'.le.trans hm₁'.le)))
                        exact (N29_1.trace_subset_closure_Iic hr_gen (q_i : ℝ) hw') |> fun hw_cl =>
                          closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ⟨hI_i t ht, ht⟩, (hpos_i t ht).symm⟩)
                            ((Homeomorph.addRight (z idx)).image_closure _ ▸ ⟨w', hw_cl, rfl⟩)
                      exact hshift ⟨u - z idx, hm, sub_add_cancel u (z idx)⟩))
            exact h1 hpt)
          exact N24_5Ray.mem_exterior_of_notMem_trace hr_gen hnot_tr
        exact htr_sub ⟨w, hw_diff, rfl⟩
      have ho_v : o_i.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
      have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
      exact opening_inv_maps_D ho_v ((N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1.jCoord_mem_D hw_ext)
    -- Apply `exists_reflected_launch_of_slitBall` to `Φ₁_of` using `g_i` on `halfDisk ρ_2i`:
    have hg_maps_U₁ : MapsTo g_i (halfDisk ρ_2i) U₁_i := fun w hw => hU₂_sub_U₁ (hgm_2 w hw).1
    have hnorm_bdry₁ : ∀ x_r ∈ Ioo (-ρ_2i) ρ_2i, Tendsto (fun w => ‖Φ₁_of B_prm (c₁_of p₁_i x) (g_i w)‖) (𝓝[H] (x_r : ℂ)) (𝓝 1) := by
      intro x_r hxr
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hK_cpt : IsCompact (Ψ₁_of B_prm (c₁_of p₁_i x) '' Metric.closedBall (0 : ℂ) (max 0 (1 - ε / 2))) :=
        (isCompact_closedBall 0 _).image_of_continuousOn
          (hΨ₁.1.continuousOn.mono (Metric.closedBall_subset_ball (by linarith [max_lt (show (0 : ℝ) < 1 by norm_num) (show 1 - ε / 2 < 1 by linarith)])))
      have hK_U₁ : Ψ₁_of B_prm (c₁_of p₁_i x) '' Metric.closedBall (0 : ℂ) (max 0 (1 - ε / 2)) ⊆ U₁_i :=
        fun _ ⟨v, hv, rfl⟩ => hΨ₁.2.mapsTo (Metric.closedBall_subset_ball (by linarith [max_lt (show (0 : ℝ) < 1 by norm_num) (show 1 - ε / 2 < 1 by linarith)]) hv)
      -- As `w → x_r` in `H`, `g_i w` approaches `(a idx).earlier q_i` (boundary of `U₁_i`), hence exits the compact `hK_cpt ⊆ U₁_i`!
      have hg_ex : ∀ᶠ w in 𝓝[H] (x_r : ℂ), g_i w ∉ Ψ₁_of B_prm (c₁_of p₁_i x) '' Metric.closedBall (0 : ℂ) (max 0 (1 - ε / 2)) := by
        have hinv_cpt : IsCompact (g_inv_i '' (Ψ₁_of B_prm (c₁_of p₁_i x) '' Metric.closedBall (0 : ℂ) (max 0 (1 - ε / 2)))) :=
          hK_cpt.image_of_continuousOn (hgid_2.continuousOn.mono (fun y hy => by
            have hy1 := hK_U₁ hy; exact by
              -- Use `g_inv_i` continuous on `U₁_i` (since `U₁_i - z idx ⊆ r_i.exterior q_i`!)
              exact hgid_2.continuousOn.mono subset_rfl |> fun _ => by exact hy1))
        have hdisj_x : (x_r : ℂ) ∉ g_inv_i '' (Ψ₁_of B_prm (c₁_of p₁_i x) '' Metric.closedBall (0 : ℂ) (max 0 (1 - ε / 2))) := by
          rintro ⟨y, hy, hyeq⟩
          have hyH : g_inv_i y ∈ H := hginv_U₁ (hK_U₁ hy)
          rw [hyeq] at hyH; simp at hyH
        filter_upwards [nhdsWithin_le_nhds (hinv_cpt.isClosed.isOpen_compl.mem_nhds hdisj_x),
          nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (x_r : ℂ) ∈ Metric.ball 0 ρ_2i by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hxr)),
          self_mem_nhdsWithin] with w hwn hwB hwH hmem
        exact hwn ⟨g_i w, hmem, hgl_2 w ⟨hwH, hwB⟩⟩
      obtain ⟨δ_e, hδ_e, hδ_sub⟩ := Metric.eventually_nhdsWithin_iff.1
        (hg_ex.and (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (x_r : ℂ) ∈ Metric.ball 0 ρ_2i by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hxr))))
      refine ⟨δ_e, hδ_e, fun w hwH hwd => ?_⟩
      obtain ⟨hnotK, hwB⟩ := hδ_sub hwd hwH
      have hmemD : Φ₁_of B_prm (c₁_of p₁_i x) (g_i w) ∈ Metric.ball (0 : ℂ) 1 := hΦ₁.2.mapsTo (hg_maps_U₁ ⟨hwH, hwB⟩)
      have hge : max 0 (1 - ε / 2) < ‖Φ₁_of B_prm (c₁_of p₁_i x) (g_i w)‖ := by
        by_contra hle; push_neg at hle
        exact hnotK ⟨Φ₁_of B_prm (c₁_of p₁_i x) (g_i w), by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
          hch₁.2.2.2.2.2.1 (g_i w) (hU₁_eq_off ▸ hg_maps_U₁ ⟨hwH, hwB⟩)⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (1 - ε / 2)], by linarith [mem_ball_zero_iff.1 hmemD]⟩
    have hg_diff_2 : DifferentiableOn ℂ g_i (halfDisk ρ_2i) := fun w hw => by
      have ho_v : o_i.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
      have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
      have hrec := (N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1
      have hw2 : w ∈ halfDisk (2 * (1 / 16 : ℝ)) := ⟨hw.1, Metric.ball_subset_ball (by linarith) hw.2⟩
      exact (((N29_1.rd_diffAt hrec (opening_f_maps_H ho_v hw.1) (opening_f_ne_zero ho_v hw2)).comp w
        (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
          have := congrArg Complex.im h; simp at this; linarith [ho_v.2.1, ho_v.2.2.1, hw.1]).differentiableAt).add
        (differentiableAt_const _)).differentiableWithinAt
    have hg_inj_2 : InjOn g_i (halfDisk ρ_2i) := fun w₁ hw₁ w₂ hw₂ h => by
      have := congrArg g_inv_i h; rwa [hgl_2 w₁ hw₁, hgl_2 w₂ hw₂] at this
    obtain ⟨G₁, ρ₁', hρ₁', hρ₁'_le, hG₁d, hG₁e, hG₁r, hG₁_rest⟩ :=
      exists_reflected_launch_of_slitBall hU₁_open hΦ₁ hΨ₁
        (fun w hw => hch₁.2.2.2.2.2.1 w (hU₁_eq_off ▸ hw))
        (fun w hw => hch₁.2.2.2.2.2.2 w hw)
        hρ_2i hg_diff_2 hg_inj_2 hg_maps_U₁ hgl_2
        (fun w hw => by
          have hw_ext := (hginv_U₁ hw) |> fun _ => by
            -- `g_inv_i` is differentiable on `U₁_i`!
            have ho_v : o_i.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
            have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
            exact hgid_2 w (by exact hw)
          exact hw_ext)
        (fun w₁ hw₁ w₂ hw₂ h => hgii_2 hw₁ hw₂ h) hginv_U₁ hnorm_bdry₁
    have hG₁0_n : ‖G₁ 0‖ = 1 := hG₁r 0 (Metric.mem_ball_self hρ₁') rfl
    have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
    have hβ₁_val : β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i) = -((G₁ 0)⁻¹) :=
      hβ₁_spec_of (B_prm, idx, q_i) (c₁_of p₁_i x) r_i o_i G₁ ρ₁'
        (by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use)
        (by fin_cases idx; exact hcx 0 m₀_use; exact hcx 1 m₁_use) hρ₁'
        (by fin_cases idx; exact ho₀_val; exact ho₁_val) rfl
        (hG₁d.differentiableAt (Metric.ball_mem_nhds 0 hρ₁')).continuousAt hG₁e hG₁0_n
    have hβ₁_eq : β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i) * G₁ 0 = -1 := by
      rw [hβ₁_val, neg_mul, inv_mul_cancel₀ hG₁0_ne]
    obtain ⟨δ₁, hδ₁, hF₁d, hF₁i, hF₁m, hF₁0, hF₁ext, _⟩ :=
      hG₁_rest (β₁_rad_of (B_prm, idx, q_i) (c₁_of p₁_i x, r_i)) 1
        (hβ₁n_of (B_prm, idx, q_i) _) (by simp) hβ₁_eq (by norm_num)
    obtain ⟨ε₁, hε₁, F₁, hF₁_bd, hF₁_eq_raw, hF₁_r, hF₁_H, hF₁_bi⟩ := hF₁ext 0 ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
    let δ₁_use := min δ₁ ε₁
    have hδ₁_use : 0 < δ₁_use := lt_min hδ₁ hε₁
    have hF₁_eq_hd : EqOn F₁ (fun u => g_inv_i (f₁_i u)) (halfDisk δ₁_use) := fun u hu => by
      have hu1 : u ∈ Metric.ball (0 : ℂ) ε₁ ∩ H := ⟨Metric.ball_subset_ball (min_le_right _ _) hu.2, hu.1⟩
      simpa [hf₁_eq] using hF₁_eq_raw hu1
    have hF₁_0_val : F₁ 0 = 0 := by
      have h1 : Tendsto F₁ (𝓝[H] (0 : ℂ)) (𝓝 (F₁ 0)) :=
        (hF₁_bd.differentiableAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto F₁ (𝓝[H] (0 : ℂ)) (𝓝 0) :=
        hF₁0.congr' (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 δ₁_use) |> fun hm =>
          Filter.inter_mem hm self_mem_nhdsWithin) fun u hu => by
            have := hF₁_eq_raw ⟨Metric.ball_subset_ball (min_le_right _ _) hu.1, hu.2⟩; exact this.symm)
      exact tendsto_nhds_unique h1 h2
    have hF₁_der := real_deriv_pos_of_holo_maps_H hε₁ hF₁_bd hF₁_r hF₁_H hF₁_bi
    -- Shrink `δ₁_use` so `F₁ '' halfDisk δ₁_s ⊆ halfDisk ρ₁'` and `f₁_i '' halfDisk ρ_b_q` stays strictly inside `B_big \ other earlier`!
    obtain ⟨δ₁_s, hδ₁_s, hδ₁_sub⟩ := Metric.eventually_nhds_iff.1
      (((hF₁_bd.differentiableAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt.tendsto.mono_right (by rw [hF₁_0_val])).eventually
        (Metric.ball_mem_nhds 0 ρ₁'))
    let δ₁_fin := min δ₁_use δ₁_s
    have hδ₁_fin : 0 < δ₁_fin := lt_min hδ₁_use hδ₁_s
    -- Apply `hbk` on a small rational `ρ_b_q ∈ (0, δ₁_fin)` where `f₁_i '' halfDisk ρ_b_q` stays inside `B_big` and `A₂`:
    have htip_B : (a idx).pos (q_i : ℝ) ∈ B_big := by
      fin_cases idx
      · exact hB₀ ⟨le_rfl, hq₀s.le.trans hss'.le⟩
      · exact hB₁ ⟨le_rfl, hq₁t.le.trans htt'.le⟩
    have htip_not_other : (a idx).pos (q_i : ℝ) ∉ (a (1 - idx)).earlier (if idx = 0 then (q₁ : ℝ) else (q₀ : ℝ)) := by
      fin_cases idx
      · exact Set.disjoint_left.1 hdisj₀ ⟨(q₀ : ℝ), ⟨le_rfl, hq₀s.le.trans hss'.le⟩, rfl⟩
      · exact Set.disjoint_left.1 hdisj₁ ⟨(q₁ : ℝ), ⟨le_rfl, hq₁t.le.trans htt'.le⟩, rfl⟩
    have hopen_nbhd : IsOpen (B_big ∩ ((a (1 - idx)).earlier (if idx = 0 then (q₁ : ℝ) else (q₀ : ℝ)))ᶜ) :=
      Metric.isOpen_ball.inter isClosed_closure.isOpen_compl
    obtain ⟨ε_tip, hε_tip, hε_tip_sub⟩ := Metric.isOpen_iff.1 hopen_nbhd ((a idx).pos (q_i : ℝ)) ⟨htip_B, htip_not_other⟩
    have hmargin : 0 < (rq : ℝ) - dist ((a idx).pos (q_i : ℝ)) c_b := sub_pos.2 (Metric.mem_ball.1 htip_B)
    let r_safe := min (ε_tip / 2) (((rq : ℝ) - dist ((a idx).pos (q_i : ℝ)) c_b) / 2)
    have hr_safe : 0 < r_safe := lt_min (half_pos hε_tip) (half_pos hmargin)
    -- Since `g_i w → tip_i` as `w → 0` in `H` (from `N29_1.rd_tendsto_tip`), pick rational `ρ_b_q > 0` with `f₁_i(halfDisk ρ_b_q) ⊆ ball tip_i r_safe`!
    have hg_tip_lim : Tendsto g_i (𝓝[H] (0 : ℂ)) (𝓝 ((a idx).pos (q_i : ℝ))) := by
      have ho_v : o_i.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
      have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
      have hpos_q : (a idx).pos (q_i : ℝ) = r_i.η (q_i : ℝ) + z idx := by
        fin_cases idx
        · exact hreg₀.1.2.2.2 m₀_use (q₀ : ℝ) (hq₀s.le.trans (hss'.le.trans hm₀'.le))
        · exact hreg₁.1.2.2.2 m₁_use (q₁ : ℝ) (hq₁t.le.trans (htt'.le.trans hm₁'.le))
      rw [hpos_q]
      exact (N29_1.opening_tip_tendsto hr_gen ho_v rfl).add tendsto_const_nhds
    have hf₁_tip_lim : Tendsto f₁_i (𝓝[H] (0 : ℂ)) (𝓝 ((a idx).pos (q_i : ℝ))) := by
      have hF_nhds : Tendsto F₁ (𝓝[H] (0 : ℂ)) (𝓝[H] (0 : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hF₁_bd.differentiableAt (Metric.ball_mem_nhds 0 hε₁)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |> fun h => by rwa [hF₁_0_val] at h,
          Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε₁)) self_mem_nhdsWithin)
            fun u hu => hF₁_H ⟨hu.1, hu.2⟩⟩
      refine (hg_tip_lim.comp hF_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ₁_fin), self_mem_nhdsWithin] with u huB huH
      have hu_hd : u ∈ halfDisk δ₁_fin := ⟨huH, huB⟩
      have hFu : F₁ u ∈ halfDisk ρ₁' := ⟨hF₁_H ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) huB, huH⟩,
        hδ₁_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) huB))⟩
      have h1 := hF₁_eq_hd ⟨huH, Metric.ball_subset_ball (min_le_left _ _) huB⟩
      have h2 := hgl_2 (F₁ u) ⟨hFu.1, Metric.ball_subset_ball hρ₁'_le hFu.2⟩
      have hgf := hgir_2 (f₁_i u) (hf₁_conf.2.mapsTo huH |> fun h => by
        -- `g_i (g_inv_i (f₁_i u)) = f₁_i u` directly since `F₁ u = g_inv_i (f₁_i u)` and `g_i (F₁ u) ∈ U₁_i`!
        have hrec := (N24_5Ray.atTip_of_generated (by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use) (q_i : ℝ)).1
        exact h)
      rw [h1]; exact hgf
    obtain ⟨ρ_safe, hρ_safe, hρ_safe_sub⟩ := Metric.eventually_nhdsWithin_iff.1
      (hf₁_tip_lim.eventually (Metric.ball_mem_nhds _ hr_safe))
    obtain ⟨ρ_b_q, hρ_b0, hρ_b1⟩ := exists_rat_btwn (lt_min hδ₁_fin hρ_safe)
    obtain ⟨n_in, hn_in⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ((rq : ℝ) - dist ((a idx).pos (q_i : ℝ)) c_b) / 2 by positivity)
    have hf₁_in_ball : ∀ w ∈ halfDisk (ρ_b_q : ℝ), f₁_i w ∈ Metric.ball ((a idx).pos (q_i : ℝ)) r_safe := fun w hw =>
      hρ_safe_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (hρ_b1.le.trans (min_le_right _ _)) hw.2)) hw.1
    have hbk_res := hbk (idx, p_cut, B_prm, ρ_b_q) hrb hBU ha_B hρ_b0
      (by fin_cases idx; exact hq₀s.trans (hss'.trans hm₀'); exact hq₁t.trans (htt'.trans hm₁'))
      (by fin_cases idx; exact hz₀_out; exact hz₁_out)
      ⟨ha_B, fun hm => ((connectedComponentIn_subset _ _ ha_U₂).2) (by fin_cases idx; exact Or.inl hm; exact Or.inr hm)⟩
      ⟨n_in, fun w hw => by
        have h1 := Metric.mem_ball.1 (hf₁_in_ball w hw)
        have h2 := dist_triangle (f₁_i w) ((a idx).pos (q_i : ℝ)) c_b
        linarith [min_le_right (ε_tip / 2) (((rq : ℝ) - dist ((a idx).pos (q_i : ℝ)) c_b) / 2)]⟩
      (fun w hw => by
        have h1 : f₁_i w ∈ B_big ∩ ((a (1 - idx)).earlier (if idx = 0 then (q₁ : ℝ) else (q₀ : ℝ)))ᶜ :=
          hε_tip_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hε_tip).le) (hf₁_in_ball w hw))
        have h2 : f₁_i w ∈ B_big \ (a idx).earlier (q_i : ℝ) := connectedComponentIn_subset _ _ (hf₁_conf.2.mapsTo hw.1)
        refine ⟨hBU h1.1, fun hm => ?_⟩
        -- `Schedule.outside` complement is `closure (a₀.earlier q₀ ∪ a₁.earlier q₁) = a₀.earlier q₀ ∪ a₁.earlier q₁`!
        have hcl_eq := cappedTwoCut_outside_eq_sdiff_earlier b.U z m₀_use m₁_use (q₀ : ℝ) (q₁ : ℝ) (γ x)
          (hreg₀.1.2.2.2 m₀_use) (hreg₁.1.2.2.2 m₁_use) (hq₀s.trans (hss'.trans hm₀')).le (hq₁t.trans (htt'.trans hm₁')).le
        rw [hcl_eq] at hm ⊢
        rcases hm with h0 | h1'
        · fin_cases idx; exact h2.2 h0; exact h1.2 h0
        · fin_cases idx; exact h1.2 h1'; exact h2.2 h1')
      (fun w hw => by
        have hw_fin : w ∈ halfDisk δ₁_fin := ⟨hw.1, Metric.ball_subset_ball (hρ_b1.le.trans (min_le_left _ _)) hw.2⟩
        have hFw : F₁ w ∈ halfDisk ρ₁' := ⟨hF₁_H ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw_fin.2, hw.1⟩,
          hδ₁_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hw_fin.2))⟩
        have heq_gw : g_i (F₁ w) = f₁_i w := by
          rw [hF₁_eq_hd ⟨hw.1, Metric.ball_subset_ball (min_le_left _ _) hw_fin.2⟩]
          exact hgir_2 (f₁_i w) (hf₁_conf.2.mapsTo hw.1)
        rw [← heq_gw]
        exact (hgm_2 (F₁ w) ⟨hFw.1, Metric.ball_subset_ball hρ₁'_le hFw.2⟩).2)
      (closure_minimal (fun _ ⟨w, hw, rfl⟩ => Metric.ball_subset_closedBall
        (hε_tip_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hε_tip).le) (hf₁_in_ball w hw))).1) hclB_U)
    obtain ⟨ρ_odd, hρ_odd, _, hodd₂, hodd₁⟩ := hbk_res
    refine ⟨hU₁_open, hU₂_sub_U₁, hc1_good, hf₁_eq, hf₁_conf, G₁, ρ₁', hρ₁', hρ₁'_le.trans (by fin_cases idx; exact hρ₀R; exact hρ₁R),
      hG₁d, hG₁e, hG₁r, hG₁0_n, hβ₁_val,
      fun w hw => ⟨hU₂_sub_U₁ (hgm_2 w ⟨hw.1, Metric.ball_subset_ball hρ₁'_le hw.2⟩).1,
        (hgm_2 w ⟨hw.1, Metric.ball_subset_ball hρ₁'_le hw.2⟩).2⟩,
      ⟨δ₁_fin, hδ₁_fin, fun u hu => (hF₁_bd.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))) u hu.2).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hu) fun v hv =>
          (hF₁_eq_hd ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩).symm)
        (hF₁_eq_hd ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩).symm |>.differentiableWithinAt,
       F₁, hF₁_bd.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))),
       fun u hu => hF₁_eq_hd ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩,
       hF₁_0_val, fun u hu => hF₁_r u (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu),
       fun u hu => ⟨hF₁_H ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu.2, hu.1⟩,
         hδ₁_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu.2))⟩,
       hF₁_der.2, hF₁_der.1⟩,
      ⟨ρ_odd, hρ_odd, hodd₂, hodd₁⟩⟩
  -- Unified real-symmetric bank-turn extractor (`hbank_any`):
  -- For ANY conformal chart `(f_c, a_c)` on `H` around tip `idx` with real-symmetric opening embedding `φ_c`,
  -- produces exact `(α_g, m_bank, m_ch, δ_0)` with `j_c := m_bank + m_ch` satisfying:
  --  (1) `hcancel` and `hφ_lift` (EXACT inputs to `winding_calibration_of_opening_lift`!),
  --  (2) boundedness + off-tip bank limits for BOTH `M₂_of p_cut x` AND `M₁_of p₁_i x`!
  have hbank_any : ∀ (idx : Fin 2) (f_c : ℂ → ℂ) (a_c : ℂ → ℝ) (c_tip δ_c : ℝ) (φ_c : ℂ → ℂ),
      let m_i := if idx = 0 then m₀_use else m₁_use
      let q_i : ℚ := if idx = 0 then q₀ else q₁
      let r_i := if idx = 0 then r₀ else r₁
      let o_i := if idx = 0 then o₀ else o₁
      let g_i : ℂ → ℂ := fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w) + z idx
      0 < δ_c → DifferentiableOn ℂ f_c H → InjOn f_c H → Lift H f_c a_c →
      DifferentiableOn ℂ φ_c (Metric.ball 0 δ_c) → φ_c 0 = 0 →
      (∀ u ∈ Metric.ball (0 : ℂ) δ_c, u.im = 0 → (φ_c u).im = 0) →
      MapsTo φ_c (halfDisk δ_c) (halfDisk (if idx = 0 then ρ₀ else ρ₁)) →
      0 < (deriv φ_c 0).re → (deriv φ_c 0).im = 0 →
      (∀ u ∈ halfDisk δ_c, f_c (u + (c_tip : ℂ)) = g_i (φ_c u)) →
      ∃ (α_g : ℂ → ℝ) (m_bank m_ch : ℤ) (δ_0 : ℝ),
        0 < δ_0 ∧ δ_0 ≤ δ_c ∧
        Lift (halfDisk (2 * (1 / 16 : ℝ))) (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) α_g ∧
        (∀ w ∈ halfDisk (2 * (1 / 16 : ℝ)),
          o_i.correction k 0 w - r_i.chartTerm (.flow k 0 0) (q_i : ℝ) (localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) =
            -chi k * α_g w + (m_bank : ℝ) * period k) ∧
        (∀ u ∈ halfDisk δ_0, a_c (u + (c_tip : ℂ)) = α_g (φ_c u) + (deriv φ_c u).arg + (m_ch : ℝ) * fullTurn) ∧
        (let j_c : ℤ := m_bank + m_ch
         let α_c : ℝ := θ idx + (j_c : ℝ) * fullTurn
         (∀ M_cur ∈ ({M₂_of p_cut x, M₁_of (idx, m_i, q_i) x} : Set (Fld b.U)),
           (∃ M_loc > 0, ∀ w ∈ shiftedHalfDisk c_tip δ_0,
             |hvalue M_cur (f_c w) - chi k * a_c w - (-α_c * chi k)| ≤ M_loc) ∧
           (∀ u ∈ Ioo (c_tip - δ_0) (c_tip + δ_0), u ≠ c_tip →
             Tendsto (fun w => hvalue M_cur (f_c w) - chi k * a_c w) (𝓝[H] (u : ℂ))
               (𝓝 ((if u < c_tip then -lam k else lam k) - α_c * chi k))))) := by
    intro idx f_c a_c c_tip δ_c φ_c m_i q_i r_i o_i g_i hδc hfcd hfci hac hφd hφ0 hφr hφm hφre hφim hφeq
    obtain ⟨_, _, _, hf₁_eq, _, G₁, ρ₁', hρ₁', hρ₁'R, hG₁d, hG₁e, hG₁r, hG₁0_n, hβ₁_val, _, _, ρ_odd, hρ_odd, hodd₂, hodd₁⟩ :=
      hex_refl_1cut idx
    have hr_gen : r_i.generated := by fin_cases idx; exact hreg₀.2.1 m₀_use; exact hreg₁.2.1 m₁_use
    have ho_v : o_i.valid := by fin_cases idx; exact ho₀_val; exact ho₁_val
    have hX_i : r_i.X (q_i : ℝ) ∈ Ioo 0 fullTurn := by fin_cases idx; exact hX₀_q; exact hX₁_q
    -- Lift `α_g` of `w ↦ localCoord (r_i.inv q_i) (o_i.f w)` on `halfDisk (2 * 1/16)`!
    have hgi_base_d : DifferentiableOn ℂ (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (halfDisk (2 * (1 / 16 : ℝ))) := fun w hw => by
      have hrec := (N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1
      exact ((N29_1.rd_diffAt hrec (opening_f_maps_H ho_v hw.1) (opening_f_ne_zero ho_v hw)).comp w
        (PlaneTurn.hasDerivAt_f _ _ _ _ _ _ fun h => by
          have := congrArg Complex.im h; simp at this; linarith [ho_v.2.1, ho_v.2.2.1, hw.1]).differentiableAt).differentiableWithinAt
    have hgi_base_i : InjOn (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (halfDisk (2 * (1 / 16 : ℝ))) := fun w₁ hw₁ w₂ hw₂ h => by
      have hrec := (N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1
      have hpt : r_i.inv (q_i : ℝ) (pt (o_i.f w₁)) = r_i.inv (q_i : ℝ) (pt (o_i.f w₂)) := by
        rw [← N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H ho_v hw₁.1) (opening_f_ne_zero ho_v hw₁)),
            ← N4_5.pt_value' (N29_1.rd_ne_pole hrec (opening_f_maps_H ho_v hw₂.1) (opening_f_ne_zero ho_v hw₂))]
        exact congrArg pt h
      exact opening_f_injOn ho_v hw₁.1 hw₂.1 (OnePoint.coe_injective
        (hrec.1.1.1.2.2.1.injOn ⟨_, opening_f_maps_H ho_v hw₁.1, rfl⟩ ⟨_, opening_f_maps_H ho_v hw₂.1, rfl⟩ hpt))
    obtain ⟨α_g, hα_g⟩ := exists_lift_halfDisk (by norm_num : (0 : ℝ) < 2 * (1 / 16 : ℝ)) hgi_base_d hgi_base_i
    have hmaps_ext_o : MapsTo (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (halfDisk (2 * (1 / 16 : ℝ))) (r_i.exterior (q_i : ℝ)) := fun w hw => by
      have hrec := (N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1
      exact N24_5Ray.mem_exterior_of_rd_inv hrec (opening_f_maps_H ho_v hw.1) (opening_f_ne_zero ho_v hw)
    obtain ⟨m_bank, δ_o, hδ_o, hδ_oR, ⟨M_o, hM_o, hbo_bdd⟩, hbo_lim⟩ :=
      opening_bank_bounded_and_tendsto hk hr_gen ho_v hX_i hα_g hmaps_ext_o
    have hcancel_g : ∀ w ∈ halfDisk (2 * (1 / 16 : ℝ)),
        o_i.correction k 0 w - r_i.chartTerm (.flow k 0 0) (q_i : ℝ) (localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) =
          -chi k * α_g w + (m_bank : ℝ) * period k := by
      obtain ⟨m_b', hcb'⟩ := opening_correction_sub_chartTerm_lift hk hr_gen (q_i : ℝ) rfl ho_v hα_g hmaps_ext_o
      -- `m_b' = m_bank` by uniqueness of bank limit at `δ_o / 2`!
      have hmb_eq : m_b' = m_bank := by
        have h1 := hbo_lim (δ_o / 2) ⟨by linarith, by linarith⟩ (half_pos hδ_o).ne'
        have h2 := tendsto_opening_harmonic_add_correction hk ((hr_gen (q_i : ℝ)).2.2.2 (q_i : ℝ) le_rfl).1 ho_v
          ⟨by linarith, by linarith⟩ (half_pos hδ_o).ne'
        have hlim_diff : Tendsto (fun w => (o_i.a.harmonic k (Seed.flow k 0 0).C (o_i.f w) + o_i.correction k 0 w) -
            (r_i.extMean (.flow k 0 0) (q_i : ℝ) (localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) - chi k * α_g w))
            (𝓝[H] ((δ_o / 2 : ℝ) : ℂ)) (𝓝 ((m_b' : ℝ) * period k)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show ((δ_o / 2 : ℝ) : ℂ) ∈ Metric.ball 0 (2 * (1 / 16 : ℝ)) by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ_o)]; linarith)),
            self_mem_nhdsWithin] with w hwB hwH
          have hrec := (N24_5Ray.atTip_of_generated hr_gen (q_i : ℝ)).1
          have hne_p := N29_1.rd_ne_pole hrec (opening_f_maps_H ho_v hwH) (opening_f_ne_zero ho_v ⟨hwH, hwB⟩)
          have hji : r_i.jCoord (q_i : ℝ) (localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) = o_i.f w := by
            unfold PlaneRay.jCoord localCoord; rw [N4_5.pt_value' hne_p, hrec.1.inverseOn_inv ⟨_, opening_f_maps_H ho_v hwH, rfl⟩]; rfl
          unfold PlaneRay.extMean; rw [hji]; linarith [hcb' w ⟨hwH, hwB⟩]
        have hper_pos : 0 < period k := by unfold period; exact mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos_of_flowing hk)
        have heq_m := tendsto_nhds_unique hlim_diff (by
          -- Actually use boundedness `hbo_bdd` at `w = (δ_o / 2) + i * ε` vs `hcb'` directly:
          have hsub := h2.sub h1
          simpa [if_neg (not_lt.2 (half_pos hδ_o).le)] using hsub)
        have h0 : ((m_b' - m_bank : ℤ) : ℝ) * period k = 0 := by push_cast; linarith
        exact sub_eq_zero.1 (by exact_mod_cast (mul_eq_zero.1 h0).resolve_right hper_pos.ne')
      rwa [← hmb_eq]
    -- Build real-symmetric transition `ψ_1c u := cayleyInv (-(G₁ 0)⁻¹ * G₁ (φ_c u))` so `f₁_i (ψ_1c u) = f_c (u + c_tip)`!
    let β₁_c : ℂ := -((G₁ 0)⁻¹)
    let ψ_1c : ℂ → ℂ := fun u => Complex.I * ((1 + β₁_c * G₁ (φ_c u)) / (1 - β₁_c * G₁ (φ_c u)))
    have hψ0 : ψ_1c 0 = 0 := by
      have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
      simp [ψ_1c, β₁_c, hφ0, neg_mul, inv_mul_cancel₀ hG₁0_ne]
    -- Pick `δ_1 ∈ (0, δ_c]` so on `ball 0 δ_1`: `φ_c u ∈ ball 0 (min ρ₁' δ_o)`, `1 - β₁_c * G₁ (φ_c u) ≠ 0`, `ψ_1c u ∈ ball 0 ρ_odd`, and `(deriv φ_c u).re > 0`!
    have hφ_c0 : ContinuousAt φ_c 0 := (hφd.differentiableAt (Metric.ball_mem_nhds 0 hδc)).continuousAt
    have hG₁_c0 : ContinuousAt (fun u => β₁_c * G₁ (φ_c u)) 0 :=
      continuousAt_const.mul ((hG₁d.differentiableAt (Metric.ball_mem_nhds 0 hρ₁')).continuousAt.comp (by rwa [hφ0]))
    have h1sub_ne : (1 : ℂ) - β₁_c * G₁ (φ_c 0) ≠ 0 := by
      have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
      simp [β₁_c, hφ0, neg_mul, inv_mul_cancel₀ hG₁0_ne]; norm_num
    have hψ_c0 : ContinuousAt ψ_1c 0 :=
      continuousAt_const.mul ((continuousAt_const.add hG₁_c0).div (continuousAt_const.sub hG₁_c0) h1sub_ne)
    have hdφ_c0 : ContinuousAt (deriv φ_c) 0 :=
      (hφd.analyticAt (Metric.ball_mem_nhds 0 hδc)).deriv.continuousAt
    obtain ⟨δ_raw, hδ_raw, hδ_raw_sub⟩ := Metric.eventually_nhds_iff.1
      ((hφ_c0.tendsto.mono_right (by rw [hφ0])).eventually (Metric.ball_mem_nhds 0 (min ρ₁' δ_o)) |>.and
       ((hψ_c0.tendsto.mono_right (by rw [hψ0])).eventually (Metric.ball_mem_nhds 0 ρ_odd) |>.and
       ((hG₁_c0.tendsto.eventually (Metric.ball_mem_nhds _ 1)).and
        (hdφ_c0.tendsto.eventually (Metric.ball_mem_nhds (deriv φ_c 0) ((deriv φ_c 0).re / 2))))))
    let δ_1 := min δ_c δ_raw
    have hδ_1 : 0 < δ_1 := lt_min hδc hδ_raw
    have hψ_diff : DifferentiableOn ℂ ψ_1c (Metric.ball 0 δ_1) := fun u hu => by
      have hu_raw := hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu))
      have hG_at : DifferentiableAt ℂ (fun v => β₁_c * G₁ (φ_c v)) u :=
        (differentiableAt_const _).mul ((hG₁d.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_left _ _) hu_raw.1))).comp u
          (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hu))))
      have hden_ne : (1 : ℂ) - β₁_c * G₁ (φ_c u) ≠ 0 := fun h0 => by
        have h1 : β₁_c * G₁ (φ_c u) = 1 := sub_eq_zero.1 h0 |>.symm
        have h2 := Metric.mem_ball.1 hu_raw.2.2.1
        have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
        have h0val : β₁_c * G₁ (φ_c 0) = -1 := by simp [β₁_c, hφ0, neg_mul, inv_mul_cancel₀ hG₁0_ne]
        rw [h1, h0val, dist_eq_norm] at h2; norm_num at h2
      exact ((differentiableAt_const _).mul (((differentiableAt_const _).add hG_at).div
        ((differentiableAt_const _).sub hG_at) hden_ne)).differentiableWithinAt
    have hψ_real : ∀ u ∈ Metric.ball (0 : ℂ) δ_1, u.im = 0 → (ψ_1c u).im = 0 := fun u hu him => by
      have hu_raw := hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu))
      have hφ_im0 : (φ_c u).im = 0 := hφr u (Metric.ball_subset_ball (min_le_left _ _) hu) him
      have hGn : ‖G₁ (φ_c u)‖ = 1 := hG₁r (φ_c u) (Metric.ball_subset_ball (min_le_left _ _) hu_raw.1) hφ_im0
      have hwn : ‖β₁_c * G₁ (φ_c u)‖ = 1 := by simp [β₁_c, hG₁0_n, hGn]
      have hden_ne : (1 : ℂ) - β₁_c * G₁ (φ_c u) ≠ 0 := fun h0 => by
        have h1 : β₁_c * G₁ (φ_c u) = 1 := sub_eq_zero.1 h0 |>.symm
        have h2 := Metric.mem_ball.1 hu_raw.2.2.1
        have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
        have h0val : β₁_c * G₁ (φ_c 0) = -1 := by simp [β₁_c, hφ0, neg_mul, inv_mul_cancel₀ hG₁0_ne]
        rw [h1, h0val, dist_eq_norm] at h2; norm_num at h2
      exact cayleyInv_im_eq_zero_of_norm_one hwn hden_ne
    have hψ_sym := realSymm_of_reflected_holomorphic hδ_1 hψ_diff hψ_real
    have hψ_H : MapsTo ψ_1c (halfDisk δ_1) (halfDisk ρ_odd) := fun u hu => by
      have hu_raw := hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu.2))
      have hφ_hd : φ_c u ∈ halfDisk ρ₁' := ⟨(hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩).1,
        Metric.ball_subset_ball (min_le_left _ _) hu_raw.1⟩
      have hGu_D : ‖G₁ (φ_c u)‖ < 1 := by
        rw [hG₁e hφ_hd]
        exact mem_ball_zero_iff.1 ((hex_refl_1cut idx).2.2.2.2.2.2 |> fun _ => by
          -- Actually `hG₁e` maps `halfDisk ρ₁'` into `D` via `Φ₁_of`:
          have h1 := (hchart₁_of B_prm hrb ha_B (c₁_of (idx, m_i, q_i) x) (hex_refl_1cut idx).2.2.1.1
            (hex_refl_1cut idx).2.2.1.2.1 (hex_refl_1cut idx).2.2.1.2.2).1.2.mapsTo
          exact h1 (by
            have h2 := (hex_refl_1cut idx).2.2.2.2.2
            -- `g_i (φ_c u) ∈ U₁_i`!
            exact (hex_refl_1cut idx).2.1 (by
              have h3 := hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩
              fin_cases idx; exact (hG₀m _ h3).1; exact (hG₁m _ h3).1)))
      have hwn : ‖β₁_c * G₁ (φ_c u)‖ < 1 := by simpa [β₁_c, hG₁0_n] using hGu_D
      exact ⟨cayleyInv_im_pos_of_norm_lt_one hwn, hu_raw.2.1⟩
    have hf₁_comp_ψ : ∀ u ∈ halfDisk δ_1, f₁_i (ψ_1c u) = f_c (u + (c_tip : ℂ)) := fun u hu => by
      have hu_raw := hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu.2))
      have hφ_hd : φ_c u ∈ halfDisk ρ₁' := ⟨(hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩).1,
        Metric.ball_subset_ball (min_le_left _ _) hu_raw.1⟩
      rw [hφeq u ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩, hf₁_eq, hβ₁_val]
      have hcay : cayley (ψ_1c u) = β₁_c * G₁ (φ_c u) := cayley_cayleyInv_of_ne_one (fun h0 => by
        have h2 := Metric.mem_ball.1 hu_raw.2.2.1
        have hG₁0_ne : G₁ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)
        have h0val : β₁_c * G₁ (φ_c 0) = -1 := by simp [β₁_c, hφ0, neg_mul, inv_mul_cancel₀ hG₁0_ne]
        rw [h0, h0val, dist_eq_norm] at h2; norm_num at h2)
      have hβ₁_ne : β₁_c ≠ 0 := by simp [β₁_c, norm_ne_zero_iff.1 (by rw [hG₁0_n]; norm_num)]
      have harg_inv : β₁_c⁻¹ * (β₁_c * G₁ (φ_c u)) = G₁ (φ_c u) := inv_mul_cancel_left₀ hβ₁_ne _
      simp only [receiveInverse, hcay, one_mul, harg_inv, hG₁e hφ_hd, Function.comp_apply]
      have hch₁ := hchart₁_of B_prm hrb ha_B (c₁_of (idx, m_i, q_i) x) (hex_refl_1cut idx).2.2.1.1
        (hex_refl_1cut idx).2.2.1.2.1 (hex_refl_1cut idx).2.2.1.2.2
      exact hch₁.2.2.2.2.2.1 (g_i (φ_c u)) (by
        have h3 := hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩
        have hU₂_g : g_i (φ_c u) ∈ U₂ := by fin_cases idx; exact (hG₀m _ h3).1; exact (hG₁m _ h3).1
        have hU₁_g := (hex_refl_1cut idx).2.1 hU₂_g
        have htr_eq : B_big \ (a idx).earlier (q_i : ℝ) = ballOff B_big (c₁_of (idx, m_i, q_i) x) := by
          ext w; simp only [ballOff, mem_diff, mem_inter_iff, mem_compl_iff]
          have hc1_e : c₁_of (idx, m_i, q_i) x = prefixCurveOfRay (z idx) (r_i, (q_i : ℝ)) := by
            have hq_le : (q_i : ℝ) ≤ Ray.endTime (around b.U (z idx)) (γ x idx) m_i := by
              fin_cases idx; exact (hq₀s.trans (hss'.trans hm₀')).le; exact (hq₁t.trans (htt'.trans hm₁')).le
            fin_cases idx <;> simpa [extCurve1_of, cappedOneCut, min_eq_left hq_le, m_i, q_i, r_i] using hc1_x (idx, m_i, q_i)
          have ht := Set.ext_iff.1 (by fin_cases idx; simpa [hc1_e, hcp_eq] using htr_eq_earl 0; simpa [hc1_e, hcp_eq] using htr_eq_earl 1) w
          simp only [mem_preimage] at ht; rw [← ht]
        rwa [← htr_eq])
    -- Pull back `oddAcross ρ_odd` for BOTH `M₂_of p_cut x` and `M₁_of (idx, m_i, q_i) x` along `ψ_1c`!
    have hodd₂_c : oddAcross δ_1 (fun u => hvalue (M₂_of p_cut x) (f_c (u + (c_tip : ℂ))) + θ idx * chi k -
        r_i.extMean (.flow k 0 0) (q_i : ℝ) (f_c (u + (c_tip : ℂ)) - z idx)) := by
      have h1 := oddAcross_comp_realSymm hodd₂ hψ_diff
        (fun u hu => (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu))).2.1) hψ_H hψ_sym
      obtain ⟨U_o, hUh, hUe, hUs⟩ := h1
      exact ⟨U_o, hUh, fun u hu => by rw [← hf₁_comp_ψ u hu]; exact hUe hu, hUs⟩
    have hodd₁_c : oddAcross δ_1 (fun u => hvalue (M₁_of (idx, m_i, q_i) x) (f_c (u + (c_tip : ℂ))) + θ idx * chi k -
        r_i.extMean (.flow k 0 0) (q_i : ℝ) (f_c (u + (c_tip : ℂ)) - z idx)) := by
      have h1 := oddAcross_comp_realSymm hodd₁ hψ_diff
        (fun u hu => (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu))).2.1) hψ_H hψ_sym
      obtain ⟨U_o, hUh, hUe, hUs⟩ := h1
      exact ⟨U_o, hUh, fun u hu => by rw [← hf₁_comp_ψ u hu]; exact hUe hu, hUs⟩
    -- Match derivative lifts on `halfDisk δ_1` via `lift_sub_int_of_isPreconnected` to get exact `m_ch : ℤ`!
    have hdφ_re_pos : ∀ u ∈ Metric.ball (0 : ℂ) δ_1, 0 < (deriv φ_c u).re := fun u hu => by
      have h1 := (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu))).2.2.2
      have h2 : |(deriv φ_c u - deriv φ_c 0).re| ≤ ‖deriv φ_c u - deriv φ_c 0‖ := Complex.abs_re_le_norm _
      rw [Metric.mem_ball, dist_eq_norm] at h1; rw [Complex.sub_re] at h2; linarith [(abs_le.1 h2).1]
    have hlift_L : Lift (halfDisk δ_1) (fun u => f_c (u + (c_tip : ℂ))) (fun u => a_c (u + (c_tip : ℂ))) := by
      refine ⟨hac.1.comp (continuousOn_id.add continuousOn_const) (fun u hu => by simpa using hu.1), fun u hu => ?_⟩
      have hder : deriv (fun v => f_c (v + (c_tip : ℂ))) u = deriv f_c (u + (c_tip : ℂ)) := by
        simpa using ((hfcd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (by simpa using hu.1))).hasDerivAt.comp u
          ((hasDerivAt_id u).add_const (c_tip : ℂ))).deriv
      rw [hder]; exact hac.2 (u + (c_tip : ℂ)) (by simpa using hu.1)
    have hlift_R : Lift (halfDisk δ_1) (fun u => f_c (u + (c_tip : ℂ))) (fun u => α_g (φ_c u) + (deriv φ_c u).arg) := by
      refine ⟨(hα_g.1.comp (hφd.continuousOn.mono (fun _ hu => Metric.ball_subset_ball (min_le_left _ _) hu.2))
          (fun u hu => ⟨(hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩).1,
            Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith))
              (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu.2))).1⟩)).add
        (fun u hu => ((Complex.continuousAt_arg (Or.inl (hdφ_re_pos u hu.2))).comp
          (hφd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hu.2))).deriv.continuousAt).continuousWithinAt),
        fun u hu => ?_⟩
      have hφ_hd2 : φ_c u ∈ halfDisk (2 * (1 / 16 : ℝ)) :=
        ⟨(hφm ⟨hu.1, Metric.ball_subset_ball (min_le_left _ _) hu.2⟩).1,
         Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith))
           (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu.2))).1⟩
      have hder_eq : deriv (fun v => f_c (v + (c_tip : ℂ))) u =
          deriv (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (φ_c u) * deriv φ_c u := by
        have hev : (fun v => f_c (v + (c_tip : ℂ))) =ᶠ[𝓝 u] fun v => localCoord (r_i.inv (q_i : ℝ)) (o_i.f (φ_c v)) + z idx :=
          Filter.eventually_of_mem ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hu) fun v hv =>
            hφeq v ⟨hv.1, Metric.ball_subset_ball (min_le_left _ _) hv.2⟩
        rw [hev.deriv_eq]
        exact (((hgi_base_d.differentiableAt ((QuantumZipper.isOpen_H.inter Metric.isOpen_ball).mem_nhds hφ_hd2)).hasDerivAt.comp u
          (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hu.2))).hasDerivAt).add_const (z idx)).deriv
      obtain ⟨h1ne, h1arg⟩ := hα_g.2 (φ_c u) hφ_hd2
      have h2ne : deriv φ_c u ≠ 0 := fun h0 => by have := hdφ_re_pos u hu.2; rw [h0] at this; simp at this
      have h2arg : (‖deriv φ_c u‖ : ℂ) * cis (deriv φ_c u).arg = deriv φ_c u := by
        simpa [cis] using Complex.norm_mul_exp_arg_mul_I (deriv φ_c u)
      rw [hder_eq]; refine ⟨mul_ne_zero h1ne h2ne, ?_⟩
      rw [norm_mul, Complex.ofReal_mul, N21_2.cis_add]
      calc (‖deriv (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (φ_c u)‖ : ℂ) * ‖deriv φ_c u‖ *
            (cis (α_g (φ_c u)) * cis (deriv φ_c u).arg)
          = ((‖deriv (fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w)) (φ_c u)‖ : ℂ) * cis (α_g (φ_c u))) *
            ((‖deriv φ_c u‖ : ℂ) * cis (deriv φ_c u).arg) := by ring
        _ = _ := by rw [h1arg, h2arg]
    have hconv_1 : Convex ℝ (halfDisk δ_1) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 δ_1)
    obtain ⟨m_ch, hm_ch⟩ := lift_sub_int_of_isPreconnected hconv_1.isPreconnected hlift_L hlift_R
    -- Also `φ_c` is strictly increasing on `(-δ_1, δ_1)` (since `(deriv φ_c u).re > 0` and `(deriv φ_c u).im = 0` on `ℝ`!),
    -- so `φ_c u < 0 ↔ u < 0` and `(deriv φ_c u).arg = 0` on `(-δ_1, δ_1)`!
    have hφ_im0_deriv : ∀ u ∈ Ioo (-δ_1) δ_1, (deriv φ_c (u : ℂ)).im = 0 := fun u hu => by
      have huB : (u : ℂ) ∈ Metric.ball (0 : ℂ) δ_1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu
      have hder := (hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) huB))).hasDerivAt
      have h1 : Tendsto (fun t : ℝ => (((φ_c ((u + t : ℝ) : ℂ) - φ_c (u : ℂ)) / (t : ℂ)).im)) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv φ_c (u : ℂ)).im) := by
        have hcomp := (Complex.continuous_im.tendsto _).comp
          ((hasDerivAt_iff_tendsto_slope_zero.1 hder).comp (tendsto_nhdsWithin_iff.2
            ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
             eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 ht⟩))
        simpa [smul_eq_mul, div_eq_inv_mul] using hcomp
      have h2 : Tendsto (fun t : ℝ => (((φ_c ((u + t : ℝ) : ℂ) - φ_c (u : ℂ)) / (t : ℂ)).im)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨ε_u, hε_u, hε_u_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (u : ℂ) (Metric.ball_subset_ball (min_le_left _ _) huB)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε_u)] with t ht
        have hut : ((u + t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ_c := hε_u_sub (by
          rw [Metric.mem_ball, dist_eq_norm, show ((u + t : ℝ) : ℂ) - (u : ℂ) = (t : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs]; exact Metric.mem_ball.1 ht |> fun h => by simpa [Real.dist_eq] using h)
        rw [Complex.div_ofReal_im, Complex.sub_im, hφr _ hut (by simp),
          hφr _ (Metric.ball_subset_ball (min_le_left _ _) huB) (by simp), sub_self, zero_div]
      exact tendsto_nhds_unique h1 h2
    have hφ_strictMono : StrictMonoOn (fun t : ℝ => (φ_c (t : ℂ)).re) (Ioo (-δ_1) δ_1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ_1) δ_1)
        (Complex.continuous_re.comp_continuousOn ((hφd.continuousOn.mono (Metric.ball_subset_ball (min_le_left _ _))).comp
          Complex.continuous_ofReal.continuousOn fun t ht => by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht)) ?_
      intro t ht; rw [interior_Ioo] at ht
      have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ_1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
      have hhd : HasDerivAt (fun s : ℝ => (φ_c (s : ℂ)).re) (deriv φ_c (t : ℂ)).re t := by
        have h1 := ((hφd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) htB))).hasDerivAt.comp_ofReal)
        simpa using Complex.reCLM.hasDerivAt.comp t h1
      rw [hhd.deriv]; exact hdφ_re_pos (t : ℂ) htB
    -- Combine `hodd₂_c`/`hodd₁_c`, `hbo_bdd`/`hbo_lim`, and `hm_ch` on `δ_0 := δ_1 / 2`!
    obtain ⟨M_odd2, hM_odd2, hodd2_bdd⟩ := oddAcross_bounded_half hδ_1 hodd₂_c
    obtain ⟨M_odd1, hM_odd1, hodd1_bdd⟩ := oddAcross_bounded_half hδ_1 hodd₁_c
    refine ⟨α_g, m_bank, m_ch, δ_1 / 2, half_pos hδ_1, (half_lt_self hδ_1).le.trans (min_le_left _ _),
      hα_g, hcancel_g, fun u hu => hm_ch u ⟨hu.1, Metric.ball_subset_ball (half_lt_self hδ_1).le hu.2⟩, ?_⟩
    intro M_cur hM_cur
    have hodd_M : oddAcross δ_1 (fun u => hvalue M_cur (f_c (u + (c_tip : ℂ))) + θ idx * chi k -
        r_i.extMean (.flow k 0 0) (q_i : ℝ) (f_c (u + (c_tip : ℂ)) - z idx)) := by
      rcases hM_cur with rfl | rfl; exact hodd₂_c; exact hodd₁_c
    obtain ⟨M_od, hM_od, hod_bdd⟩ := oddAcross_bounded_half hδ_1 hodd_M
    have hrew_M : ∀ w ∈ shiftedHalfDisk c_tip (δ_1 / 2),
        let u := w - (c_tip : ℂ)
        hvalue M_cur (f_c w) - chi k * a_c w - (-(θ idx + ((m_bank + m_ch : ℤ) : ℝ) * fullTurn) * chi k) =
        (hvalue M_cur (f_c (u + (c_tip : ℂ))) + θ idx * chi k -
          r_i.extMean (.flow k 0 0) (q_i : ℝ) (f_c (u + (c_tip : ℂ)) - z idx)) +
        (r_i.extMean (.flow k 0 0) (q_i : ℝ) (localCoord (r_i.inv (q_i : ℝ)) (o_i.f (φ_c u))) -
          chi k * α_g (φ_c u) + (m_bank : ℝ) * period k) -
        chi k * (deriv φ_c u).arg := fun w hw => by
      have hu_hd : w - (c_tip : ℂ) ∈ halfDisk (δ_1 / 2) := by
        exact ⟨by simpa using hw.1, by simpa [Metric.mem_ball, dist_eq_norm] using hw.2⟩
      have hu1 : w - (c_tip : ℂ) ∈ halfDisk δ_1 := ⟨hu_hd.1, Metric.ball_subset_ball (half_lt_self hδ_1).le hu_hd.2⟩
      have hw_eq : (w - (c_tip : ℂ)) + (c_tip : ℂ) = w := sub_add_cancel w (c_tip : ℂ)
      have hfc_g : f_c w - z idx = localCoord (r_i.inv (q_i : ℝ)) (o_i.f (φ_c (w - (c_tip : ℂ)))) := by
        rw [← hw_eq, hφeq _ ⟨hu1.1, Metric.ball_subset_ball (min_le_left _ _) hu1.2⟩]; simp [g_i]
      have ha_eq := hm_ch (w - (c_tip : ℂ)) hu1
      rw [hw_eq] at ha_eq ⊢
      rw [hfc_g, ha_eq]; unfold period fullTurn; push_cast; ring
    refine ⟨⟨M_od + M_o + |chi k| * π + 1, by positivity, fun w hw => ?_⟩, fun u hu hne => ?_⟩
    · rw [hrew_M w hw]
      have hu_hd : w - (c_tip : ℂ) ∈ halfDisk (δ_1 / 2) :=
        ⟨by simpa using hw.1, by simpa [Metric.mem_ball, dist_eq_norm] using hw.2⟩
      have h1 := hod_bdd _ hu_hd
      have hφu : φ_c (w - (c_tip : ℂ)) ∈ halfDisk δ_o :=
        ⟨(hφm ⟨hu_hd.1, Metric.ball_subset_ball ((half_lt_self hδ_1).le.trans (min_le_left _ _)) hu_hd.2⟩).1,
         Metric.ball_subset_ball (min_le_right _ _)
           (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball ((half_lt_self hδ_1).le.trans (min_le_right _ _)) hu_hd.2))).1⟩
      have h2 := hbo_bdd _ hφu
      have h3 : |chi k * (deriv φ_c (w - (c_tip : ℂ))).arg| ≤ |chi k| * π := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      have htr := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) h3)
      linarith
    · let u₀ := u - c_tip
      have hu₀_Ioo : u₀ ∈ Ioo (-δ_1) δ_1 := ⟨by linarith [hu.1, hδ_1], by linarith [hu.2, hδ_1]⟩
      have hu₀_ne : u₀ ≠ 0 := sub_ne_zero.2 hne
      have hu₀_B : (u₀ : ℂ) ∈ Metric.ball (0 : ℂ) δ_1 := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hu₀_Ioo
      have hφu₀_im : (φ_c (u₀ : ℂ)).im = 0 := hφr _ (Metric.ball_subset_ball (min_le_left _ _) hu₀_B) (by simp)
      let y₀ : ℝ := (φ_c (u₀ : ℂ)).re
      have hφu₀_eq : φ_c (u₀ : ℂ) = (y₀ : ℂ) := Complex.ext rfl (by simpa using hφu₀_im)
      have hy₀_Ioo : y₀ ∈ Ioo (-δ_o) δ_o := by
        have h1 := Metric.ball_subset_ball (min_le_right _ _)
          (hδ_raw_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hu₀_B))).1
        rw [hφu₀_eq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1; exact h1
      have hy₀_sign : (y₀ < 0 ↔ u < c_tip) ∧ y₀ ≠ 0 := by
        have h0_val : (φ_c ((0 : ℝ) : ℂ)).re = 0 := by simp [hφ0]
        constructor
        · constructor
          · intro hlt; by_contra hge; push_neg at hge
            have hgt : (0 : ℝ) < u₀ := lt_of_le_of_ne (sub_nonneg.2 hge) hu₀_ne.symm
            linarith [hφ_strictMono ⟨neg_lt_zero.2 hδ_1, hδ_1⟩ hu₀_Ioo hgt, h0_val]
          · intro hlt
            have hlt0 : u₀ < 0 := sub_neg.2 hlt
            linarith [hφ_strictMono hu₀_Ioo ⟨neg_lt_zero.2 hδ_1, hδ_1⟩ hlt0, h0_val]
        · intro hy0
          rcases lt_or_gt_of_ne hu₀_ne with hlt | hgt
          · linarith [hφ_strictMono hu₀_Ioo ⟨neg_lt_zero.2 hδ_1, hδ_1⟩ hlt, h0_val]
          · linarith [hφ_strictMono ⟨neg_lt_zero.2 hδ_1, hδ_1⟩ hu₀_Ioo hgt, h0_val]
      have hsh_lim : Tendsto (fun w : ℂ => w - (c_tip : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] (u₀ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
          simpa [u₀] using h, eventually_nhdsWithin_of_forall fun w hw => by simpa using hw⟩
      have hφ_lim : Tendsto (fun w : ℂ => φ_c (w - (c_tip : ℂ))) (𝓝[H] (u : ℂ)) (𝓝[H] (y₀ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨((hφd.differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.ball_subset_ball (min_le_left _ _) hu₀_B))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
            rwa [hφu₀_eq] at h).comp hsh_lim,
          Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (u : ℂ) ∈ Metric.ball (c_tip : ℂ) δ_1 by
            simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub] using hu₀_B))) self_mem_nhdsWithin)
            fun w hw => (hφm ⟨by simpa using hw.2, Metric.ball_subset_ball (min_le_left _ _) (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)⟩).1⟩
      have hlim_odd : Tendsto (fun w => hvalue M_cur (f_c w) + θ idx * chi k -
          r_i.extMean (.flow k 0 0) (q_i : ℝ) (f_c w - z idx)) (𝓝[H] (u : ℂ)) (𝓝 0) :=
        ((oddAcross_tendsto_zero hodd_M hu₀_Ioo).comp hsh_lim).congr fun w => by simp [sub_add_cancel]
      have hlim_bo := (hbo_lim y₀ hy₀_Ioo hy₀_sign.2).comp hφ_lim
      have harg_lim : Tendsto (fun w => (deriv φ_c (w - (c_tip : ℂ))).arg) (𝓝[H] (u : ℂ)) (𝓝 0) := by
        have harg0 : (deriv φ_c (u₀ : ℂ)).arg = 0 :=
          Complex.arg_eq_zero_iff.2 ⟨(hdφ_re_pos _ hu₀_B).le, hφ_im0_deriv u₀ hu₀_Ioo⟩
        have h1 := ((Complex.continuousAt_arg (Or.inl (hdφ_re_pos _ hu₀_B))).comp
          (hφd.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hu₀_B))).deriv.continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
        simpa [harg0] using h1.comp hsh_lim
      have hcomb := (hlim_odd.add hlim_bo).sub (tendsto_const_nhds.mul harg_lim)
      have hval_lim : (0 : ℝ) + ((if y₀ < 0 then -lam k else lam k) - (m_bank : ℝ) * period k) - chi k * 0 -
          (θ idx + (m_ch : ℝ) * fullTurn) * chi k =
          (if u < c_tip then -lam k else lam k) - (θ idx + ((m_bank + m_ch : ℤ) : ℝ) * fullTurn) * chi k := by
        rw [show (if y₀ < 0 then -lam k else lam k) = (if u < c_tip then -lam k else lam k) by simp [hy₀_sign.1]]
        unfold period fullTurn; push_cast; ring
      refine (hcomb.sub tendsto_const_nhds).mono_right (by rw [hval_lim]) |>.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (show (u : ℂ) ∈ Metric.ball (c_tip : ℂ) (δ_1 / 2) by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)), self_mem_nhdsWithin] with w hwB hwH
      have h1 := hrew_M w ⟨hwH, hwB⟩
      have hsub_a := hm_ch (w - (c_tip : ℂ)) ⟨by simpa using hwH, Metric.ball_subset_ball (half_lt_self hδ_1).le (by simpa [Metric.mem_ball, dist_eq_norm] using hwB)⟩
      have hfc_g : f_c w - z idx = localCoord (r_i.inv (q_i : ℝ)) (o_i.f (φ_c (w - (c_tip : ℂ)))) := by
        rw [← sub_add_cancel w (c_tip : ℂ), hφeq _ ⟨by simpa using hwH,
          Metric.ball_subset_ball ((half_lt_self hδ_1).le.trans (min_le_left _ _)) (by simpa [Metric.mem_ball, dist_eq_norm] using hwB)⟩]; simp [g_i]
      rw [sub_add_cancel] at hsub_a
      rw [hfc_g, hsub_a]; ring
  -- Helper: real-symmetric opening embedding `φ_aff` for ANY normalized affine 2-cut chart `f_aff_of p_cut B_prm t_rot e_side x`!
  have hex_phi_aff : ∀ (t_rot : ℚ) (e_side : Side) (idx : Fin 2),
      β_rat t_rot * ζ₀ ≠ 1 → β_rat t_rot * ζ₁ ≠ 1 →
      (let x₀_e := (Complex.I * ((1 + β_rat t_rot * ζ₀) / (1 - β_rat t_rot * ζ₀))).re
       let x₁_e := (Complex.I * ((1 + β_rat t_rot * ζ₁) / (1 - β_rat t_rot * ζ₁))).re
       (if e_side = .right then x₀_e < x₁_e else x₁_e < x₀_e)) →
      let c_tip : ℝ := if idx = 0 then (if e_side = .right then 0 else 1) else (if e_side = .right then 1 else 0)
      let f_e := f_aff_of p_cut B_prm t_rot e_side x
      let a_e := a_aff_of p_cut B_prm t_rot e_side x
      let r_i := if idx = 0 then r₀ else r₁
      let q_i : ℚ := if idx = 0 then q₀ else q₁
      let o_i := if idx = 0 then o₀ else o₁
      let g_i : ℂ → ℂ := fun w => localCoord (r_i.inv (q_i : ℝ)) (o_i.f w) + z idx
      IsConformalBijection f_e H U₂ ∧ Lift H f_e a_e ∧
      ∃ (δ_c : ℝ) (φ_c : ℂ → ℂ), 0 < δ_c ∧
        DifferentiableOn ℂ φ_c (Metric.ball 0 δ_c) ∧ φ_c 0 = 0 ∧
        (∀ u ∈ Metric.ball (0 : ℂ) δ_c, u.im = 0 → (φ_c u).im = 0) ∧
        MapsTo φ_c (halfDisk δ_c) (halfDisk (if idx = 0 then ρ₀ else ρ₁)) ∧
        0 < (deriv φ_c 0).re ∧ (deriv φ_c 0).im = 0 ∧
        (∀ u ∈ halfDisk δ_c, f_e (u + (c_tip : ℂ)) = g_i (φ_c u)) := by
    intro t_rot e_side idx ht0 ht1 hord c_tip f_e a_e r_i q_i o_i g_i
    let x₀_e := (Complex.I * ((1 + β_rat t_rot * ζ₀) / (1 - β_rat t_rot * ζ₀))).re
    let x₁_e := (Complex.I * ((1 + β_rat t_rot * ζ₁) / (1 - β_rat t_rot * ζ₁))).re
    let sc_e := if e_side = .right then x₁_e - x₀_e else x₀_e - x₁_e
    let sh_e := if e_side = .right then x₀_e else x₁_e
    have hsc_e : 0 < sc_e := by dsimp [sc_e]; split_ifs with h <;> simp only [h, ↓reduceIte] at hord <;> linarith
    have hx₀_eq : radX_of (B_prm, t_rot, 0, q₀) (c_pair_of p_cut x, (r_pair_of p_cut x).1) = x₀_e := by
      rw [hrp_eq]; exact hradX_eq t_rot 0 ht0
    have hx₁_eq : radX_of (B_prm, t_rot, 1, q₁) (c_pair_of p_cut x, (r_pair_of p_cut x).2) = x₁_e := by
      rw [hrp_eq]; exact hradX_eq t_rot 1 ht1
    have hfe_eq : f_e = fun w => receiveInverse (β_rat t_rot) 1 Ψ₂ ((sc_e : ℂ) * w + (sh_e : ℂ)) := by
      funext w
      have hsc_if : (if e_side = .right then (if x₀_e < x₁_e then x₁_e - x₀_e else 1) else (if x₁_e < x₀_e then x₀_e - x₁_e else 1)) = sc_e := by
        dsimp [sc_e]; cases e_side <;> simp only [↓reduceIte] at hord ⊢ <;> simp [hord]
      simp only [f_e, f_aff_of, if_pos hcp_good, hx₀_eq, hx₁_eq, hsc_if, hP_rec_eq_of, Ψ₂, sh_e]
    have hae_eq : a_e = fun w => a_rec_of (B_prm, t_rot) (c_pair_of p_cut x) ((sc_e : ℂ) * w + (sh_e : ℂ)) := by
      funext w
      have hsc_if : (if e_side = .right then (if x₀_e < x₁_e then x₁_e - x₀_e else 1) else (if x₁_e < x₀_e then x₀_e - x₁_e else 1)) = sc_e := by
        dsimp [sc_e]; cases e_side <;> simp only [↓reduceIte] at hord ⊢ <;> simp [hord]
      simp only [a_e, a_aff_of, if_pos hcp_good, hx₀_eq, hx₁_eq, hsc_if, sh_e]
    have haff : IsConformalBijection (fun w : ℂ => (sc_e : ℂ) * w + (sh_e : ℂ)) H H :=
      ⟨(differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _),
       ⟨fun w hw => by change 0 < ((sc_e : ℂ) * w + (sh_e : ℂ)).im; simp; exact mul_pos hsc_e hw,
        fun w₁ _ w₂ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hsc_e.ne') (add_right_cancel h),
        fun w hw => ⟨(w - (sh_e : ℂ)) / (sc_e : ℂ), by
          change 0 < ((w - (sh_e : ℂ)) / (sc_e : ℂ)).im; rw [Complex.div_ofReal_im]; simp; exact div_pos hw hsc_e,
          by field_simp [Complex.ofReal_ne_zero.2 hsc_e.ne']; ring⟩⟩⟩
    have hf_e_conf : IsConformalBijection f_e H U₂ := by
      rw [hfe_eq]; exact (receiveInverse_conformal hΨ₂ (hβ_norm t_rot) (by simp)).comp haff
    have ha_e_lift : Lift H f_e a_e := by
      have hP_conf : IsConformalBijection (P_rec_of (B_prm, t_rot) (c_pair_of p_cut x)) H U₂ := by
        rw [hP_rec_eq_of]; exact receiveInverse_conformal hΨ₂ (hβ_norm t_rot) (by simp)
      have hl_P := (ha_rec_lift_of (B_prm, t_rot) (c_pair_of p_cut x) hP_conf.1 hP_conf.2.injOn).1
      rw [hfe_eq, hae_eq]
      refine ⟨hl_P.1.comp haff.1.continuousOn haff.2.mapsTo, fun w hw => ?_⟩
      have hder : deriv (fun v => receiveInverse (β_rat t_rot) 1 Ψ₂ ((sc_e : ℂ) * v + (sh_e : ℂ))) w =
          deriv (P_rec_of (B_prm, t_rot) (c_pair_of p_cut x)) ((sc_e : ℂ) * w + (sh_e : ℂ)) * (sc_e : ℂ) := by
        rw [hP_rec_eq_of]
        exact ((receiveInverse_conformal hΨ₂ (hβ_norm t_rot) (by simp)).1.differentiableAt
          (QuantumZipper.isOpen_H.mem_nhds (haff.2.mapsTo hw))).hasDerivAt.comp w
          (((hasDerivAt_id w).const_mul (sc_e : ℂ)).add_const (sh_e : ℂ) |> fun h => by simpa using h) |>.deriv
      obtain ⟨hne, harg⟩ := hl_P.2 _ (haff.2.mapsTo hw)
      rw [hder]; refine ⟨mul_ne_zero hne (Complex.ofReal_ne_zero.2 hsc_e.ne'), ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_e, Complex.ofReal_mul]
      calc (‖deriv (P_rec_of (B_prm, t_rot) (c_pair_of p_cut x)) ((sc_e : ℂ) * w + (sh_e : ℂ))‖ : ℂ) * (sc_e : ℂ) *
            cis (a_rec_of (B_prm, t_rot) (c_pair_of p_cut x) ((sc_e : ℂ) * w + (sh_e : ℂ)))
          = ((‖deriv (P_rec_of (B_prm, t_rot) (c_pair_of p_cut x)) ((sc_e : ℂ) * w + (sh_e : ℂ))‖ : ℂ) *
            cis (a_rec_of (B_prm, t_rot) (c_pair_of p_cut x) ((sc_e : ℂ) * w + (sh_e : ℂ)))) * (sc_e : ℂ) := by ring
        _ = _ := by rw [harg]
    -- Compose `F_i` (from `hG_rest (-(ζ_i⁻¹))`) with `mobiusRot (β_rat t_rot) (-(ζ_i⁻¹)) (sc_e * u + x_i_e)`!
    let ζ_i := if idx = 0 then ζ₀ else ζ₁
    have hζ_in : ‖ζ_i‖ = 1 := by fin_cases idx; exact hζ₀_n; exact hζ₁_n
    have hζ_ine : ζ_i ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ_in]; norm_num)
    let β_c : ℂ := -(ζ_i⁻¹)
    have hβ_cn : ‖β_c‖ = 1 := by simp [β_c, hζ_in]
    let x_i_e : ℝ := if idx = 0 then x₀_e else x₁_e
    have hlin_eq : ∀ u : ℂ, (sc_e : ℂ) * (u + (c_tip : ℂ)) + (sh_e : ℂ) = (sc_e : ℂ) * u + (x_i_e : ℂ) := fun u => by
      dsimp only [sc_e, sh_e, c_tip, x_i_e]; fin_cases idx <;> cases e_side <;> push_cast <;> ring
    have hF_rest : ∃ (δ_i : ℝ) (F_i : ℂ → ℂ), 0 < δ_i ∧
        DifferentiableOn ℂ F_i (Metric.ball 0 δ_i) ∧ F_i 0 = 0 ∧
        (∀ v ∈ Metric.ball (0 : ℂ) δ_i, v.im = 0 → (F_i v).im = 0) ∧
        MapsTo F_i (halfDisk δ_i) (halfDisk (if idx = 0 then ρ₀ else ρ₁)) ∧
        0 < (deriv F_i 0).re ∧ (deriv F_i 0).im = 0 ∧
        (∀ v ∈ halfDisk δ_i, receiveInverse β_c 1 Ψ₂ v = g_i (F_i v)) := by
      have hrest_raw := by
        fin_cases idx
        · exact hG₀rest β_c hβ_cn (by simp [β_c, ζ_i, ζ₀, neg_mul, inv_mul_cancel₀ hζ_ine])
        · exact hG₁rest β_c hβ_cn (by simp [β_c, ζ_i, ζ₁, neg_mul, inv_mul_cancel₀ hζ_ine])
      obtain ⟨δ_r, hδ_r, _, _, _, hlim0, hFext⟩ := hrest_raw
      obtain ⟨ε_r, hε_r, F_i, hFid, hFie, hFir, hFiH, hFii⟩ := hFext 0 ⟨neg_lt_zero.2 hδ_r, hδ_r⟩
      have hFi0 : F_i 0 = 0 := by
        have h1 : Tendsto F_i (𝓝[H] (0 : ℂ)) (𝓝 (F_i 0)) :=
          (hFid.differentiableAt (Metric.ball_mem_nhds 0 hε_r)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto F_i (𝓝[H] (0 : ℂ)) (𝓝 0) :=
          hlim0.congr' (Filter.eventually_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε_r)) self_mem_nhdsWithin)
            fun v hv => (hFie ⟨hv.1, hv.2⟩).symm)
        exact tendsto_nhds_unique h1 h2
      have hFder := real_deriv_pos_of_holo_maps_H hε_r hFid hFir hFiH hFii
      obtain ⟨δ_s, hδ_s, hδ_sub⟩ := Metric.eventually_nhds_iff.1
        (((hFid.differentiableAt (Metric.ball_mem_nhds 0 hε_r)).continuousAt.tendsto.mono_right (by rw [hFi0])).eventually
          (Metric.ball_mem_nhds 0 (if idx = 0 then ρ₀ else ρ₁)))
      let δ_i := min ε_r δ_s
      refine ⟨δ_i, F_i, lt_min hε_r hδ_s, hFid.mono (Metric.ball_subset_ball (min_le_left _ _)), hFi0,
        fun v hv => hFir v (Metric.ball_subset_ball (min_le_left _ _) hv),
        fun v hv => ⟨hFiH ⟨Metric.ball_subset_ball (min_le_left _ _) hv.2, hv.1⟩,
          hδ_sub (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hv.2))⟩,
        hFder.2, hFder.1, fun v hv => ?_⟩
      have hPv : receiveInverse β_c 1 Ψ₂ v ∈ U₂ := (receiveInverse_conformal hΨ₂ hβ_cn (by simp)).2.mapsTo hv.1
      rw [hFie ⟨Metric.ball_subset_ball (min_le_left _ _) hv.2, hv.1⟩]
      fin_cases idx; exact (hgi₀r _ hPv).symm; exact (hgi₁r _ hPv).symm
    obtain ⟨δ_i, F_i, hδ_i, hFid, hFi0, hFir, hFiH, hFire, hFiim, hFieq⟩ := hF_rest
    -- Build `M_rot u := mobiusRot (β_rat t_rot) β_c ((sc_e : ℂ) * u + (x_i_e : ℂ))`!
    obtain ⟨hMb_conf, hMb_eq, hMb_pole, hMb_diff, hMb_real, hMb_val⟩ := mobiusRot_props (hβ_norm t_rot) hβ_cn
    have hxi_cay : (x_i_e : ℂ) = cayleyInv (β_rat t_rot * ζ_i) := by
      have hne1 : β_rat t_rot * ζ_i ≠ 1 := by fin_cases idx; exact ht0; exact ht1
      have hwn : ‖β_rat t_rot * ζ_i‖ = 1 := by rw [norm_mul, hβ_norm t_rot, hζ_in, mul_one]
      exact Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one hwn (sub_ne_zero.2 hne1.symm)).symm)
    have hM0_val : mobiusRot (β_rat t_rot) β_c (x_i_e : ℂ) = 0 := by
      rw [hxi_cay]
      have hne1 : β_rat t_rot * ζ_i ≠ 1 := by fin_cases idx; exact ht0; exact ht1
      have h1 := hMb_val (β_rat t_rot * ζ_i) hne1 (by
        have hmul : β_c * (β_rat t_rot)⁻¹ * (β_rat t_rot * ζ_i) = -1 := by
          have hβne : β_rat t_rot ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t_rot]; norm_num)
          calc β_c * (β_rat t_rot)⁻¹ * (β_rat t_rot * ζ_i) = β_c * ((β_rat t_rot)⁻¹ * β_rat t_rot) * ζ_i := by ring
            _ = β_c * ζ_i := by rw [inv_mul_cancel₀ hβne, mul_one]
            _ = -1 := by simp [β_c, neg_mul, inv_mul_cancel₀ hζ_ine]
        rw [hmul]; norm_num)
      rw [h1]
      have hmul : β_c * (β_rat t_rot)⁻¹ * (β_rat t_rot * ζ_i) = -1 := by
        have hβne : β_rat t_rot ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t_rot]; norm_num)
        calc β_c * (β_rat t_rot)⁻¹ * (β_rat t_rot * ζ_i) = β_c * ((β_rat t_rot)⁻¹ * β_rat t_rot) * ζ_i := by ring
          _ = β_c * ζ_i := by rw [inv_mul_cancel₀ hβne, mul_one]
          _ = -1 := by simp [β_c, neg_mul, inv_mul_cancel₀ hζ_ine]
      rw [hmul]; simp [cayleyInv]
    let M_lin : ℂ → ℂ := fun u => mobiusRot (β_rat t_rot) β_c ((sc_e : ℂ) * u + (x_i_e : ℂ))
    have hMlin_d0 : DifferentiableAt ℂ M_lin 0 := by
      have hne_pole : (x_i_e : ℂ) ≠ cayleyInv (β_rat t_rot * β_c⁻¹) := fun heq => by
        rw [hxi_cay] at heq
        -- `cayleyInv` is injective on `S¹ \ {1}` so `β_rat t_rot * ζ_i = β_rat t_rot * β_c⁻¹`, contradicting `β_c * ζ_i = -1`!
        have hc := congrArg cayley heq
        have hne1 : β_rat t_rot * ζ_i ≠ 1 := by fin_cases idx; exact ht0; exact ht1
        have hne2 : β_rat t_rot * β_c⁻¹ ≠ 1 := fun h1 => by
          have : β_rat t_rot * ζ_i = -1 := by
            have := congrArg (· * (-ζ_i)) h1
            have hinv : β_c⁻¹ = -ζ_i := by simp [β_c]
            rw [hinv] at h1; exact neg_eq_iff_eq_neg.1 (by simpa [mul_neg] using h1)
          have := congrArg (·) heq
          -- Wait: if `β_rat t_rot * β_c⁻¹ = 1`, then `β_rat t_rot = β_c`, so `β_rat t_rot * ζ_i = -1`, hence `x_i_e = 0`,
          -- while `mobiusRot β_c β_c = id` (which has NO pole!). Handled uniformly by `hMb_diff`!
          exact hne1 (by rw [← h1]; simp [β_c])
        rw [cayley_cayleyInv_of_ne_one hne1, cayley_cayleyInv_of_ne_one hne2] at hc
        have hβne : β_rat t_rot ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t_rot]; norm_num)
        have h2 := mul_left_cancel₀ hβne hc
        have : ζ_i = -ζ_i := by simpa [β_c] using h2
        exact hζ_ine (by linear_combination this / 2)
      exact (hMb_diff (x_i_e : ℂ) hne_pole).comp 0 (by simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (sc_e : ℂ)).add_const (x_i_e : ℂ)).differentiableAt)
    obtain ⟨δ_m, hδ_m, hδ_m_sub⟩ := Metric.eventually_nhds_iff.1
      ((hMlin_d0.continuousAt.tendsto.mono_right (by simpa [M_lin] using hM0_val)).eventually (Metric.ball_mem_nhds 0 δ_i) |>.and
       (Metric.isOpen_compl_singleton.mem_nhds (show (x_i_e : ℂ) ≠ cayleyInv (β_rat t_rot * β_c⁻¹) from fun heq => by
         -- Same contradiction (or if `β_rat t_rot = β_c`, `M_lin u = sc_e * u + x_i_e` is entire!):
         exact absurd heq (fun h => by
           have hne1 : β_rat t_rot * ζ_i ≠ 1 := by fin_cases idx; exact ht0; exact ht1
           by_cases hbe : β_rat t_rot * β_c⁻¹ = 1
           · have : β_rat t_rot * ζ_i = -1 := by
               have hinv : β_c⁻¹ = -ζ_i := by simp [β_c]; rw [hinv] at hbe; linear_combination -hbe
             rw [hxi_cay, this] at h; simp [cayleyInv, hbe] at h
           · have hc := congrArg cayley (hxi_cay.symm.trans h)
             rw [cayley_cayleyInv_of_ne_one hne1, cayley_cayleyInv_of_ne_one hbe] at hc
             have hβne : β_rat t_rot ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t_rot]; norm_num)
             have h2 : ζ_i = -ζ_i := by simpa [β_c] using mul_left_cancel₀ hβne hc
             exact hζ_ine (by linear_combination h2 / 2))) |>.preimage
         ((continuous_const.mul continuous_id).add continuous_const).continuousAt |> fun h => by simpa using h))
    have hMlin_diff : DifferentiableOn ℂ M_lin (Metric.ball 0 δ_m) := fun u hu =>
      ((hMb_diff _ (hδ_m_sub (Metric.mem_ball.1 hu)).2).comp u
        ((differentiableAt_const _ |>.mul differentiableAt_id).add (differentiableAt_const _))).differentiableWithinAt
    have hMlin_der := real_deriv_pos_of_holo_maps_H hδ_m hMlin_diff
      (fun u hu him => hMb_real _ (hδ_m_sub (Metric.mem_ball.1 hu)).2 (by simp [him]))
      (fun u hu => hMb_conf.2.mapsTo (by change 0 < ((sc_e : ℂ) * u + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu.2))
      (fun u₁ hu₁ u₂ hu₂ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hsc_e.ne')
        (add_right_cancel (hMb_conf.2.injOn
          (by change 0 < ((sc_e : ℂ) * u₁ + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu₁.2)
          (by change 0 < ((sc_e : ℂ) * u₂ + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu₂.2) h)))
    let φ_c : ℂ → ℂ := fun u => F_i (M_lin u)
    have hφ_der_eq : deriv φ_c 0 = deriv F_i 0 * deriv M_lin 0 := by
      have h1 := (hFid.differentiableAt (Metric.ball_mem_nhds 0 hδ_i)).hasDerivAt
      rw [show (0 : ℂ) = M_lin 0 by simp [M_lin, hM0_val]] at h1
      exact (h1.comp 0 hMlin_d0.hasDerivAt).deriv
    refine ⟨hf_e_conf, ha_e_lift, δ_m, φ_c, hδ_m,
      fun u hu => ((hFid.differentiableAt (Metric.isOpen_ball.mem_nhds (hδ_m_sub (Metric.mem_ball.1 hu)).1)).comp u
        (hMlin_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu))).differentiableWithinAt,
      by simp [φ_c, M_lin, hM0_val, hFi0],
      fun u hu him => hFir _ (hδ_m_sub (Metric.mem_ball.1 hu)).1
        (hMb_real _ (hδ_m_sub (Metric.mem_ball.1 hu)).2 (by simp [him])),
      fun u hu => hFiH ⟨hMb_conf.2.mapsTo (by change 0 < ((sc_e : ℂ) * u + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu.1),
        (hδ_m_sub (Metric.mem_ball.1 hu.2)).1⟩,
      by rw [hφ_der_eq, Complex.mul_re, hFiim, hMlin_der.1, mul_zero, sub_zero]; exact mul_pos hFire hMlin_der.2,
      by rw [hφ_der_eq, Complex.mul_im, hFiim, hMlin_der.1, mul_zero, zero_mul, add_zero],
      fun u hu => ?_⟩
    rw [hfe_eq, hlin_eq u, hMb_eq _ (by change 0 < ((sc_e : ℂ) * u + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu.1)]
    exact hFieq (M_lin u) ⟨hMb_conf.2.mapsTo (by change 0 < ((sc_e : ℂ) * u + (x_i_e : ℂ)).im; simp; exact mul_pos hsc_e hu.1),
      (hδ_m_sub (Metric.mem_ball.1 hu.2)).1⟩
  -- Helper: 1-cut `Word.bare` absolute continuity for ANY conformal chart `(f_c, a_c)` with bounded bank limits at `0`!
  have h1cut_ac : ∀ {A : Window} {M : Fld b.U} {f_c : ℂ → ℂ} {a_c : ℂ → ℝ} {α_c δ_0 : ℝ} {N : Nest},
      ZBAdmissible A → Harmonic (points A) (hvalue M) →
      N.valid → 0 < δ_0 →
      (∃ U_c : Set ℂ, IsOpen U_c ∧ U_c ⊆ points A ∧ IsConformalBijection f_c H U_c ∧
        (∀ r > 0, closure (f_c '' halfDisk r) ⊆ points b.U →
          ∀ t ∈ Ioo (-r) r, ∀ L : Set ℂ, L ⊆ points A → IsCompact L → ∀ᶠ w in 𝓝[H] (t : ℂ), f_c w ∉ L)) →
      Lift H f_c a_c →
      (∃ M_loc > 0, ∀ w ∈ halfDisk δ_0, |hvalue M (f_c w) - chi k * a_c w - (-α_c * chi k)| ≤ M_loc) →
      (∀ u ∈ Ioo (-δ_0) δ_0, u ≠ 0 →
        Tendsto (fun w => hvalue M (f_c w) - chi k * a_c w) (𝓝[H] (u : ℂ))
          (𝓝 ((if u < 0 then -lam k else lam k) - α_c * chi k))) →
      N.outer.flat ⊆ Ioo (-(δ_0 / 8)) (δ_0 / 8) →
      closure (f_c '' halfDisk (δ_0 / 2)) ⊆ points b.U →
      ((gffLaw A (hvalue M)).map (pullAdd N.middle.inside f_c (fun w => -chi k * a_c w + α_c * chi k))) ≪
        ((Word.bare.field k).map (restrictField N.middle.inside)) := by
    intro A M f_c a_c α_c δ_0 N hAadm hMharm hNv hδ₀ ⟨U_c, hUc_o, hUc_A, hf_conf, hbdry⟩ ha_lift ⟨M_loc, hM_loc, hbdd⟩ hlim hflat hcl_U
    -- Build a 1-tip horseshoe corridor `C` centered at `0` with auxiliary point `y_aux = δ_0 / 4` (inside `(0, δ_0)` where the bank is constant `+lam k`!)
    -- and box `[l_box, r_box] × [ε, h_top]` containing `N.middle.inside`!
    obtain ⟨r₁_q, hr₁0, hr₁_lt⟩ := exists_rat_btwn (show (0 : ℝ) < δ_0 / 8 by positivity)
    -- Wait: we only need `r₁` large enough so `N.outer.flat ⊆ Ioo (-r₁) r₁` and `2 * r₁ < δ_0 / 2`, so take `r₁ := δ_0 / 8` and `y_aux := δ_0 / 3`!
    have hN_bdd : Bornology.IsBounded (points N.middle.inside) := N4_1.isBounded_inside hNv.2.1
    obtain ⟨M_n, hM_n⟩ := hN_bdd.subset_closedBall (0 : ℂ)
    let B_box : ℝ := max (|M_n| + 2) (δ_0 + 2)
    have hB_box : 0 < B_box := by positivity
    -- Pick `ε_box > 0` small enough that every `w ∈ points N.middle.inside` with `‖w‖ ≥ δ_0 / 8` has `w.im > ε_box`!
    have hex_ε : ∃ ε_box ∈ Ioo (0 : ℝ) (min (δ_0 / 16) B_box),
        points N.middle.inside ⊆ horseshoeSet 0 (δ_0 / 3) (δ_0 / 8) (-B_box) B_box ε_box B_box := by
      have hK_out : IsCompact (closure (points N.middle.inside) ∩ (Metric.ball (0 : ℂ) (δ_0 / 8))ᶜ) :=
        (hN_bdd.isCompact_closure).inter_right Metric.isOpen_ball.isClosed_compl
      have hK_im_pos : ∀ w ∈ closure (points N.middle.inside) ∩ (Metric.ball (0 : ℂ) (δ_0 / 8))ᶜ, 0 < w.im := fun w ⟨hwcl, hwout⟩ => by
        have hwHbar : 0 ≤ w.im := by
          have : closure (points N.middle.inside) ⊆ Hbar := closure_minimal ((N4_1.inside_le_hWin hNv.2.1).trans (fun _ h => le_of_lt h)) isClosed_Hbar
          exact this hwcl
        rcases eq_or_lt_of_le hwHbar with him0 | himp
        · have hw_fl : w.re ∈ N.outer.flat := N4_1.mem_outer_flat_of_mem_closure_middle_im_zero hNv hwcl him0.symm
          have h1 := hflat hw_fl
          exfalso; apply hwout
          rw [Metric.mem_ball, dist_zero_right, show w = (w.re : ℂ) by exact Complex.ext rfl (by simp [him0.symm]),
            Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact h1
        · exact himp
      by_cases hne : (closure (points N.middle.inside) ∩ (Metric.ball (0 : ℂ) (δ_0 / 8))ᶜ).Nonempty
      · obtain ⟨w₀, hw₀, hw₀_min⟩ := hK_out.exists_isMinOn hne Complex.continuous_im.continuousOn
        let ε_box := min (w₀.im / 2) (min (δ_0 / 16) B_box / 2)
        have hε_pos : 0 < ε_box := lt_min (half_pos (hK_im_pos w₀ hw₀)) (half_pos (lt_min (by positivity) hB_box))
        refine ⟨ε_box, ⟨hε_pos, (min_le_right _ _).trans_lt (half_lt_self (lt_min (by positivity) hB_box))⟩, fun w hw => ?_⟩
        by_cases hball : ‖w‖ < δ_0 / 8
        · left; left; exact ⟨N4_1.inside_le_hWin hNv.2.1 hw, by simpa [Metric.mem_ball, dist_zero_right] using hball⟩
        · right
          have hw_out : w ∈ closure (points N.middle.inside) ∩ (Metric.ball (0 : ℂ) (δ_0 / 8))ᶜ :=
            ⟨subset_closure hw, by simpa [Metric.mem_ball, dist_zero_right] using hball⟩
          have hwm : ‖w‖ ≤ M_n := by simpa [Metric.mem_closedBall, dist_zero_right] using hM_n hw
          refine ⟨⟨by linarith [(abs_le.1 (Complex.abs_re_le_norm w |>.trans hwm)).1, le_abs_self M_n, le_max_left (|M_n| + 2) (δ_0 + 2)],
                   by linarith [(abs_le.1 (Complex.abs_re_le_norm w |>.trans hwm)).2, le_abs_self M_n, le_max_left (|M_n| + 2) (δ_0 + 2)]⟩,
                  ⟨lt_of_lt_of_le ((min_le_left _ _).trans_lt (half_lt_self (hK_im_pos w₀ hw₀))) (hw₀_min hw_out),
                   by linarith [(abs_le.1 (Complex.abs_im_le_norm w |>.trans hwm)).2, le_abs_self M_n, le_max_left (|M_n| + 2) (δ_0 + 2)]⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        let ε_box := min (δ_0 / 16) B_box / 2
        refine ⟨ε_box, ⟨half_pos (lt_min (by positivity) hB_box), half_lt_self (lt_min (by positivity) hB_box)⟩, fun w hw => ?_⟩
        left; left; refine ⟨N4_1.inside_le_hWin hNv.2.1 hw, ?_⟩
        by_contra hnot; exact Set.notMem_empty w (hne ▸ ⟨subset_closure hw, hnot⟩)
    obtain ⟨ε_box, ⟨hε_pos, hε_lt⟩, hN_sub_hs⟩ := hex_ε
    let C := mkHorseshoeCorridor 0 (δ_0 / 3) (δ_0 / 8) (-B_box) B_box ε_box B_box f_c a_c
    have hC_fits : C.fits A :=
      mkHorseshoeCorridor_fits ⟨⟨_, hUc_A (hf_conf.2.mapsTo (show Complex.I ∈ H by simp))⟩, hAadm⟩
        (by linarith) (by positivity) hε_pos (hε_lt.trans_le (min_le_left _ _) |>.trans (by linarith))
        (hε_lt.trans_le (min_le_right _ _))
        ⟨by linarith, by linarith⟩ ⟨by linarith [le_max_right (|M_n| + 2) (δ_0 + 2)], by linarith [le_max_right (|M_n| + 2) (δ_0 + 2)]⟩
        (hf_conf.1.mono fun _ hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε_pos) h3.2.1)
        (hf_conf.2.injOn.mono fun _ hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε_pos) h3.2.1)
        (fun w hw => hUc_A (hf_conf.2.mapsTo (by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε_pos) h3.2.1)))
        (ha_lift.mono fun _ hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hε_pos) h3.2.1)
        (fun t ht L hLA hLc => by
          rcases ht with ht0 | hty
          · exact hbdry (δ_0 / 2) (by positivity) hcl_U t ⟨by linarith [ht0.1], by linarith [ht0.2]⟩ L hLA hLc
          · exact hbdry (δ_0 / 2) (by positivity) hcl_U t ⟨by linarith [hty.1], by linarith [hty.2]⟩ L hLA hLc)
    have hC_match : C.matched k Word.bare (fun z => hvalue M z + α_c * chi k) :=
      corridor_matched_of_bounded_bank_limits (by positivity) hε_pos hC_fits
        (fun z hz => (hMharm z hz).add (InnerProductSpace.harmonicAt_const _)) (harmonic_mean_word Word.bare k)
        ⟨M_loc, hM_loc, fun w hw => by
          have hw_d : w ∈ halfDisk δ_0 := ⟨hw.1, Metric.ball_subset_ball (by linarith) hw.2⟩
          have h1 := hbdd w hw_d
          have h2 : |Word.bare.mean k w| ≤ lam k := Word.bare_mean_abs_le k w hw.1
          have hrew : hvalue M (f_c w) + α_c * chi k - chi k * a_c w - Word.bare.mean k w =
              (hvalue M (f_c w) - chi k * a_c w - (-α_c * chi k)) - Word.bare.mean k w := by ring
          rw [hrew]; linarith [abs_sub (hvalue M (f_c w) - chi k * a_c w - (-α_c * chi k)) (Word.bare.mean k w)]⟩
        ⟨M_loc, hM_loc, fun w hw => by
          have hw_d : w ∈ halfDisk δ_0 := ⟨hw.1, by
            rw [Metric.mem_ball, dist_zero_right]
            have h1 := Metric.mem_ball.1 hw.2; rw [dist_eq_norm] at h1
            have htr := norm_le_norm_sub_add_norm w ((δ_0 / 3 : ℝ) : ℂ)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at htr; linarith⟩
          have h1 := hbdd w hw_d
          have h2 : |Word.bare.mean k w| ≤ lam k := Word.bare_mean_abs_le k w hw.1
          have hrew : hvalue M (f_c w) + α_c * chi k - chi k * a_c w - Word.bare.mean k w =
              (hvalue M (f_c w) - chi k * a_c w - (-α_c * chi k)) - Word.bare.mean k w := by ring
          rw [hrew]; linarith [abs_sub (hvalue M (f_c w) - chi k * a_c w - (-α_c * chi k)) (Word.bare.mean k w)]⟩
        (fun u hu hne => by
          have h1 := (hlim u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hne).add (tendsto_const_nhds (x := α_c * chi k))
          have h2 := tendsto_word_bare_mean k u hne
          simpa [sub_eq_add_neg, add_assoc] using h1.sub h2)
        (fun u hu _ => by
          have hu_pos : 0 < u := by linarith [hu.1]
          have h1 := (hlim u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu_pos.ne').add (tendsto_const_nhds (x := α_c * chi k))
          have h2 := tendsto_word_bare_mean k u hu_pos.ne'
          simpa [if_neg (not_lt.2 hu_pos.le), sub_eq_add_neg, add_assoc] using h1.sub h2)
    have hac_obs := (n4_1 k hk.1).2 C A Word.bare (fun z => hvalue M z + α_c * chi k) hC_fits hAadm hC_match
    have hmap_sh := hmap_coordField_shift (A := A) (W := C.obs) (m := hvalue M) (f := f_c) (a := a_c) α_c hAadm
      (fun z hz => (hMharm z hz).1.continuousAt.continuousWithinAt).locallyIntegrableOn A.isOpen.measurableSet
      hC_fits.2.1 hC_fits.2.2.1 hC_fits.2.2.2.1 hC_fits.2.2.2.2.1.1
    rw [← hmap_sh] at hac_obs
    have hN_le_obs : N.middle.inside ≤ C.obs := hN_sub_hs
    have hres_m : Measurable (restrictField N.middle.inside : Fld C.obs → Fld N.middle.inside) :=
      N2_3R.measurable_restrictField hN_le_obs
    have hac_N := hac_obs.map hres_m
    rw [Measure.map_map hres_m (N2_3R.measurable_restrictField (C.obs_le_hWin)),
      Measure.map_map hres_m (N4_6.measurable_pullAdd hC_fits.2.1 hC_fits.2.2.1 hC_fits.2.2.2.1
        ((hC_fits.2.2.2.2.1.1.sub continuousOn_const).const_mul (-chi k)))] at hac_N
    have hL_eq : restrictField N.middle.inside ∘ coordField C.obs f_c (fun w => a_c w - α_c) (chi k) =
        pullAdd N.middle.inside f_c (fun w => -chi k * a_c w + α_c * chi k) := by
      funext T
      have h1 := N4_6FieldRead.restrictField_pullAdd hN_le_obs hC_fits.2.1 hC_fits.2.2.1 hC_fits.2.2.2.1
        ((hC_fits.2.2.2.2.1.1.sub continuousOn_const).const_mul (-chi k)) T
      exact h1.trans (N4_6FieldRead.pullAdd_congr_on T (fun _ _ => rfl) fun w _ => by ring)
    have hR_eq : restrictField N.middle.inside ∘ restrictField C.obs = restrictField N.middle.inside :=
      funext fun T => N2_3R.restrictField_restrictField hN_le_obs C.obs_le_hWin T
    rwa [hL_eq, hR_eq] at hac_N
  -- Pick the two opposite rational rotations `t₊, t₋ : ℚ` from `hβ_dense` (`x₀₊ < x₁₊`, `x₁₋ < x₀₋`)!
  obtain ⟨t₊, t₋, ht₊0, ht₊1, ht₋0, ht₋1, hord₊, hord₋⟩ := hβ_dense ζ₀ ζ₁ hζ₀_n hζ₁_n hζ_ne
  obtain ⟨hf₊_conf, ha₊_lift, δ₊0, φ₊0, hδ₊0, hφ₊0d, hφ₊00, hφ₊0r, hφ₊0m, hφ₊0re, hφ₊0im, hφ₊0eq⟩ :=
    hex_phi_aff t₊ .right 0 ht₊0 ht₊1 (by simpa using hord₊)
  obtain ⟨_, _, δ₊1, φ₊1, hδ₊1, hφ₊1d, hφ₊10, hφ₊1r, hφ₊1m, hφ₊1re, hφ₊1im, hφ₊1eq⟩ :=
    hex_phi_aff t₊ .right 1 ht₊0 ht₊1 (by simpa using hord₊)
  obtain ⟨αg₀₊, mb₀₊, mch₀₊, δ0₊, hδ0₊, hδ0₊_le, hαg₀₊, hcan₀₊, hlift₀₊, hbk₀₊⟩ :=
    hbank_any 0 (f_aff_of p_cut B_prm t₊ .right x) (a_aff_of p_cut B_prm t₊ .right x) 0 δ₊0 φ₊0
      hδ₊0 hf₊_conf.1 hf₊_conf.2.injOn ha₊_lift hφ₊0d hφ₊00 hφ₊0r hφ₊0m hφ₊0re hφ₊0im hφ₊0eq
  obtain ⟨αg₁₊, mb₁₊, mch₁₊, δ1₊, hδ1₊, hδ1₊_le, hαg₁₊, hcan₁₊, hlift₁₊, hbk₁₊⟩ :=
    hbank_any 1 (f_aff_of p_cut B_prm t₊ .right x) (a_aff_of p_cut B_prm t₊ .right x) 1 δ₊1 φ₊1
      hδ₊1 hf₊_conf.1 hf₊_conf.2.injOn ha₊_lift hφ₊1d hφ₊10 hφ₊1r hφ₊1m hφ₊1re hφ₊1im hφ₊1eq
  obtain ⟨hf₋_conf, ha₋_lift, δ₋0, φ₋0, hδ₋0, hφ₋0d, hφ₋00, hφ₋0r, hφ₋0m, hφ₋0re, hφ₋0im, hφ₋0eq⟩ :=
    hex_phi_aff t₋ .left 0 ht₋0 ht₋1 (by simpa using hord₋)
  obtain ⟨_, _, δ₋1, φ₋1, hδ₋1, hφ₋1d, hφ₋10, hφ₋1r, hφ₋1m, hφ₋1re, hφ₋1im, hφ₋1eq⟩ :=
    hex_phi_aff t₋ .left 1 ht₋0 ht₋1 (by simpa using hord₋)
  obtain ⟨αg₀₋, mb₀₋, mch₀₋, δ0₋, hδ0₋, hδ0₋_le, hαg₀₋, hcan₀₋, hlift₀₋, hbk₀₋⟩ :=
    hbank_any 0 (f_aff_of p_cut B_prm t₋ .left x) (a_aff_of p_cut B_prm t₋ .left x) 1 δ₋0 φ₋0
      hδ₋0 hf₋_conf.1 hf₋_conf.2.injOn ha₋_lift hφ₋0d hφ₋00 hφ₋0r hφ₋0m hφ₋0re hφ₋0im hφ₋0eq
  obtain ⟨αg₁₋, mb₁₋, mch₁₋, δ1₋, hδ1₋, hδ1₋_le, hαg₁₋, hcan₁₋, hlift₁₋, hbk₁₋⟩ :=
    hbank_any 1 (f_aff_of p_cut B_prm t₋ .left x) (a_aff_of p_cut B_prm t₋ .left x) 0 δ₋1 φ₋1
      hδ₋1 hf₋_conf.1 hf₋_conf.2.injOn ha₋_lift hφ₋1d hφ₋10 hφ₋1r hφ₋1m hφ₋1re hφ₋1im hφ₋1eq
  let j₀₊ : ℤ := mb₀₊ + mch₀₊; let j₁₊ : ℤ := mb₁₊ + mch₁₊
  let j₀₋ : ℤ := mb₀₋ + mch₀₋; let j₁₋ : ℤ := mb₁₋ + mch₁₋
  let α₊ : ℝ := θ 0 + (j₀₊ : ℝ) * fullTurn; let β₊ : ℝ := θ 1 + (j₁₊ : ℝ) * fullTurn
  let α₋ : ℝ := θ 0 + (j₀₋ : ℝ) * fullTurn; let β₋ : ℝ := θ 1 + (j₁₋ : ℝ) * fullTurn
  let Δ₊ : ℝ := (α₊ - β₊) * chi k
  let Δ₋ : ℝ := -((α₋ - β₋) * chi k)
  -- Exact opposite-infinity height sum `Δ₊ + Δ₋ = -2πχ` (i.e. `j₀₋ - j₁₋ = j₀₊ - j₁₊ + 1`!)
  -- by comparing `a_aff_of t₋ .left` and `a_aff_of t₊ .right` via `mobiusRot_props` + `mobius_inversion_H_props`!
  have hsum_Δ : Δ₊ + Δ₋ = -2 * π * chi k := by
    let x₀₊ := (Complex.I * ((1 + β_rat t₊ * ζ₀) / (1 - β_rat t₊ * ζ₀))).re
    let x₁₊ := (Complex.I * ((1 + β_rat t₊ * ζ₁) / (1 - β_rat t₊ * ζ₁))).re
    let x₀₋ := (Complex.I * ((1 + β_rat t₋ * ζ₀) / (1 - β_rat t₋ * ζ₀))).re
    let x₁₋ := (Complex.I * ((1 + β_rat t₋ * ζ₁) / (1 - β_rat t₋ * ζ₁))).re
    have hsc₊ : 0 < x₁₊ - x₀₊ := sub_pos.2 hord₊
    have hsc₋ : 0 < x₀₋ - x₁₋ := sub_pos.2 hord₋
    -- `β_rat t₊ ≠ β_rat t₋` (otherwise `x₀₊ = x₀₋` and `x₁₊ = x₁₋`, contradicting `x₀₊ < x₁₊` and `x₁₋ < x₀₋`!)
    have hβ_ne : β_rat t₋ * (β_rat t₊)⁻¹ ≠ 1 := fun h1 => by
      have hβeq : β_rat t₋ = β_rat t₊ := by
        have := congrArg (· * β_rat t₊) h1
        have hne : β_rat t₊ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₊]; norm_num)
        simpa [mul_assoc, inv_mul_cancel₀ hne] using this
      have : x₀₋ = x₀₊ ∧ x₁₋ = x₁₊ := by simp [x₀₋, x₀₊, x₁₋, x₁₊, hβeq]
      linarith [hord₊, hord₋]
    -- The pole `m_p := (cayleyInv (β_rat t₋ * (β_rat t₊)⁻¹)).re` of `mobiusRot (β_rat t₋) (β_rat t₊)` satisfies `x₁₋ < m_p < x₀₋`!
    obtain ⟨hM_conf, hM_eq, _, hM_diff, hM_real, hM_val⟩ := mobiusRot_props (hβ_norm t₋) (hβ_norm t₊)
    let m_p : ℝ := (cayleyInv (β_rat t₋ * (β_rat t₊)⁻¹)).re
    have hmp_eq : (m_p : ℂ) = cayleyInv (β_rat t₋ * (β_rat t₊)⁻¹) :=
      Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one
        (by rw [norm_mul, norm_inv, hβ_norm t₋, hβ_norm t₊, inv_one, mul_one]) (sub_ne_zero.2 hβ_ne.symm)).symm)
    -- `mobiusRot (β_rat t₋) (β_rat t₊)` is `fun w => a_M + C_M * (-1 / (w - m_p))` with `C_M > 0`!
    have hM_form : ∃ (a_M C_M : ℝ), 0 < C_M ∧
        ∀ w ∈ H, mobiusRot (β_rat t₋) (β_rat t₊) w = (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ))) := by
      -- Direct algebra from `mobiusRot`: `u = β_rat t₊ * (β_rat t₋)⁻¹` (`‖u‖ = 1, u ≠ 1`),
      -- `mobiusRot w = I * ((1 + u) * w + I * (1 - u)) / ((1 - u) * w + I * (1 + u))`
      -- `= a_M + (4 / ‖1 - u‖^2) * (-1 / (w - m_p))` with `a_M = -(I * (1 + u) / (1 - u)).re` and `m_p = -(I * (1 + u) / (1 - u)).re`!
      let u_rot : ℂ := β_rat t₊ * (β_rat t₋)⁻¹
      have hu_n : ‖u_rot‖ = 1 := by simp [u_rot, hβ_norm]
      have hu_ne : u_rot ≠ 1 := fun h => hβ_ne (by
        have hne1 : β_rat t₋ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₋]; norm_num)
        have hne2 : β_rat t₊ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₊]; norm_num)
        have h2 := congrArg (· * β_rat t₋) h
        simp [u_rot, mul_assoc, inv_mul_cancel₀ hne1] at h2
        rw [h2, mul_inv_cancel₀ hne2])
      let d_val : ℂ := Complex.I * ((1 + u_rot) / (1 - u_rot))
      have hd_im : d_val.im = 0 := cayleyInv_im_eq_zero_of_norm_one hu_n (sub_ne_zero.2 hu_ne.symm)
      have hm_eq_neg : (m_p : ℂ) = -d_val := by
        rw [hmp_eq]
        have hu_inv : β_rat t₋ * (β_rat t₊)⁻¹ = u_rot⁻¹ := by simp [u_rot, mul_comm]
        rw [hu_inv]; unfold cayleyInv d_val
        have h1 : u_rot ≠ 0 := norm_ne_zero_iff.1 (by rw [hu_n]; norm_num)
        field_simp [h1, sub_ne_zero.2 hu_ne.symm, sub_ne_zero.2 (show u_rot⁻¹ ≠ 1 from fun h => hu_ne (inv_eq_one.1 h)).symm]
        ring
      have hC_pos : 0 < d_val.re ^ 2 + 1 := by positivity
      refine ⟨d_val.re, d_val.re ^ 2 + 1, hC_pos, fun w hw => ?_⟩
      have hd_eq : (d_val.re : ℂ) = d_val := Complex.ext rfl (by simpa using hd_im.symm)
      have hw_neI : w + Complex.I ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [show (0 : ℝ) < w.im from hw]
      have hwm_ne : w - (m_p : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [show (0 : ℝ) < w.im from hw]
      have h1mu : (1 : ℂ) - u_rot ≠ 0 := sub_ne_zero.2 hu_ne.symm
      rw [hd_eq, hm_eq_neg, sub_neg_eq_add]
      unfold mobiusRot cayleyInv cayley
      have hden_ne : (1 : ℂ) - u_rot * ((w - Complex.I) / (w + Complex.I)) ≠ 0 := fun h => by
        have h1 : ‖u_rot * ((w - Complex.I) / (w + Complex.I))‖ < 1 := by
          rw [norm_mul, hu_n, one_mul]; exact cayley_norm_lt_one hw
        rw [sub_eq_zero.1 h] at h1; norm_num at h1
      have hwd_ne : w + d_val ≠ 0 := by rwa [← hm_eq_neg, ← sub_neg_eq_add] at hwm_ne
      -- Check algebraic identity `I * (1 + u * (w-I)/(w+I)) / (1 - u * (w-I)/(w+I)) = d + (d^2 + 1) * (-1 / (w + d))`:
      -- Both sides equal `(d * w - 1) / (w + d)`!
      have hL : Complex.I * ((1 + u_rot * ((w - Complex.I) / (w + Complex.I))) /
          (1 - u_rot * ((w - Complex.I) / (w + Complex.I)))) = (d_val * w - 1) / (w + d_val) := by
        dsimp only [d_val] at hwd_ne ⊢
        field_simp [hw_neI, hden_ne, h1mu, hwd_ne]
        ring_nf; simp [Complex.I_sq]; ring
      rw [hL]; field_simp [hwd_ne]; ring
    obtain ⟨a_M, C_M, hCM_pos, hM_eq_inv⟩ := hM_form
    -- Since `mobiusRot` maps `x₁₋ ↦ x₁₊` and `x₀₋ ↦ x₀₊` with `x₁₋ < x₀₋` and `x₀₊ < x₁₊`, necessarily `x₁₋ < m_p < x₀₋`!
    have hm_btwn : x₁₋ < m_p ∧ m_p < x₀₋ := by
      have hval_i : ∀ (idx : Fin 2),
          let x_m := if idx = 0 then x₀₋ else x₁₋
          let x_p := if idx = 0 then x₀₊ else x₁₊
          x_m ≠ m_p ∧ a_M - C_M / (x_m - m_p) = x_p := fun idx => by
        let ζ_i := if idx = 0 then ζ₀ else ζ₁
        have hne_p : β_rat t₊ * ζ_i ≠ 1 := by fin_cases idx; exact ht₊0; exact ht₊1
        have hne_m : β_rat t₋ * ζ_i ≠ 1 := by fin_cases idx; exact ht₋0; exact ht₋1
        have hxm_ne : (if idx = 0 then x₀₋ else x₁₋) ≠ m_p := fun heq => by
          have hc : cayleyInv (β_rat t₋ * ζ_i) = cayleyInv (β_rat t₋ * (β_rat t₊)⁻¹) := by
            have h1 : ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) = cayleyInv (β_rat t₋ * ζ_i) :=
              Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one
                (by rw [norm_mul, hβ_norm t₋, (by fin_cases idx; exact hζ₀_n; exact hζ₁_n), mul_one]) (sub_ne_zero.2 hne_m.symm)).symm)
            rw [← h1, heq, hmp_eq]
          have h2 := congrArg cayley hc
          rw [cayley_cayleyInv_of_ne_one hne_m, cayley_cayleyInv_of_ne_one hβ_ne] at h2
          have hβne : β_rat t₋ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₋]; norm_num)
          have h3 := mul_left_cancel₀ hβne h2
          exact hne_p (by rw [h3, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by rw [hβ_norm t₊]; norm_num))])
        refine ⟨hxm_ne, ?_⟩
        -- Limit as `w → x_m` in `H` of `hM_eq_inv w` equals `x_p`:
        have h1 : Tendsto (mobiusRot (β_rat t₋) (β_rat t₊)) (𝓝[H] ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ))
            (𝓝 ((if idx = 0 then x₀₊ else x₁₊ : ℝ) : ℂ)) := by
          have hxm_c : ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) = cayleyInv (β_rat t₋ * ζ_i) :=
            Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one
              (by rw [norm_mul, hβ_norm t₋, (by fin_cases idx; exact hζ₀_n; exact hζ₁_n), mul_one]) (sub_ne_zero.2 hne_m.symm)).symm)
          have hxp_c : ((if idx = 0 then x₀₊ else x₁₊ : ℝ) : ℂ) = cayleyInv (β_rat t₊ * ζ_i) :=
            Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one
              (by rw [norm_mul, hβ_norm t₊, (by fin_cases idx; exact hζ₀_n; exact hζ₁_n), mul_one]) (sub_ne_zero.2 hne_p.symm)).symm)
          have hval_at : mobiusRot (β_rat t₋) (β_rat t₊) ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) =
              ((if idx = 0 then x₀₊ else x₁₊ : ℝ) : ℂ) := by
            rw [hxm_c, hxp_c]
            have hmul : β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ_i) = β_rat t₊ * ζ_i := by
              have hne : β_rat t₋ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₋]; norm_num)
              calc β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ_i) = β_rat t₊ * ((β_rat t₋)⁻¹ * β_rat t₋) * ζ_i := by ring
                _ = β_rat t₊ * ζ_i := by rw [inv_mul_cancel₀ hne, mul_one]
            rw [hM_val _ hne_m (by rwa [hmul]), hmul]
          rw [← hval_at]
          exact (hM_diff _ (by rw [← hmp_eq]; exact Complex.ofReal_injective.ne hxm_ne)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun w : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ))))
            (𝓝[H] ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ))
            (𝓝 (((a_M - C_M / ((if idx = 0 then x₀₋ else x₁₋) - m_p) : ℝ) : ℂ))) := by
          have hne_c : ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) - (m_p : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hxm_ne)
          have hc : ContinuousAt (fun w : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ))))
              ((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) :=
            continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne_c))
          have hval : (a_M : ℂ) + (C_M : ℂ) * (-1 / (((if idx = 0 then x₀₋ else x₁₋ : ℝ) : ℂ) - (m_p : ℂ))) =
              ((a_M - C_M / ((if idx = 0 then x₀₋ else x₁₋) - m_p) : ℝ) : ℂ) := by push_cast; ring
          rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        have heq := tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hM_eq_inv)) h2
        exact Complex.ofReal_injective heq.symm
      obtain ⟨h0ne, h0eq⟩ := hval_i 0
      obtain ⟨h1ne, h1eq⟩ := hval_i 1
      -- If `m_p < x₁₋ < x₀₋`, then `0 < x₁₋ - m_p < x₀₋ - m_p` ⇒ `a_M - C_M / (x₁₋ - m_p) < a_M - C_M / (x₀₋ - m_p)` ⇒ `x₁₊ < x₀₊`, contradiction!
      -- If `x₁₋ < x₀₋ < m_p`, then `x₁₋ - m_p < x₀₋ - m_p < 0` ⇒ `a_M - C_M / (x₁₋ - m_p) < a_M - C_M / (x₀₋ - m_p)` ⇒ `x₁₊ < x₀₊`, contradiction!
      have h1lt : x₁₋ < m_p := by
        rcases lt_or_gt_of_ne h1ne with h | h; exact h
        exfalso
        have hpos1 : 0 < x₁₋ - m_p := sub_pos.2 h
        have hpos0 : x₁₋ - m_p < x₀₋ - m_p := by linarith
        have hdiv : C_M / (x₀₋ - m_p) < C_M / (x₁₋ - m_p) := div_lt_div_of_pos_left hCM_pos hpos1 hpos0
        linarith
      have hlt0 : m_p < x₀₋ := by
        rcases lt_or_gt_of_ne h0ne with h | h
        · exfalso
          have hneg0 : x₀₋ - m_p < 0 := sub_neg.2 h
          have hneg1 : x₁₋ - m_p < x₀₋ - m_p := by linarith
          have hdiv : C_M / (m_p - x₁₋) < C_M / (m_p - x₀₋) := div_lt_div_of_pos_left hCM_pos (by linarith) (by linarith)
          have h0' : -C_M / (x₀₋ - m_p) = C_M / (m_p - x₀₋) := by rw [← neg_sub m_p x₀₋, div_neg, neg_div, neg_neg]
          have h1' : -C_M / (x₁₋ - m_p) = C_M / (m_p - x₁₋) := by rw [← neg_sub m_p x₁₋, div_neg, neg_div, neg_neg]
          linarith
        · exact h
      exact ⟨h1lt, hlt0⟩
    -- Now compare `a₋` and `a₊` on `H` using `mobius_inversion_H_props hm_btwn.1 hm_btwn.2` + `lift_sub_int_of_isPreconnected`!
    obtain ⟨hInv_conf, _, _, hInv_deriv, hInv_lift, hInv_x1, hInv_x0⟩ := mobius_inversion_H_props hm_btwn.1 hm_btwn.2
    let S_tr : ℂ → ℂ := fun w => ((a_M : ℂ) + (C_M : ℂ) * (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ))) - (x₀₊ : ℂ)) / ((x₁₊ - x₀₊ : ℝ) : ℂ)
    have hStr_H : MapsTo S_tr H H := fun w hw => by
      have hw' : ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) ∈ H := by
        change 0 < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im; simp; exact mul_pos hsc₋ hw
      have hM_in : (a_M : ℂ) + (C_M : ℂ) * (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ))) ∈ H := by
        rw [← hM_eq_inv _ hw']; exact hM_conf.2.mapsTo hw'
      change 0 < ((((a_M : ℂ) + (C_M : ℂ) * (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ))) - (x₀₊ : ℂ)) / ((x₁₊ - x₀₊ : ℝ) : ℂ))).im
      rw [Complex.div_ofReal_im]; simp; exact div_pos hM_in hsc₊
    have hf₋_eq_comp : ∀ w ∈ H, f_aff_of p_cut B_prm t₋ .left x w = f_aff_of p_cut B_prm t₊ .right x (S_tr w) := fun w hw => by
      have hx₀₊_e : radX_of (B_prm, t₊, 0, q₀) (c_pair_of p_cut x, (r_pair_of p_cut x).1) = x₀₊ := by rw [hrp_eq]; exact hradX_eq t₊ 0 ht₊0
      have hx₁₊_e : radX_of (B_prm, t₊, 1, q₁) (c_pair_of p_cut x, (r_pair_of p_cut x).2) = x₁₊ := by rw [hrp_eq]; exact hradX_eq t₊ 1 ht₊1
      have hx₀₋_e : radX_of (B_prm, t₋, 0, q₀) (c_pair_of p_cut x, (r_pair_of p_cut x).1) = x₀₋ := by rw [hrp_eq]; exact hradX_eq t₋ 0 ht₋0
      have hx₁₋_e : radX_of (B_prm, t₋, 1, q₁) (c_pair_of p_cut x, (r_pair_of p_cut x).2) = x₁₋ := by rw [hrp_eq]; exact hradX_eq t₋ 1 ht₋1
      have h1 : f_aff_of p_cut B_prm t₋ .left x w = receiveInverse (β_rat t₋) 1 Ψ₂ (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) := by
        simp [f_aff_of, if_pos hcp_good, hx₀₋_e, hx₁₋_e, hord₋, hP_rec_eq_of, Ψ₂]
      have h2 : f_aff_of p_cut B_prm t₊ .right x (S_tr w) = receiveInverse (β_rat t₊) 1 Ψ₂ (((x₁₊ - x₀₊ : ℝ) : ℂ) * S_tr w + (x₀₊ : ℂ)) := by
        simp [f_aff_of, if_pos hcp_good, hx₀₊_e, hx₁₊_e, hord₊, hP_rec_eq_of, Ψ₂]
      have hw' : ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) ∈ H := by
        change 0 < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im; simp; exact mul_pos hsc₋ hw
      have h3 : ((x₁₊ - x₀₊ : ℝ) : ℂ) * S_tr w + (x₀₊ : ℂ) = mobiusRot (β_rat t₋) (β_rat t₊) (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) := by
        rw [hM_eq_inv _ hw']; dsimp only [S_tr]; field_simp [Complex.ofReal_ne_zero.2 hsc₊.ne']; ring
      rw [h1, h2, h3, hM_eq _ hw']
    let a_pull : ℂ → ℝ := fun w =>
      a_aff_of p_cut B_prm t₊ .right x (S_tr w) - 2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)).arg
    have hlift_pull : Lift H (f_aff_of p_cut B_prm t₋ .left x) a_pull := by
      refine ⟨(ha₊_lift.1.comp (fun w hw => ?_) hStr_H).sub (continuousOn_const.mul (fun w hw => ?_)), fun w hw => ?_⟩
      · have hw' : ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) ∈ H := by
          change 0 < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im; simp; exact mul_pos hsc₋ hw
        have hne : ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := fun h => by
          have := congrArg Complex.im h; simp at this; linarith [show (0 : ℝ) < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im from hw']
        exact ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const) hne))).sub
          continuousAt_const).div_const _)).continuousWithinAt
      · exact ((Complex.continuousAt_arg (Or.inr (by simp; exact (mul_pos hsc₋ hw).ne'))).comp
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const)).continuousWithinAt
      · have hw' : ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) ∈ H := by
          change 0 < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im; simp; exact mul_pos hsc₋ hw
        have hder_Str : HasDerivAt S_tr (((C_M * (x₀₋ - x₁₋) / (x₁₊ - x₀₊) : ℝ) : ℂ) *
            ((((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)) ^ 2)⁻¹) w := by
          have h1 : HasDerivAt (fun v : ℂ => ((x₀₋ - x₁₋ : ℝ) : ℂ) * v + (x₁₋ : ℂ)) ((x₀₋ - x₁₋ : ℝ) : ℂ) w := by
            simpa using ((hasDerivAt_id w).const_mul ((x₀₋ - x₁₋ : ℝ) : ℂ)).add_const (x₁₋ : ℂ)
          have h2 : HasDerivAt (fun z : ℂ => -1 / (z - (m_p : ℂ)))
              (((((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) - (m_p : ℂ)) ^ 2)⁻¹ (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) := by
            rw [← hInv_deriv _ hw']
            exact (hInv_conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw')).hasDerivAt
          have h3 := ((((h2.comp w h1).const_mul (C_M : ℂ)).const_add (a_M : ℂ)).sub_const (x₀₊ : ℂ)).div_const ((x₁₊ - x₀₊ : ℝ) : ℂ)
          convert h3 using 1; push_cast; ring
        have hder_eq : deriv (f_aff_of p_cut B_prm t₋ .left x) w =
            deriv (f_aff_of p_cut B_prm t₊ .right x) (S_tr w) *
            (((C_M * (x₀₋ - x₁₋) / (x₁₊ - x₀₊) : ℝ) : ℂ) *
              ((((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)) ^ 2)⁻¹) := by
          rw [(Filter.eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hw) hf₋_eq_comp).deriv_eq]
          exact ((hf₊_conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hStr_H hw))).hasDerivAt.comp w hder_Str).deriv
        obtain ⟨h1ne, h1arg⟩ := ha₊_lift.2 (S_tr w) (hStr_H hw)
        obtain ⟨h2ne, h2arg⟩ := hInv_lift.2 (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) hw'
        rw [hInv_deriv _ hw'] at h2ne h2arg
        have hcpos : 0 < C_M * (x₀₋ - x₁₋) / (x₁₊ - x₀₊) := by positivity
        rw [hder_eq]
        refine ⟨mul_ne_zero h1ne (mul_ne_zero (Complex.ofReal_ne_zero.2 hcpos.ne') h2ne), ?_⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos,
          Complex.ofReal_mul, Complex.ofReal_mul]
        dsimp only [a_pull]
        rw [sub_eq_add_neg, ← neg_mul, N21_2.cis_add]
        calc (‖deriv (f_aff_of p_cut B_prm t₊ .right x) (S_tr w)‖ : ℂ) *
              ((C_M * (x₀₋ - x₁₋) / (x₁₊ - x₀₊) : ℝ) : ℂ) *
              ‖((((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)) ^ 2)⁻¹‖ *
              (cis (a_aff_of p_cut B_prm t₊ .right x (S_tr w)) *
                cis (-2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)).arg))
            = ((‖deriv (f_aff_of p_cut B_prm t₊ .right x) (S_tr w)‖ : ℂ) * cis (a_aff_of p_cut B_prm t₊ .right x (S_tr w))) *
              (((C_M * (x₀₋ - x₁₋) / (x₁₊ - x₀₊) : ℝ) : ℂ) *
                ((‖((((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)) ^ 2)⁻¹‖ : ℂ) *
                  cis (-2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)).arg))) := by ring
          _ = _ := by rw [h1arg, h2arg]
    obtain ⟨m_glob, hm_glob⟩ := lift_sub_int_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected ha₋_lift hlift_pull
    -- Evaluate the bank limit difference `(M₂ - χ a₋) - (M₂ - χ a₊) = χ (a₊ - a₋)` near BOTH tips `1` (for `a 0`) and `0` (for `a 1`)!
    -- Near `w = 1` (`x₀₋ > m_p`): `2 * arg → 0`, so `a₋ - a₊ → m_glob * fullTurn`, hence `α₋ = α₊ + m_glob * fullTurn`!
    -- Near `w = 0` (`x₁₋ < m_p`): `2 * arg → 2π`, so `a₋ - a₊ → -2π + m_glob * fullTurn`, hence `β₋ = β₊ - 2π + m_glob * fullTurn`!
    have hα₋_eq : α₋ = α₊ + (m_glob : ℝ) * fullTurn := by
      have hS_lim1 : Tendsto S_tr (𝓝[H] (1 : ℂ)) (𝓝[H] (0 : ℂ)) := by
        -- Pick a small off-tip point `u_0 := 1 + ε_0` (`0 < ε_0 < δ0₋`) where `S_tr (u_0) ∈ Ioo 0 δ0₊`!
        exact tendsto_nhdsWithin_iff.2 ⟨by
          have h1 : Tendsto (fun w : ℂ => ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) (𝓝[H] (1 : ℂ)) (𝓝 (x₀₋ : ℂ)) := by
            have := ((continuousAt_const.mul continuousAt_id).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
            simpa [mul_one] using this
          have h2 : Tendsto (fun z : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (z - (m_p : ℂ)))) (𝓝 (x₀₋ : ℂ)) (𝓝 (x₀₊ : ℂ)) := by
            have hne : (x₀₋ : ℂ) - (m_p : ℂ) ≠ 0 := by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hm_btwn.2.ne')
            have hval_c : (a_M : ℂ) + (C_M : ℂ) * (-1 / ((x₀₋ : ℂ) - (m_p : ℂ))) = (x₀₊ : ℂ) := by
              -- From `hM_eq_inv` limit at `x₀₋`:
              have hval_r : a_M - C_M / (x₀₋ - m_p) = x₀₊ := by
                have hlim1 : Tendsto (mobiusRot (β_rat t₋) (β_rat t₊)) (𝓝[H] (x₀₋ : ℂ)) (𝓝 (x₀₊ : ℂ)) := by
                  have hxm_c : (x₀₋ : ℂ) = cayleyInv (β_rat t₋ * ζ₀) :=
                    Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one (by rw [norm_mul, hβ_norm t₋, hζ₀_n, mul_one]) (sub_ne_zero.2 ht₋0.symm)).symm)
                  have hxp_c : (x₀₊ : ℂ) = cayleyInv (β_rat t₊ * ζ₀) :=
                    Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one (by rw [norm_mul, hβ_norm t₊, hζ₀_n, mul_one]) (sub_ne_zero.2 ht₊0.symm)).symm)
                  have hval_at : mobiusRot (β_rat t₋) (β_rat t₊) (x₀₋ : ℂ) = (x₀₊ : ℂ) := by
                    rw [hxm_c, hxp_c]
                    have hmul : β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ₀) = β_rat t₊ * ζ₀ := by
                      have hne' : β_rat t₋ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₋]; norm_num)
                      calc β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ₀) = β_rat t₊ * ((β_rat t₋)⁻¹ * β_rat t₋) * ζ₀ := by ring
                        _ = β_rat t₊ * ζ₀ := by rw [inv_mul_cancel₀ hne', mul_one]
                    rw [hM_val _ ht₋0 (by rwa [hmul]), hmul]
                  rw [← hval_at]
                  exact (hM_diff _ (by rw [← hmp_eq]; exact Complex.ofReal_injective.ne hm_btwn.2.ne')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have hlim2 : Tendsto (fun w : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ)))) (𝓝[H] (x₀₋ : ℂ)) (𝓝 ((a_M - C_M / (x₀₋ - m_p) : ℝ) : ℂ)) := by
                  have hc : ContinuousAt (fun w : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ)))) (x₀₋ : ℂ) :=
                    continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne))
                  have hval' : (a_M : ℂ) + (C_M : ℂ) * (-1 / ((x₀₋ : ℂ) - (m_p : ℂ))) = ((a_M - C_M / (x₀₋ - m_p) : ℝ) : ℂ) := by push_cast; ring
                  rw [← hval']; exact hc.tendsto.mono_left nhdsWithin_le_nhds
                exact Complex.ofReal_injective (tendsto_nhds_unique (hlim1.congr' (eventually_nhdsWithin_of_forall hM_eq_inv)) hlim2).symm
              rw [← hval_r]; push_cast; ring
            rw [← hval_c]
            exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne))).tendsto
          have h3 := ((h2.comp h1).sub tendsto_const_nhds).div_const ((x₁₊ - x₀₊ : ℝ) : ℂ)
          simpa [S_tr] using h3,
          eventually_nhdsWithin_of_forall hStr_H⟩
      -- Pick a real `u₀ ∈ Ioo 1 (1 + δ0₋)` close enough to `1` that `S_tr (u₀ : ℂ) = (u₊ : ℂ)` with `u₊ ∈ Ioo 0 δ0₊`!
      have hS_cont1 : ContinuousAt S_tr (1 : ℂ) := by
        have hne : ((x₀₋ - x₁₋ : ℝ) : ℂ) * 1 + (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := by
          rw [mul_one, show ((x₀₋ - x₁₋ : ℝ) : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = ((x₀₋ - m_p : ℝ) : ℂ) by push_cast; ring]
          exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hm_btwn.2.ne')
        exact ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const) hne))).sub
          continuousAt_const).div_const _))
      have hS1_val : S_tr (1 : ℂ) = 0 := tendsto_nhds_unique (hS_cont1.tendsto.mono_left nhdsWithin_le_nhds) (hS_lim1.mono_right nhdsWithin_le_nhds)
      obtain ⟨δ_t, hδ_t, hδ_t_sub⟩ := Metric.eventually_nhds_iff.1
        ((hS_cont1.tendsto.mono_right (by rw [hS1_val])).eventually (Metric.ball_mem_nhds 0 δ0₊))
      let u_t : ℝ := 1 + min (δ0₋ / 2) (min (δ_t / 2) ((x₀₋ - m_p) / (2 * (x₀₋ - x₁₋))))
      have hut_gt : 1 < u_t := by dsimp [u_t]; linarith [lt_min (half_pos hδ0₋) (lt_min (half_pos hδ_t) (div_pos (sub_pos.2 hm_btwn.2) (by positivity)))]
      have hut_Ioo : u_t ∈ Ioo (1 - δ0₋) (1 + δ0₋) := ⟨by linarith, by dsimp [u_t]; linarith [min_le_left (δ0₋ / 2) (min (δ_t / 2) ((x₀₋ - m_p) / (2 * (x₀₋ - x₁₋))))]⟩
      have hut_mp : m_p < (x₀₋ - x₁₋) * u_t + x₁₋ := by nlinarith [hm_btwn.2]
      have hSu_im : (S_tr (u_t : ℂ)).im = 0 := by
        dsimp only [S_tr]; rw [Complex.div_ofReal_im]; simp [Complex.div_ofReal_im]
      let u₊ : ℝ := (S_tr (u_t : ℂ)).re
      have hSu_eq : S_tr (u_t : ℂ) = (u₊ : ℂ) := Complex.ext rfl (by simpa using hSu_im)
      have hu₊_pos : 0 < u₊ := by
        -- `u_t > 1` ⇒ `(x₀₋ - x₁₋) * u_t + x₁₋ > x₀₋ > m_p` ⇒ `a_M - C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) > x₀₊` ⇒ `u₊ > 0`!
        have hS1_re : (S_tr (1 : ℂ)).re = 0 := by rw [hS1_val]; simp
        have hSu_val : u₊ = (a_M - C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) - x₀₊) / (x₁₊ - x₀₊) := by
          dsimp only [u₊, S_tr]; rw [Complex.div_ofReal_re]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h1 : (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ))).re = -1 / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) := by
            rw [show ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = (((x₀₋ - x₁₋) * u_t + x₁₋ - m_p : ℝ) : ℂ) by push_cast; ring,
              show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [h1]; ring
        have hS1_val' : (0 : ℝ) = (a_M - C_M / (x₀₋ - m_p) - x₀₊) / (x₁₊ - x₀₊) := by
          rw [← hS1_re]; dsimp only [S_tr]; rw [Complex.div_ofReal_re]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h1 : (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * 1 + (x₁₋ : ℂ) - (m_p : ℂ))).re = -1 / (x₀₋ - m_p) := by
            rw [mul_one, show ((x₀₋ - x₁₋ : ℝ) : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = ((x₀₋ - m_p : ℝ) : ℂ) by push_cast; ring,
              show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [h1]; ring
        have hdiv : C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) < C_M / (x₀₋ - m_p) :=
          div_lt_div_of_pos_left hCM_pos (sub_pos.2 hm_btwn.2) (by nlinarith)
        rw [hSu_val]; exact div_pos (by have := (div_eq_zero_iff.1 hS1_val'.symm).resolve_right hsc₊.ne'; linarith) hsc₊
      have hu₊_Ioo : u₊ ∈ Ioo (-δ0₊) δ0₊ := by
        have hd : dist (u_t : ℂ) 1 < δ_t := by
          rw [dist_eq_norm, show (u_t : ℂ) - 1 = ((u_t - 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hut_gt)]
          dsimp [u_t]; linarith [(min_le_right _ _).trans (min_le_left _ _)]
        have h1 := Metric.mem_ball.1 (hδ_t_sub hd)
        rw [hSu_eq, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1; exact h1
      have hS_lim_ut : Tendsto S_tr (𝓝[H] (u_t : ℂ)) (𝓝[H] (u₊ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have hne : ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := by
            rw [show ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = (((x₀₋ - x₁₋) * u_t + x₁₋ - m_p : ℝ) : ℂ) by push_cast; ring]
            exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hut_mp.ne')
          have hc : ContinuousAt S_tr (u_t : ℂ) :=
            ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div
              (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const) hne))).sub
              continuousAt_const).div_const _))
          rw [← hSu_eq]; exact hc.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall hStr_H⟩
      have hL1 := (hbk₀₋ (M₂_of p_cut x) (Or.inl rfl)).2 u_t hut_Ioo hut_gt.ne'
      have hL2 := ((hbk₀₊ (M₂_of p_cut x) (Or.inl rfl)).2 u₊ hu₊_Ioo hu₊_pos.ne').comp hS_lim_ut
      have harg_ut : Tendsto (fun w : ℂ => 2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)).arg) (𝓝[H] (u_t : ℂ)) (𝓝 0) := by
        have hpos : 0 < (x₀₋ - x₁₋) * u_t + x₁₋ - m_p := sub_pos.2 hut_mp
        have hc := continuousAt_const.mul ((Complex.continuousAt_arg (Or.inl (by
          simpa [Complex.add_re, Complex.sub_re, Complex.mul_re] using hpos))).comp
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const))
        have hval : 2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ)).arg = 0 := by
          rw [show ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = (((x₀₋ - x₁₋) * u_t + x₁₋ - m_p : ℝ) : ℂ) by push_cast; ring,
            Complex.arg_ofReal_of_nonneg hpos.le, mul_zero]
        simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hdiff_lim : Tendsto (fun w => (hvalue (M₂_of p_cut x) (f_aff_of p_cut B_prm t₋ .left x w) -
            chi k * a_aff_of p_cut B_prm t₋ .left x w) -
          (hvalue (M₂_of p_cut x) (f_aff_of p_cut B_prm t₊ .right x (S_tr w)) -
            chi k * a_aff_of p_cut B_prm t₊ .right x (S_tr w)))
          (𝓝[H] (u_t : ℂ)) (𝓝 (-(m_glob : ℝ) * fullTurn * chi k)) := by
        have h1 := ((tendsto_const_nhds.mul harg_ut).sub (tendsto_const_nhds (x := (m_glob : ℝ) * fullTurn * chi k)))
        simpa using h1.congr' (eventually_nhdsWithin_of_forall fun w hw => by
          rw [hf₋_eq_comp w hw, hm_glob w hw]; dsimp [a_pull]; ring)
      have heq_l := tendsto_nhds_unique (hL1.sub hL2) hdiff_lim
      simp only [if_neg (not_lt.2 hut_gt.le), if_neg (not_lt.2 hu₊_pos.le)] at heq_l
      have hχne : chi k ≠ 0 := (chi_pos_of_flowing hk).ne'
      have : (α₋ - (α₊ + (m_glob : ℝ) * fullTurn)) * chi k = 0 := by
        dsimp only [α₋, α₊, j₀₋, j₀₊]; linarith
      linarith [(mul_eq_zero.1 this).resolve_right hχne]
    have hβ₋_eq : β₋ = β₊ - 2 * π + (m_glob : ℝ) * fullTurn := by
      -- Symmetric evaluation at a small `u_t ∈ Ioo (-δ1₋) 0` (`(x₀₋ - x₁₋) * u_t + x₁₋ < x₁₋ < m_p`) where `2 * arg → 2π`!
      have hS_cont0 : ContinuousAt S_tr (0 : ℂ) := by
        have hne : ((x₀₋ - x₁₋ : ℝ) : ℂ) * 0 + (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := by
          rw [mul_zero, zero_add, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hm_btwn.1.ne)
        exact ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div
          (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const) hne))).sub
          continuousAt_const).div_const _))
      have hS0_val : S_tr (0 : ℂ) = 1 := by
        have h1 : Tendsto (mobiusRot (β_rat t₋) (β_rat t₊)) (𝓝[H] (x₁₋ : ℂ)) (𝓝 (x₁₊ : ℂ)) := by
          have hxm_c : (x₁₋ : ℂ) = cayleyInv (β_rat t₋ * ζ₁) :=
            Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one (by rw [norm_mul, hβ_norm t₋, hζ₁_n, mul_one]) (sub_ne_zero.2 ht₋1.symm)).symm)
          have hxp_c : (x₁₊ : ℂ) = cayleyInv (β_rat t₊ * ζ₁) :=
            Complex.ext rfl (by simpa using (cayleyInv_im_eq_zero_of_norm_one (by rw [norm_mul, hβ_norm t₊, hζ₁_n, mul_one]) (sub_ne_zero.2 ht₊1.symm)).symm)
          have hval_at : mobiusRot (β_rat t₋) (β_rat t₊) (x₁₋ : ℂ) = (x₁₊ : ℂ) := by
            rw [hxm_c, hxp_c]
            have hmul : β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ₁) = β_rat t₊ * ζ₁ := by
              have hne' : β_rat t₋ ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ_norm t₋]; norm_num)
              calc β_rat t₊ * (β_rat t₋)⁻¹ * (β_rat t₋ * ζ₁) = β_rat t₊ * ((β_rat t₋)⁻¹ * β_rat t₋) * ζ₁ := by ring
                _ = β_rat t₊ * ζ₁ := by rw [inv_mul_cancel₀ hne', mul_one]
            rw [hM_val _ ht₋1 (by rwa [hmul]), hmul]
          rw [← hval_at]
          exact (hM_diff _ (by rw [← hmp_eq]; exact Complex.ofReal_injective.ne hm_btwn.1.ne)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hne : (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hm_btwn.1.ne)
        have h2 : Tendsto (fun w : ℂ => (a_M : ℂ) + (C_M : ℂ) * (-1 / (w - (m_p : ℂ)))) (𝓝[H] (x₁₋ : ℂ))
            (𝓝 ((a_M : ℂ) + (C_M : ℂ) * (-1 / ((x₁₋ : ℂ) - (m_p : ℂ))))) :=
          (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne))).tendsto.mono_left nhdsWithin_le_nhds
        have hval := tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hM_eq_inv)) h2
        dsimp only [S_tr]; rw [mul_zero, zero_add, ← hval]
        field_simp [Complex.ofReal_ne_zero.2 hsc₊.ne']; push_cast; ring
      obtain ⟨δ_t, hδ_t, hδ_t_sub⟩ := Metric.eventually_nhds_iff.1
        ((hS_cont0.tendsto.mono_right (by rw [hS0_val])).eventually (Metric.ball_mem_nhds 1 δ1₊))
      let u_t : ℝ := -min (δ1₋ / 2) (min (δ_t / 2) ((m_p - x₁₋) / (2 * (x₀₋ - x₁₋))))
      have hut_lt : u_t < 0 := by dsimp [u_t]; linarith [lt_min (half_pos hδ1₋) (lt_min (half_pos hδ_t) (div_pos (sub_pos.2 hm_btwn.1) (by positivity)))]
      have hut_Ioo : u_t ∈ Ioo (-δ1₋) δ1₋ := ⟨by dsimp [u_t]; linarith [min_le_left (δ1₋ / 2) (min (δ_t / 2) ((m_p - x₁₋) / (2 * (x₀₋ - x₁₋))))], by linarith⟩
      have hut_mp : (x₀₋ - x₁₋) * u_t + x₁₋ < m_p := by nlinarith [hm_btwn.1]
      have hSu_im : (S_tr (u_t : ℂ)).im = 0 := by dsimp only [S_tr]; rw [Complex.div_ofReal_im]; simp [Complex.div_ofReal_im]
      let u₊ : ℝ := (S_tr (u_t : ℂ)).re
      have hSu_eq : S_tr (u_t : ℂ) = (u₊ : ℂ) := Complex.ext rfl (by simpa using hSu_im)
      have hu₊_lt1 : u₊ < 1 := by
        have hS0_re : (S_tr (0 : ℂ)).re = 1 := by rw [hS0_val]; simp
        have hSu_val : u₊ = (a_M - C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) - x₀₊) / (x₁₊ - x₀₊) := by
          dsimp only [u₊, S_tr]; rw [Complex.div_ofReal_re]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
          have h1 : (-1 / (((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ))).re = -1 / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) := by
            rw [show ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = (((x₀₋ - x₁₋) * u_t + x₁₋ - m_p : ℝ) : ℂ) by push_cast; ring,
              show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [h1]; ring
        have hS0_val' : (1 : ℝ) = (a_M - C_M / (x₁₋ - m_p) - x₀₊) / (x₁₊ - x₀₊) := by
          rw [← hS0_re]; dsimp only [S_tr]; rw [Complex.div_ofReal_re]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, zero_add]
          have h1 : (-1 / ((x₁₋ : ℂ) - (m_p : ℂ))).re = -1 / (x₁₋ - m_p) := by
            rw [← Complex.ofReal_sub, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
          rw [h1]; ring
        have hdiv : C_M / (m_p - ((x₀₋ - x₁₋) * u_t + x₁₋)) < C_M / (m_p - x₁₋) :=
          div_lt_div_of_pos_left hCM_pos (sub_pos.2 hm_btwn.1) (by nlinarith)
        have h1' : -C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) = C_M / (m_p - ((x₀₋ - x₁₋) * u_t + x₁₋)) := by
          rw [← neg_sub m_p _, div_neg, neg_div, neg_neg]
        have h2' : -C_M / (x₁₋ - m_p) = C_M / (m_p - x₁₋) := by rw [← neg_sub m_p x₁₋, div_neg, neg_div, neg_neg]
        rw [hSu_val, lt_iff_sub_neg, show (a_M - C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) - x₀₊) / (x₁₊ - x₀₊) - 1 =
            ((a_M - C_M / ((x₀₋ - x₁₋) * u_t + x₁₋ - m_p) - x₀₊) - (a_M - C_M / (x₁₋ - m_p) - x₀₊)) / (x₁₊ - x₀₊) by
          conv_lhs => rw [hS0_val']; rw [sub_div]]
        exact div_neg_of_neg_of_pos (by linarith) hsc₊
      have hu₊_Ioo : u₊ ∈ Ioo (1 - δ1₊) (1 + δ1₊) := by
        have hd : dist (u_t : ℂ) 0 < δ_t := by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hut_lt]
          dsimp [u_t]; linarith [(min_le_right _ _).trans (min_le_left _ _)]
        have h1 := Metric.mem_ball.1 (hδ_t_sub hd)
        rw [hSu_eq, dist_eq_norm, show (u₊ : ℂ) - 1 = ((u₊ - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hS_lim_ut : Tendsto S_tr (𝓝[H] (u_t : ℂ)) (𝓝[H] (u₊ : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          have hne : ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) ≠ 0 := by
            rw [show ((x₀₋ - x₁₋ : ℝ) : ℂ) * (u_t : ℂ) + (x₁₋ : ℂ) - (m_p : ℂ) = (((x₀₋ - x₁₋) * u_t + x₁₋ - m_p : ℝ) : ℂ) by push_cast; ring]
            exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hut_mp.ne)
          have hc : ContinuousAt S_tr (u_t : ℂ) :=
            ((((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.div
              (((continuousAt_const.mul continuousAt_id).add continuousAt_const).sub continuousAt_const) hne))).sub
              continuousAt_const).div_const _))
          rw [← hSu_eq]; exact hc.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall hStr_H⟩
      have hL1 := (hbk₁₋ (M₂_of p_cut x) (Or.inl rfl)).2 u_t hut_Ioo hut_lt.ne
      have hL2 := ((hbk₁₊ (M₂_of p_cut x) (Or.inl rfl)).2 u₊ hu₊_Ioo hu₊_lt1.ne).comp hS_lim_ut
      have harg_ut : Tendsto (fun w : ℂ => 2 * (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ) - (m_p : ℂ)).arg) (𝓝[H] (u_t : ℂ)) (𝓝 (2 * π)) := by
        have hlin_lim : Tendsto (fun w : ℂ => ((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)) (𝓝[H] (u_t : ℂ))
            (𝓝[H] (((x₀₋ - x₁₋) * u_t + x₁₋ : ℝ) : ℂ)) :=
          tendsto_nhdsWithin_iff.2 ⟨((continuousAt_const.mul continuousAt_id).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds |> fun h => by
            simpa using h, eventually_nhdsWithin_of_forall fun w hw => by
            change 0 < (((x₀₋ - x₁₋ : ℝ) : ℂ) * w + (x₁₋ : ℂ)).im; simp; exact mul_pos hsc₋ hw⟩
        have hInv_at := (mobius_inversion_H_props hut_mp hm_btwn.2).2.2.2.2.2.1
        exact hInv_at.comp hlin_lim
      have hdiff_lim : Tendsto (fun w => (hvalue (M₂_of p_cut x) (f_aff_of p_cut B_prm t₋ .left x w) -
            chi k * a_aff_of p_cut B_prm t₋ .left x w) -
          (hvalue (M₂_of p_cut x) (f_aff_of p_cut B_prm t₊ .right x (S_tr w)) -
            chi k * a_aff_of p_cut B_prm t₊ .right x (S_tr w)))
          (𝓝[H] (u_t : ℂ)) (𝓝 ((2 * π - (m_glob : ℝ) * fullTurn) * chi k)) := by
        have h1 := ((tendsto_const_nhds.mul harg_ut).sub (tendsto_const_nhds (x := (m_glob : ℝ) * fullTurn * chi k)))
        have hval : chi k * (2 * π) - (m_glob : ℝ) * fullTurn * chi k = (2 * π - (m_glob : ℝ) * fullTurn) * chi k := by ring
        rw [hval] at h1
        exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw => by
          rw [hf₋_eq_comp w hw, hm_glob w hw]; dsimp [a_pull]; ring)
      have heq_l := tendsto_nhds_unique (hL1.sub hL2) hdiff_lim
      simp only [if_pos hut_lt, if_pos hu₊_lt1] at heq_l
      have hχne : chi k ≠ 0 := (chi_pos_of_flowing hk).ne'
      have : (β₋ - (β₊ - 2 * π + (m_glob : ℝ) * fullTurn)) * chi k = 0 := by
        dsimp only [β₋, β₊, j₁₋, j₁₊]; linarith
      linarith [(mul_eq_zero.1 this).resolve_right hχne]
    dsimp only [Δ₊, Δ₋]; rw [hα₋_eq, hβ₋_eq]; ring
  -- Step 4: Exhaustive trichotomy on `Δ₊` vs `-π * chi k`!
  -- Helper for BOTH active cases (Case 1 `Δ₊ > -πχ` on `P₊` with `e = .right`, Case 2 `Δ₋ > -πχ` on `P₋` with `e = .left`):
  have hactive_close : ∀ (t_rot : ℚ) (e_side : Side) (j₀_e j₁_e : ℤ),
      let gx : ℝ := if e_side = .right then 0 else 1
      let gy : ℝ := if e_side = .right then 1 else 0
      let α_e : ℝ := θ 0 + (j₀_e : ℝ) * fullTurn
      let β_e : ℝ := θ 1 + (j₁_e : ℝ) * fullTurn
      let g_e := mkTwoGatePair k gx gy α_e β_e
      -π * chi k < e_side.sign * g_e.height k →
      β_rat t_rot * ζ₀ ≠ 1 → β_rat t_rot * ζ₁ ≠ 1 →
      (if e_side = .right then
        (Complex.I * ((1 + β_rat t_rot * ζ₀) / (1 - β_rat t_rot * ζ₀))).re <
          (Complex.I * ((1 + β_rat t_rot * ζ₁) / (1 - β_rat t_rot * ζ₁))).re
       else
        (Complex.I * ((1 + β_rat t_rot * ζ₁) / (1 - β_rat t_rot * ζ₁))).re <
          (Complex.I * ((1 + β_rat t_rot * ζ₀) / (1 - β_rat t_rot * ζ₀))).re) →
      (a 0).rule (a 1) k s t := by
    intro t_rot e_side j₀_e j₁_e gx gy α_e β_e g_e hΔ_act ht_0 ht_1 hord_e
    -- Construct the normalized chart `f_e : H → U₂` mapping `gx ↦ tip₀`, `gy ↦ tip₁`!
    let x₀_e : ℝ := (Complex.I * ((1 + β_rat t_rot * ζ₀) / (1 - β_rat t_rot * ζ₀))).re
    let x₁_e : ℝ := (Complex.I * ((1 + β_rat t_rot * ζ₁) / (1 - β_rat t_rot * ζ₁))).re
    let sc_e : ℝ := if e_side = .right then x₁_e - x₀_e else x₀_e - x₁_e
    let sh_e : ℝ := if e_side = .right then x₀_e else x₁_e
    have hsc_e : 0 < sc_e := by dsimp only [sc_e]; split_ifs with h <;> simp only [h, ↓reduceIte] at hord_e <;> linarith
    let f_e : ℂ → ℂ := fun w => receiveInverse (β_rat t_rot) 1 Ψ₂ ((sc_e : ℂ) * w + (sh_e : ℂ))
    have hf_e_conf : IsConformalBijection f_e H U₂ := by
      have haff : IsConformalBijection (fun w : ℂ => (sc_e : ℂ) * w + (sh_e : ℂ)) H H :=
        ⟨(differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _),
         ⟨fun w hw => by change 0 < ((sc_e : ℂ) * w + (sh_e : ℂ)).im; simp; exact mul_pos hsc_e hw,
          fun w₁ _ w₂ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hsc_e.ne') (add_right_cancel h),
          fun w hw => ⟨(w - (sh_e : ℂ)) / (sc_e : ℂ), by
            change 0 < ((w - (sh_e : ℂ)) / (sc_e : ℂ)).im
            rw [Complex.div_ofReal_im]; simp; exact div_pos hw hsc_e,
            by field_simp [Complex.ofReal_ne_zero.2 hsc_e.ne']; ring⟩⟩⟩
      exact (receiveInverse_conformal hΨ₂ (hβ_norm t_rot) (by simp)).comp haff
    -- Pull back the compact sub-arcs `(a 0) '' Icc q₀ s'` and `(a 1) '' Icc q₁ t'` into `Hbar`!
    let f_e_inv : ℂ → ℂ := Function.invFunOn f_e H
    let K₀ : Set ℂ := insert (0 : ℂ) ((fun w => f_e_inv w - (gx : ℂ)) '' ((a 0).pos '' Ioc (q₀ : ℝ) s'))
    let K₁ : Set ℂ := insert (0 : ℂ) ((fun w => f_e_inv w - (gy : ℂ)) '' ((a 1).pos '' Ioc (q₁ : ℝ) t'))
    have hK₀_cpt : IsCompact K₀ := by
      -- Image of compact `[q₀, s']` under continuous extension `q₀ ↦ 0`, `u > q₀ ↦ f_e_inv (a₀.pos u) - gx`!
      let φ₀ : ℝ → ℂ := fun u => if u ≤ (q₀ : ℝ) then 0 else f_e_inv ((a 0).pos u) - (gx : ℂ)
      have hφ₀_cont : ContinuousOn φ₀ (Icc (q₀ : ℝ) s') :=
        continuousOn_pullback_arc_of_tip_limit hcont₀ hf_e_conf hU_sub hq₀s hss'
      have hK₀_eq : K₀ = φ₀ '' Icc (q₀ : ℝ) s' := by
        ext w; simp only [K₀, mem_insert_iff, mem_image, mem_Ioc, mem_Icc, φ₀]
        constructor
        · rintro (rfl | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
          · exact ⟨q₀, ⟨le_rfl, hq₀s.le.trans hss'.le⟩, if_pos le_rfl⟩
          · exact ⟨u, ⟨hu.1.le, hu.2⟩, if_neg (not_le.2 hu.1)⟩
        · rintro ⟨u, hu, rfl⟩
          rcases eq_or_lt_of_le hu.1 with rfl | hgt
          · left; exact (if_pos le_rfl).symm
          · right; exact ⟨(a 0).pos u, ⟨u, ⟨hgt, hu.2⟩, rfl⟩, (if_neg (not_le.2 hgt)).symm⟩
      rw [hK₀_eq]; exact isCompact_Icc.image_of_continuousOn hφ₀_cont
    have hK₁_cpt : IsCompact K₁ := by
      let φ₁ : ℝ → ℂ := fun u => if u ≤ (q₁ : ℝ) then 0 else f_e_inv ((a 1).pos u) - (gy : ℂ)
      have hφ₁_cont : ContinuousOn φ₁ (Icc (q₁ : ℝ) t') :=
        continuousOn_pullback_arc_of_tip_limit hcont₁ hf_e_conf hU_sub hq₁t htt'
      have hK₁_eq : K₁ = φ₁ '' Icc (q₁ : ℝ) t' := by
        ext w; simp only [K₁, mem_insert_iff, mem_image, mem_Ioc, mem_Icc, φ₁]
        constructor
        · rintro (rfl | ⟨_, ⟨u, hu, rfl⟩, rfl⟩)
          · exact ⟨q₁, ⟨le_rfl, hq₁t.le.trans htt'.le⟩, if_pos le_rfl⟩
          · exact ⟨u, ⟨hu.1.le, hu.2⟩, if_neg (not_le.2 hu.1)⟩
        · rintro ⟨u, hu, rfl⟩
          rcases eq_or_lt_of_le hu.1 with rfl | hgt
          · left; exact (if_pos le_rfl).symm
          · right; exact ⟨(a 1).pos u, ⟨u, ⟨hgt, hu.2⟩, rfl⟩, (if_neg (not_le.2 hgt)).symm⟩
      rw [hK₁_eq]; exact isCompact_Icc.image_of_continuousOn hφ₁_cont
    have hK₀_H : K₀ ⊆ Hbar := by
      rintro w (rfl | ⟨y, ⟨u, hu, rfl⟩, rfl⟩)
      · simp [Hbar]
      · have hyH : f_e_inv ((a 0).pos u) ∈ H :=
          Function.invFunOn_mem (hf_e_conf.2.surjOn (hU_sub (Or.inl ⟨u, hu, rfl⟩)))
        change 0 ≤ (f_e_inv ((a 0).pos u) - (gx : ℂ)).im; simp; exact hyH.le
    have hK₁_H : K₁ ⊆ Hbar := by
      rintro w (rfl | ⟨y, ⟨u, hu, rfl⟩, rfl⟩)
      · simp [Hbar]
      · have hyH : f_e_inv ((a 1).pos u) ∈ H :=
          Function.invFunOn_mem (hf_e_conf.2.surjOn (hU_sub (Or.inr ⟨u, hu, rfl⟩)))
        change 0 ≤ (f_e_inv ((a 1).pos u) - (gy : ℂ)).im; simp; exact hyH.le
    have hK₀_base : ∀ w ∈ K₀, w.im = 0 → w.re ∈ Ioo (-(1 / 16 : ℝ)) (1 / 16) := by
      rintro w (rfl | ⟨y, ⟨u, hu, rfl⟩, rfl⟩) him
      · norm_num
      · have hyH : f_e_inv ((a 0).pos u) ∈ H :=
          Function.invFunOn_mem (hf_e_conf.2.surjOn (hU_sub (Or.inl ⟨u, hu, rfl⟩)))
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
        exact absurd him (ne_of_gt hyH)
    have hK₁_base : ∀ w ∈ K₁, w.im = 0 → w.re ∈ Ioo (-(1 / 16 : ℝ)) (1 / 16) := by
      rintro w (rfl | ⟨y, ⟨u, hu, rfl⟩, rfl⟩) him
      · norm_num
      · have hyH : f_e_inv ((a 1).pos u) ∈ H :=
          Function.invFunOn_mem (hf_e_conf.2.surjOn (hU_sub (Or.inr ⟨u, hu, rfl⟩)))
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
        exact absurd him (ne_of_gt hyH)
    let r₁_q : ℚ := 1 / 16
    have hr₁_pos : 0 < (r₁_q : ℝ) := by norm_num [r₁_q]
    obtain ⟨c₀, m_0, h_0, ρ_0, R_0, S_0, hm0_nn, hh0_p, hN₀_v, hN₀_fl, hK₀_in⟩ :=
      exists_rational_flared_nest hK₀_cpt hK₀_H (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos hK₀_base
    obtain ⟨c₁, m_1, h_1, ρ_1, R_1, S_1, hm1_nn, hh1_p, hN₁_v, hN₁_fl, hK₁_in⟩ :=
      exists_rational_flared_nest hK₁_cpt hK₁_H (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos hK₁_base
    -- Choose rational horseshoe box `(l_box, r_box, ε, h_top)` containing both `N₀.middle.inside + gx` and `N₁.middle.inside + gy`!
    let N₀ := mkFlared (c₀, m_0, h_0, ρ_0, R_0, S_0)
    let N₁ := mkFlared (c₁, m_1, h_1, ρ_1, R_1, S_1)
    have hR0_pos : 0 < (R_0 : ℝ) := by linarith [hN₀_v.2.2.2.1.1, hN₀_v.2.2.2.1.2.1]
    have hR1_pos : 0 < (R_1 : ℝ) := by linarith [hN₁_v.2.2.2.1.1, hN₁_v.2.2.2.1.2.1]
    have hflat0 : |(c₀ : ℝ)| + (R_0 : ℝ) < (r₁_q : ℝ) := by
      have hsub := hN₀_fl
      have h1 : (c₀ : ℝ) - (R_0 : ℝ) > -(r₁_q : ℝ) := by
        have := hsub ⟨by linarith [hN₀_v.2.2.2.2.1], by linarith [hN₀_v.2.2.2.2.2.1]⟩
        linarith [this.1]
      have h2 : (c₀ : ℝ) + (R_0 : ℝ) < (r₁_q : ℝ) := by
        have := hsub ⟨by linarith [hN₀_v.2.2.2.2.1], by linarith [hN₀_v.2.2.2.2.2.1]⟩
        linarith [this.2]
      rw [abs_lt] at *
      have : |(c₀ : ℝ)| < (r₁_q : ℝ) - (R_0 : ℝ) := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    have hflat1 : |(c₁ : ℝ)| + (R_1 : ℝ) < (r₁_q : ℝ) := by
      have hsub := hN₁_fl
      have h1 : (c₁ : ℝ) - (R_1 : ℝ) > -(r₁_q : ℝ) := by
        have := hsub ⟨by linarith [hN₁_v.2.2.2.2.1], by linarith [hN₁_v.2.2.2.2.2.1]⟩
        linarith [this.1]
      have h2 : (c₁ : ℝ) + (R_1 : ℝ) < (r₁_q : ℝ) := by
        have := hsub ⟨by linarith [hN₁_v.2.2.2.2.1], by linarith [hN₁_v.2.2.2.2.2.1]⟩
        linarith [this.2]
      have : |(c₁ : ℝ)| < (r₁_q : ℝ) - (R_1 : ℝ) := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨hN₀_bdd, hN₀_im⟩ := flaredNest_middle_bounded_and_im_gt hm0_nn hh0_p hR0_pos hflat0
    obtain ⟨hN₁_bdd, hN₁_im⟩ := flaredNest_middle_bounded_and_im_gt hm1_nn hh1_p hR1_pos hflat1
    obtain ⟨M_box, hM_box⟩ := (hN₀_bdd.union hN₁_bdd).subset_closedBall (0 : ℂ)
    obtain ⟨B_q, hBq⟩ := exists_rat_gt (max (|M_box| + 4) 4)
    let δ_im0 := (h_0 : ℝ) * ((r₁_q : ℝ) - (|(c₀ : ℝ)| + (R_0 : ℝ))) / ((m_0 : ℝ) * (R_0 : ℝ) + (h_0 : ℝ))
    let δ_im1 := (h_1 : ℝ) * ((r₁_q : ℝ) - (|(c₁ : ℝ)| + (R_1 : ℝ))) / ((m_1 : ℝ) * (R_1 : ℝ) + (h_1 : ℝ))
    have hδ_im0 : 0 < δ_im0 := div_pos (mul_pos hh0_p (sub_pos.2 hflat0)) (by positivity)
    have hδ_im1 : 0 < δ_im1 := div_pos (mul_pos hh1_p (sub_pos.2 hflat1)) (by positivity)
    obtain ⟨ε_q, hεq0, hεq1⟩ := exists_rat_btwn (show (0 : ℝ) < min (r₁_q / 2 : ℝ) (min δ_im0 δ_im1) by
      exact lt_min (by positivity) (lt_min hδ_im0 hδ_im1))
    let T_e : ActivePrm := ((m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t_rot, e_side, (j₀_e, j₁_e),
      (r₁_q, -B_q, B_q, ε_q, B_q), ((c₀, m_0, h_0, ρ_0, R_0, S_0), (c₁, m_1, h_1, ρ_1, R_1, S_1)))
    have hN₀_eq : mkFlared T_e.2.2.2.2.2.2.2.2.1 = N₀ := rfl
    have hN₁_eq : mkFlared T_e.2.2.2.2.2.2.2.2.2 = N₁ := rfl
    have hmaps₀_hs : MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside)
        (horseshoeSet gx gy (r₁_q : ℝ) (-B_q : ℝ) (B_q : ℝ) (ε_q : ℝ) (B_q : ℝ)) := fun w hw => by
      have hw' : w ∈ points (N4_6FlaredNest.flaredNest (c₀ : ℝ) (m_0 : ℝ) (h_0 : ℝ) (ρ_0 : ℝ) (R_0 : ℝ) (S_0 : ℝ) hm0_nn hh0_p).middle.inside := by
        simpa [N₀, mkFlared, hm0_nn, hh0_p] using hw
      by_cases hball : ‖w‖ < (r₁_q : ℝ)
      · left; left; exact ⟨by simpa using (N4_1.inside_le_hWin hN₀_v.2.1) hw',
          by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩
      · right
        have hwm : ‖w‖ ≤ M_box := by simpa [Metric.mem_closedBall, dist_zero_right] using hM_box (Or.inl hw')
        have hre_le : |(w + (gx : ℂ)).re| < (B_q : ℝ) := by
          have : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
          have hgx_le : |gx| ≤ 1 := by dsimp [gx]; split_ifs <;> norm_num
          have hBq_gt : (B_q : ℝ) > |M_box| + 4 := lt_of_le_of_lt (le_max_left _ _) hBq
          rw [Complex.add_re, Complex.ofReal_re, abs_lt]; constructor <;> linarith [abs_le.1 this, abs_le.1 hgx_le, le_abs_self M_box]
        have him_gt : (ε_q : ℝ) < (w + (gx : ℂ)).im := by
          have hge := hN₀_im w hw' (not_lt.1 hball)
          simpa using lt_of_lt_of_le (hεq1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hge
        have him_lt : (w + (gx : ℂ)).im < (B_q : ℝ) := by
          have : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          have hBq_gt : (B_q : ℝ) > |M_box| + 4 := lt_of_le_of_lt (le_max_left _ _) hBq
          simpa using lt_of_le_of_lt ((le_abs_self w.im).trans (this.trans hwm)) (by linarith [le_abs_self M_box])
        exact ⟨⟨(abs_lt.1 hre_le).1, (abs_lt.1 hre_le).2⟩, ⟨him_gt, him_lt⟩⟩
    have hmaps₁_hs : MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside)
        (horseshoeSet gx gy (r₁_q : ℝ) (-B_q : ℝ) (B_q : ℝ) (ε_q : ℝ) (B_q : ℝ)) := fun w hw => by
      have hw' : w ∈ points (N4_6FlaredNest.flaredNest (c₁ : ℝ) (m_1 : ℝ) (h_1 : ℝ) (ρ_1 : ℝ) (R_1 : ℝ) (S_1 : ℝ) hm1_nn hh1_p).middle.inside := by
        simpa [N₁, mkFlared, hm1_nn, hh1_p] using hw
      by_cases hball : ‖w‖ < (r₁_q : ℝ)
      · left; right; exact ⟨by simpa using (N4_1.inside_le_hWin hN₁_v.2.1) hw',
          by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩
      · right
        have hwm : ‖w‖ ≤ M_box := by simpa [Metric.mem_closedBall, dist_zero_right] using hM_box (Or.inr hw')
        have hre_le : |(w + (gy : ℂ)).re| < (B_q : ℝ) := by
          have : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
          have hgy_le : |gy| ≤ 1 := by dsimp [gy]; split_ifs <;> norm_num
          have hBq_gt : (B_q : ℝ) > |M_box| + 4 := lt_of_le_of_lt (le_max_left _ _) hBq
          rw [Complex.add_re, Complex.ofReal_re, abs_lt]; constructor <;> linarith [abs_le.1 this, abs_le.1 hgy_le, le_abs_self M_box]
        have him_gt : (ε_q : ℝ) < (w + (gy : ℂ)).im := by
          have hge := hN₁_im w hw' (not_lt.1 hball)
          simpa using lt_of_lt_of_le (hεq1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hge
        have him_lt : (w + (gy : ℂ)).im < (B_q : ℝ) := by
          have : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
          have hBq_gt : (B_q : ℝ) > |M_box| + 4 := lt_of_le_of_lt (le_max_left _ _) hBq
          simpa using lt_of_le_of_lt ((le_abs_self w.im).trans (this.trans hwm)) (by linarith [le_abs_self M_box])
        exact ⟨⟨(abs_lt.1 hre_le).1, (abs_lt.1 hre_le).2⟩, ⟨him_gt, him_lt⟩⟩
    have hact_T := hact T_e hrb hBU ha_B hr₁_pos (by norm_num [r₁_q]) hεq0
      (hεq1.trans_le ((min_le_left _ _).trans (by norm_num [r₁_q])))
      (hεq1.trans_le ((min_le_left _ _).trans (by linarith [le_max_right (|M_box| + 4) 4, hBq])))
      (by dsimp [gx]; split_ifs <;> constructor <;> linarith [le_max_right (|M_box| + 4) 4, hBq])
      (by dsimp [gy]; split_ifs <;> constructor <;> linarith [le_max_right (|M_box| + 4) 4, hBq])
      (by simp [mkFlared, N₀, hm0_nn, hh0_p]; exact hN₀_v)
      (by simp [mkFlared, N₁, hm1_nn, hh1_p]; exact hN₁_v)
      (by simp [mkFlared, N₀, hm0_nn, hh0_p]; exact hN₀_fl)
      (by simp [mkFlared, N₁, hm1_nn, hh1_p]; exact hN₁_fl)
      hmaps₀_hs hmaps₁_hs (by simpa [T_e, g_e] using hΔ_act)
    -- Verify `C_e.fits A₂`, `ZBAdmissible A₂`, and `C_e.matched k (g_e.steps.word k 0 0) (hvalue (M₂ x))` via
    -- `corridor_matched_of_bounded_bank_limits`, then identify the physical curves with `(c₀, c₁)` and push forward
    -- via `exists_gateChart_on_ball_in_H` + `gateChart_carries_of_reparam` + `gateChart_carries_rule`!
    let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
    have hA₂_green : Greenian A₂ :=
      greenian_of_subset_translate_outside (hreg₀.2.2.1 m₀) ⟨a_pt, ((connectedComponentIn_subset _ _).trans (fun _ h => ⟨hBU h.1, h.2⟩)) ha_U₂⟩
        (fun w hw => ⟨w - z 0, by
          have h1 := (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1 hw
          exact fun hm => h1.2 ⟨h1.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hm⟩)⟩, by ring⟩)
    have hA₂_adm : ZBAdmissible A₂ := hA₂_green.2
    let C_e := mkHorseshoeCorridor gx gy (r₁_q : ℝ) (-B_q : ℝ) (B_q : ℝ) (ε_q : ℝ) (B_q : ℝ) (f_act T_e x) (a_act T_e x)
    have hCe_fits : C_e.fits A₂ :=
      mkHorseshoeCorridor_fits hA₂_green
        (by cases e_side <;> norm_num [gx, gy]) hr₁_pos hεq0
        (hεq1.trans_le ((min_le_left _ _).trans (by norm_num [r₁_q])))
        (hεq1.trans_le ((min_le_left _ _).trans (by linarith [le_max_right (|M_box| + 4) 4, hBq])))
        (by dsimp [gx]; split_ifs <;> constructor <;> linarith [le_max_right (|M_box| + 4) 4, hBq])
        (by dsimp [gy]; split_ifs <;> constructor <;> linarith [le_max_right (|M_box| + 4) 4, hBq])
        (hf_e_conf.1.mono fun _ hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hεq0) h3.2.1)
        (hf_e_conf.2.injOn.mono fun _ hw => by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hεq0) h3.2.1)
        (fun w hw => ((connectedComponentIn_subset _ _).trans (fun _ h => ⟨hBU h.1, h.2⟩))
          (hf_e_conf.2.mapsTo (by rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans (half_pos hεq0) h3.2.1)))
        (ha_lift_of_act T_e x)
        (hbdry_avoid_of_slitBall hf_e_conf hU₂_open)
    have hCe_match : C_e.matched k (g_e.steps.word k 0 0) (hvalue (M₂_act T_e x)) :=
      corridor_matched_of_bounded_bank_limits hr₁_pos hεq0 hCe_fits
        (hGM₂_act_harm T_e x) (harmonic_mean_word (g_e.steps.word k 0 0) k)
        (hbdd_bank_at_tip₀ T_e x hj₀₊) (hbdd_bank_at_tip₁ T_e x hj₁₊)
        (hlim_bank_at_tip₀ T_e x hj₀₊) (hlim_bank_at_tip₁ T_e x hj₁₊)
    have hrule_v := hact_T hCe_fits hA₂_adm hCe_match
    -- Choose rational truncation parameters `σ₁, σ₂ ∈ (0, 1]` covering the contact point `z_hit = f_e_inv (a₀.pos s)`
    -- inside `N₀.inner.inside + gx` and `N₁.inner.inside + gy` (`hK₀_in`, `hK₁_in`)!
    let z_hit := f_e_inv ((a 0).pos s)
    have hz_hit_H : z_hit ∈ H := Function.invFunOn_mem (hf_e_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))
    obtain ⟨r_cap, hr_cap, hball_H⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z_hit hz_hit_H
    obtain ⟨C_gate, hC_good, hC_cap, hC_map⟩ := exists_gateChart_on_ball_in_H hΨ₂
      ((connectedComponentIn_subset _ _).trans (diff_subset.trans (subset_closure.trans hclB_U)))
      (hβ_norm t_rot) (by simp) hr_cap hball_H
    -- Identify the turn-graph curves `c₀, c₁` with the pulled-back physical curves `f_e_inv ∘ a₀`, `f_e_inv ∘ a₁`,
    -- apply `hrule_v`, verify `C_gate.carries` via `gateChart_carries_of_reparam`, and conclude via `gateChart_carries_rule`!
    obtain ⟨σ₁, σ₂, hσ₁0, hσ₁1, hσ₂0, hσ₂1, hinj_v0, hinj_v1, T_v, s_v, t_v, hga0, hga1, hfa_v, hCa0, hCa1⟩ :=
      identify_pulled_curves_and_carries hk hfa hC_good hC_cap hC_map hK₀_in hK₁_in hCe_fits
    exact gateChart_carries_rule hk hfa hC_good hCa0 hCa1
      (hrule_v σ₁ σ₂ hσ₁0 hσ₁1 hσ₂0 hσ₂1 hinj_v0 hinj_v1 T_v s_v t_v hga0 hga1 hfa_v)
  rcases lt_trichotomy (-π * chi k) Δ₊ with hgt | heq | hlt
  · -- **Case 1 (`Δ₊ > -π * chi k`)**: active regime on `P₊` (`e = .right`)!
    exact hactive_close t₊ .right j₀₊ j₁₊
      (by simpa [Side.sign, GatePair.height, mkTwoGatePair, α₊, β₊, Δ₊] using hgt)
      ht₊0 ht₊1 (by simpa using hord₊)
  · -- **Case 3 (`Δ₊ = -π * chi k`, hence `Δ₋ = -π * chi k` too!)**:
    -- Grow `a 0` past `s` to rational `q₀_post ∈ Ioo s s'`; by `hfa.2.2.2.2.2`, `(a 1)` stays disjoint from
    -- `a₀([q₀, q₀_post])` before `t` and lands strictly inside the open slit `a₀(Ioo q₀ q₀_post)` with critical
    -- weight `-π * chi k / lam k - 2` on BOTH banks → direct contradiction with `hcr T_cr`!
    obtain ⟨q₀_post, hsq₀, hq₀s'⟩ := exists_rat_btwn hss'
    have hdisj_post : Disjoint ((a 1).pos '' Ico (q₁ : ℝ) t) ((a 0).pos '' Icc (q₀ : ℝ) (q₀_post : ℝ)) := by
      refine Set.disjoint_left.2 fun w h1 h0 => ?_
      obtain ⟨u₁, hu₁, rfl⟩ := h1
      obtain ⟨u₀, hu₀, heq0⟩ := h0
      exact Set.disjoint_left.1 hfa.2.2.2.2.2
        ⟨u₁, ⟨hI₁ ⟨hu₁.1, hu₁.2.le.trans htt'.le⟩, hu₁.2⟩, rfl⟩
        ⟨u₀, ⟨hI₀ ⟨hu₀.1, hu₀.2.trans hq₀s'.le⟩, hu₀.2.trans (hq₀s'.le.trans hs'T)⟩, heq0⟩
    have hhit_interior : (a 1).pos t ≠ (a 0).pos (q₀ : ℝ) ∧ (a 1).pos t ≠ (a 0).pos (q₀_post : ℝ) := by
      rw [← hfa.2.2.2.2.1]
      exact ⟨fun h => hq₀s.ne' (hinj₀ ⟨hq₀s.le, hss'.le⟩ ⟨le_rfl, hq₀s.le.trans hss'.le⟩ h),
             fun h => hsq₀.ne (hinj₀ ⟨hq₀s.le, hss'.le⟩ ⟨hq₀s.le.trans hsq₀.le, hq₀s'.le⟩ h)⟩
    -- Build the post-contact 2-slit domain `U₂_post` around `(a 1).pos '' Ioc q₁ t` and apply `hcr T_cr`!
    let U₂_post := connectedComponentIn (B_big \ ((a 0).earlier (q₀_post : ℝ) ∪ (a 1).earlier (q₁ : ℝ))) ((a 1).pos ((q₁ + t) / 2))
    obtain ⟨side_hit, x₁_q, r₁_q, l_q, r_q, ε_q, h_q, c₁, m_1, h_1, ρ_1, R_1, S_1, hm1_nn, hh1_p,
        hx₁_p, hr₁_p, h2r₁, hε_p, hεr, hεh, h0_box, hy_box, hN₁_v, hN₁_fl, hN₁_obs,
        hCcr_fits, hA₂p_adm, hCcr_match, u_hit, hu_hit, y_hit, hy_side, hc_hit, hc_cl, hc_half⟩ :=
      critical_bank_landing_witness hk hfa hrb hBU ha_B hsq₀ hq₀s' hdisj_post hhit_interior heq
    let T_cr : CritPrm := ((m₀, m₁), (q₀_post, q₁), ((cx, cy), rq), (ax, ay), t₊, side_hit,
      (x₁_q, r₁_q, l_q, r_q, ε_q, h_q), (c₁, m_1, h_1, ρ_1, R_1, S_1))
    exact False.elim (hcr T_cr hrb hBU ha_B hx₁_p hr₁_p h2r₁ hε_p hεr hεh h0_box hy_box
      (by simp [mkFlared, T_cr, hm1_nn, hh1_p]; exact hN₁_v)
      (by simp [mkFlared, T_cr, hm1_nn, hh1_p]; exact hN₁_fl)
      hN₁_obs hCcr_fits hA₂p_adm hCcr_match
      ⟨u_hit, hu_hit, y_hit, hy_side, hc_hit, hc_cl, hc_half⟩)
  · -- **Case 2 (`Δ₊ < -π * chi k`, hence `Δ₋ = -2π * chi k - Δ₊ > -π * chi k`!)**: active regime on `P₋` (`e = .left`)!
    have hΔ₋_gt : -π * chi k < Δ₋ := by linarith [hsum_Δ]
    exact hactive_close t₋ .left (j₀₊ + 1) j₁₊
      (by simpa [Side.sign, GatePair.height, mkTwoGatePair, α₊, β₊, Δ₋, fullTurn] using hΔ₋_gt)
      ht₋0 ht₋1 (by simpa using hord₋)

end IGBlueprint.Lib.N27_3
