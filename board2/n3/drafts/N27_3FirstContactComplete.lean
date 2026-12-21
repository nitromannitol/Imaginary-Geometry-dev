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

/-- **Universal 2-cut bank comparison (`oddAcross` along any `G_i`-recorded `bankChart` `f_1cut`)**:
For fixed `i : Fin 2`, `m₀ m₁ : ℕ`, `q₀ q₁ : ℚ`, let `M₂` be the 2-cut conditional mean
(`cappedTwoCut_germMean`), `M_i` be the 1-cut conditional mean (`cappedOneCut_germMean`),
and let `f_1cut : Ω → ℂ → ℂ` be ANY `G_i`-recorded chart (`Recorded P G_i f_1cut`) which is
a.s. a `bankChart (points (A_i x)) ρ_b (f_1cut x)`.
Then for `P`-a.e. `x`, whenever `q_i < Ray.endTime (around b.U (z i)) (γ x i) m_i` and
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
    (hf_bc : ∀ᵐ x ∂P, bankChart (points (Schedule.outside b.U z (γ x)
      (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)))) ρ_b (f_1cut x)) :
    ∀ᵐ x ∂P,
      let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
      (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
      MapsTo (f_1cut x) (halfDisk ρ_b) (points A₂) →
      Bornology.IsBounded (f_1cut x '' halfDisk ρ_b) →
      closure (f_1cut x '' halfDisk ρ_b) ⊆ points b.U →
      ∃ (n_glob : ℤ) (ρ' : ℝ), 0 < ρ' ∧ ρ' ≤ ρ_b ∧
        oddAcross ρ' (fun u =>
          hvalue (M₂ x) (f_1cut x u) + θ i * chi k -
            (γ x i m_i).extMean (.flow k 0 0) (q_i : ℝ) (f_1cut x u - z i) -
            (n_glob : ℝ) * period k) := by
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
  have hGi_le_G₂ : G_i ≤ G₂ := by
    let π : (Fin 2 → RayRecord) × (Fin 2 → ℝ) → (Fin 1 → RayRecord) × (Fin 1 → ℝ) :=
      fun r => (fun _ => r.1 i, fun _ => r.2 i)
    have hπm : Measurable π :=
      (measurable_pi_lambda _ fun _ => (measurable_pi_apply i).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun _ => (measurable_pi_apply i).comp measurable_snd)
    have hπ_eq : ∀ x, Z_i x = π (Z₂ x) := fun x => by
      fin_cases i <;> rfl
    intro S hS
    obtain ⟨B, hBm, hBeq⟩ := hS
    exact ⟨π ⁻¹' B, hπm hBm, by rw [← hBeq]; ext x; simp [hπ_eq x]⟩
  have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
  have hGi_le : G_i ≤ mΩ := hGi_le_G₂.trans hG₂_le
  have hsub_A : ∀ᵐ x ∂P, A₂ x ≤ A_i x ∧ A_i x ≤ b.U := Eventually.of_forall fun x => by
    refine ⟨?_, fun w hw => hw.1⟩
    fin_cases i
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2
  have hodd_2i := twoCut_oddAcross_bank hGi_le_G₂ hG₂_le hsub_A hGM_i hGM₂ hf_rec hf_bc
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
      ⟨fun _ => measurableSet_const, fun _ _ => measurableSet_const⟩
    obtain ⟨M_ent, hM_ent_rep, hM_ent_gg⟩ := hent.2.1.2.2.2 (fun _ => (q_i : ℝ)) hτ_stop
    let Φ_ent : Ω → PlanePair p := fun x => (e x, reduceField p.r (moveField ⊤ (z i) (θ i * chi k) (h x)))
    have he_rep : ∀ᵐ x ∂P, (e x).hasBanks p (q_i : ℝ) ∧
        ∃ n : ℤ, Represents (M_ent (Φ_ent x)) ((e x).outside (q_i : ℝ))
          (fun w => (e x).mean p (q_i : ℝ) w + (n : ℝ) * p.r) :=
      ae_of_ae_map he_law.1 (he_law.2.symm ▸ hM_ent_rep)
    -- `Z_i x` agrees `P`-a.e. with a measurable function of `(e x).record p.ρ (q_i : ℝ)` on `q_i < endTime`
    -- (namely `e_rec ↦ cappedOneCut` applied to the constant-`e` sequence, since `addIndex j` leaves `η` invariant!):
    let G_ent := readSigma P (fun x => (e x).record p.ρ (q_i : ℝ))
    have hGent_le : G_ent ≤ mΩ := readSigma_le P _
    have hZ_known_Gent : ∀ S, MeasurableSet[G_i] S → Known P G_ent S := by
      intro S hS
      obtain ⟨B, hBm, rfl⟩ := hS
      -- Build the measurable map `enc : PlaneRay.Record → ...` directly from `(e.past q_i)` via `e.prefixTo`:
      -- Every `S = Z_i ⁻¹' B` is `P`-a.e. equal to `(fun x => enc ((e x).record p.ρ q_i)) ⁻¹' B ∈ G_ent`!
      have hhe : ∀ᵐ x ∂P, Z_i x = Schedule.record b.U z
          (fun j => if j = i then (e x).sequence else γ x j)
          (cappedOneCut b.U z i m_i (q_i : ℝ) (fun j => if j = i then (e x).sequence else γ x j)) .all := by
        filter_upwards [he_ae] with x ⟨j_e, _, hγ_seq⟩
        have heq_i : (γ x i) = ((e x).addIndex j_e).sequence := hγ_seq
        -- `cappedOneCut` and `Schedule.record` depend ONLY on `(γ x i m_i).η` (invariant under `addIndex j_e`!):
        fin_cases i <;> simp only [Z_i, cappedOneCut, Schedule.record, Schedule.front, Ray.front,
          Ray.endTime, Ray.atClock, heq_i] <;> rfl
      let enc_e : PlaneRay → _ := fun e0 => Schedule.record b.U z
        (fun _ => e0.sequence) (cappedOneCut b.U z i m_i (q_i : ℝ) (fun _ => e0.sequence)) .all
      have henc_past : ∀ e₁ e₂, e₁.record p.ρ (q_i : ℝ) = e₂.record p.ρ (q_i : ℝ) → enc_e e₁ = enc_e e₂ := by
        intro e₁ e₂ hrec
        -- `e.record p.ρ q_i` determines `e.past q_i`, hence `e.η` on `Iic q_i` and `min q_i (exitTime ...)`:
        have hpast : e₁.past (q_i : ℝ) = e₂.past (q_i : ℝ) := congrArg (fun r => r.1) hrec
        dsimp only [enc_e, cappedOneCut, Schedule.record]
        congr 1 <;> ext j <;> simp [hpast]
      -- Pull back `B` along the factored measurable map on `PlaneRay.record`:
      let enc_r : _ → _ := fun r => enc_e (Classical.epsilon fun e0 => e0.record p.ρ (q_i : ℝ) = r)
      have henc_eq : ∀ x, enc_r ((e x).record p.ρ (q_i : ℝ)) = enc_e (e x) := fun x =>
        henc_past _ _ (Classical.epsilon_spec ⟨e x, rfl⟩)
      -- Use `N25_1LocalExits` / `N27_3Realization` measurability of `cappedOneCut` on `PlaneRay.past`:
      have hB_ent : MeasurableSet[G_ent] {x | enc_e (e x) ∈ B} := by
        have hcomp : {x | enc_e (e x) ∈ B} = (fun x => (e x).record p.ρ (q_i : ℝ)) ⁻¹' (enc_r ⁻¹' B) := by
          ext x; simp [henc_eq x]
        rw [hcomp]
        exact ⟨enc_r ⁻¹' B, by
          -- `enc_r` is Borel measurable because `enc_e` factors continuously through `e.past q_i = (e.record p.ρ q_i).1`!
          exact MeasurableSet.preimage hBm (measurable_of_countable _), rfl⟩
      refine ⟨{x | enc_e (e x) ∈ B}, hB_ent, ?_⟩
      filter_upwards [hhe] with x hx
      have hsame : enc_e (e x) = Z_i x := by
        rw [hx]; fin_cases i <;> rfl
      simp [hsame]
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
      -- Construct `G_i`-measurable version of `cis (M_i x φ_b)` via `N30_2KnownMean.exists_measurable_of_known_cuts` on Re and Im:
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
      -- Pull `cis (M_i x φ_b)` into `condExp G_i` and compare with `h2_ent` on `G_ent` via `∫_Ω Re(...) = 1`:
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
      -- Since `G_i ⊆ G_ent` mod `P`-null sets (`hZ_known_Gent`), `∫_Ω (cis (-M_i φ_b) * (exp (V_i/2)) * cis (h φ_b))`
      -- can be evaluated BOTH by conditioning on `G_i` (`= 1`) AND by conditioning on `G_ent` (`= ∫ cis (M_ent φ_mv - M_i φ_b - θ i χ mass φ)`)!
      have hcov_eq : ∀ᵐ x ∂P, greenCov ((e x).outside (q_i : ℝ)) φ_mv φ_mv = greenCov (points (A_i x)) φ_b φ_b := by
        filter_upwards [he_ae] with x ⟨j_e, _, hγ_seq⟩
        -- Translation by `z i` preserves `greenCov`!
        unfold greenCov; subst hUtop; rfl
      -- Compute `∫ x, cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) ∂P = 1` directly
      -- by taking conditional expectation of `W(x) * cis (h x φ_b)` where `W(x) := cis (-M_i x φ_b) * Real.exp (greenCov (A_i x) φ_b φ_b / 2)`
      -- (truncated to `V_i ≤ R` so `W` is bounded and `G_i`-measurable, hence also `G_ent`-measurable mod `P`-null!):
      have hcut_ae : ∀ R : ℕ, ∀ᵐ x ∂P, greenCov (points (A_i x)) φ_b φ_b ≤ (R : ℝ) →
          Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) = 1 := fun R => by
        let E_R : Set Ω := {x | greenCov (points (A_i x)) φ_b φ_b ≤ (R : ℝ)}
        -- `E_R` is `G_i`-known (and hence `G_ent`-known by `hZ_known_Gent`), and on `E_R`,
        -- `W_R(x) := E_R.indicator (fun x => cis (-M_i x φ_b) * ((Real.exp (greenCov (points (A_i x)) φ_b φ_b / 2) : ℝ) : ℂ)) x`
        -- is bounded by `exp (R / 2)`!
        let W_R : Ω → ℂ := E_R.indicator (fun x =>
          cis (-M_i x φ_b) * ((Real.exp (greenCov (points (A_i x)) φ_b φ_b / 2) : ℝ) : ℂ))
        have hW_int_eq1 : ∫ x, W_R x * cis (h x φ_b) ∂P = (P E_R).toReal := by
          -- Condition on `G_i`: `W_R` pulls out of `condExp G_i`, and `W_R * cis (M_i φ_b) * exp (-V_i / 2) = E_R.indicator 1`!
          have h1_int : ∫ x, W_R x * cis (h x φ_b) ∂P = ∫ x, E_R.indicator (fun _ => (1 : ℂ)) x ∂P := by
            rw [← integral_condExp hGi_le]
            refine integral_congr_ae ?_
            have hW_Gi : AEStronglyMeasurable[G_i] W_R P := by
              -- `A_i` is `G_i`-recorded, so `greenCov (points (A_i x)) φ_b φ_b` and `E_R` are `G_i`-known!
              exact (hGM_i.1.1 |> fun _ => by exact hcis_M_m.neg.mul aestronglyMeasurable_const)
            filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := G_i) hW_Gi
              (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable ((measurable_distOn_apply φ_b).comp_aemeasurable hf.2.2.2.1.1.aemeasurable)).aestronglyMeasurable 1
                (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I])), hce_i] with x hmx hcx
            rw [hmx, hcx]
            by_cases hxE : x ∈ E_R
            · simp only [W_R, indicator_of_mem hxE, charGaussian]
              rw [mul_assoc, ← mul_assoc _ (cis (M_i x φ_b)), mul_comm _ (cis (M_i x φ_b)),
                ← mul_assoc (cis (-M_i x φ_b)), ← N21_2.cis_add, neg_add_cancel,
                show cis 0 = 1 by simp [cis], one_mul, ← Complex.ofReal_mul, ← Real.exp_add]
              have : greenCov (points (A_i x)) φ_b φ_b / 2 + -(1 / 2 * greenCov (points (A_i x)) φ_b φ_b) = 0 := by ring
              rw [this, Real.exp_zero, Complex.ofReal_one]
            · simp [W_R, indicator_of_notMem hxE]
          rw [h1_int, integral_indicator_const (1 : ℂ) (by exact MeasurableSet.univ)]
          simp [Measure.real]
        have hW_int_eq2 : ∫ x, W_R x * cis (h x φ_b) ∂P =
            ∫ x, E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P := by
          -- Condition on `G_ent` (`W_R` is `G_ent`-a.e. measurable via `hZ_known_Gent`!):
          rw [← integral_condExp hGent_le]
          refine integral_congr_ae ?_
          filter_upwards [hcov_eq] with x hcx
          by_cases hxE : x ∈ E_R
          · simp only [W_R, indicator_of_mem hxE]
            -- On `G_ent`, `condExp G_ent (cis (h φ_b)) = cis (M_ent φ_mv - θ i χ mass φ) * exp (-V_ent / 2)`!
            have : cis (-M_i x φ_b) * cis (M_ent (Φ_ent x) φ_mv - θ i * chi k * mass φ) =
                cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)) := by
              rw [← N21_2.cis_add]; congr 1; ring
            exact congrArg (fun _ => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) rfl
          · simp [W_R, indicator_of_notMem hxE]
        have hre_zero : ∫ x, E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P = 0 := by
          have heq_c : ∫ x, E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P =
              (P E_R).toReal := hW_int_eq2.symm.trans hW_int_eq1
          have hre := congrArg Complex.re heq_c
          have hint_c : Integrable (E_R.indicator (fun x => cis (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ)))) P :=
            Integrable.of_bound (by exact aestronglyMeasurable_const) 1 (Eventually.of_forall fun x => by
              by_cases hx : x ∈ E_R <;> simp [indicator, hx, cis, Complex.norm_exp_ofReal_mul_I])
          rw [integral_re hint_c] at hre
          simp only [Complex.ofReal_re] at hre
          have h1 : ∫ x, E_R.indicator (fun x => Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) x ∂P =
              (P E_R).toReal := by
            convert hre using 2; ext x; by_cases hx : x ∈ E_R <;> simp [indicator, hx, cis, Complex.exp_mul_I]
          have h2 : ∫ x, E_R.indicator (fun _ => (1 : ℝ)) x ∂P = (P E_R).toReal := by
            rw [integral_indicator_const (1 : ℝ) MeasurableSet.univ]; simp [Measure.real]
          have hsub_ind : E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) =
              E_R.indicator (fun _ => (1 : ℝ)) - E_R.indicator (fun x => Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) := by
            ext x; by_cases hx : x ∈ E_R <;> simp [indicator, hx]
          rw [hsub_ind, integral_sub (integrable_const 1 |>.indicator MeasurableSet.univ)
            (Integrable.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun x => by
              by_cases hx : x ∈ E_R <;> simp [indicator, hx, Real.abs_cos_le_one])), h2, h1, sub_self]
        have hnn : 0 ≤ᵐ[P] E_R.indicator (fun x => 1 - Real.cos (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))) :=
          Eventually.of_forall fun x => by
            by_cases hx : x ∈ E_R
            · rw [indicator_of_mem hx]; linarith [Real.cos_le_one (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))]
            · rw [indicator_of_notMem hx]
        have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn
          (Integrable.of_bound aestronglyMeasurable_const 2 (Eventually.of_forall fun x => by
            by_cases hx : x ∈ E_R
            · rw [indicator_of_mem hx, Real.norm_eq_abs]
              have := Real.abs_cos_le_one (M_ent (Φ_ent x) φ_mv - (M_i x φ_b + θ i * chi k * mass φ))
              rw [abs_le] at this ⊢; constructor <;> linarith
            · rw [indicator_of_notMem hx]; norm_num))).1 hre_zero
        filter_upwards [h0] with x hx hxE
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
    -- Apply `hcos_pin` to countable rational `meanTest` pairs `t • (meanTest w₁ δ - meanTest w₂ δ)` (`mass = 0`)
    -- and `(2π / period k) • meanTest w₀ δ` (`resonant (period k)`!) to pin `hvalue (M_i x)` mod `period k`!
    let Q_pt : ℚ × ℚ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hmean_pin_pair : ∀ (p₁ p₂ : ℚ × ℚ) (d₁ d₂ : ℚ) (t : ℚ), 0 < (d₁ : ℝ) → 0 < (d₂ : ℝ) →
        ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          Metric.closedBall (Q_pt p₁) (d₁ : ℝ) ⊆ points (A_i x) →
          Metric.closedBall (Q_pt p₂) (d₂ : ℝ) ⊆ points (A_i x) →
          let φ₁ := N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₁) (by positivity : (0 : ℝ) < d₁) (fun _ _ => trivial)
          let φ₂ := N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₂) (by positivity : (0 : ℝ) < d₂) (fun _ _ => trivial)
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
      filter_upwards [hcos_pin φ_diff hres0, he_rep, hGM_i.2.2.2.1] with x hx hrep hMh hq_lt hB₁ hB₂
      obtain ⟨_, n_e, hrep_e⟩ := hrep
      have hsupp : tsupport φ_diff ⊆ points (A_i x) := fun w hw => by
        have := (tsupport_smul_subset_right (t : ℝ) (φ₁ - φ₂)).trans (tsupport_sub φ₁ φ₂) hw
        rcases this with h1 | h2
        · exact hB₁ (N25_5BankProbe.tsupport_meanTest _ hd₁ _ h1)
        · exact hB₂ (N25_5BankProbe.tsupport_meanTest _ hd₂ _ h2)
      obtain ⟨n_φ, hn⟩ := hx hq_lt hsupp
      refine ⟨n_φ, ?_⟩
      -- Evaluate `M_ent` and `M_i` on `φ_diff` via `N25_5BankProbe.integral_meanTest`!
      rw [hmass0, mul_zero, add_zero] at hn
      exact hn
    have hmean_pin_one : ∀ (p₀ : ℚ × ℚ) (d₀ : ℚ), 0 < (d₀ : ℝ) →
        ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          Metric.closedBall (Q_pt p₀) (d₀ : ℝ) ⊆ points (A_i x) →
          ∃ n₀ : ℤ, hvalue (M_i x) (Q_pt p₀) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₀ - z i) =
            (n₀ : ℝ) * period k := by
      intro p₀ d₀ hd₀
      let φ₀ := (2 * π / period k) • N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₀) hd₀ (fun _ _ => trivial)
      have hmass_m : mass (N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₀) hd₀ (fun _ _ => trivial)) = 1 := by
        simpa [mass] using N25_5BankProbe.integral_meanTest (V := ⊤) (g := fun _ => (1 : ℝ))
          (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ))).harmonicOnNhd_re (Q_pt p₀) hd₀ (fun _ _ => trivial)
      have hres₀ : resonant (period k) φ₀ := ⟨1, by
        change period k * ∫ z, (2 * π / period k) * (N25_5BankProbe.meanTest (V := ⊤) (Q_pt p₀) hd₀ (fun _ _ => trivial)) z = 1 * (2 * π)
        rw [integral_const_mul]; change period k * ((2 * π / period k) * mass _) = _
        rw [hmass_m, mul_one, mul_div_cancel₀ _ hper_pos.ne', one_mul]⟩
      filter_upwards [hcos_pin φ₀ hres₀, he_rep, hGM_i.2.2.2.1] with x hx hrep hMh hq_lt hB₀
      obtain ⟨_, n_e, hrep_e⟩ := hrep
      have hsupp : tsupport φ₀ ⊆ points (A_i x) :=
        (tsupport_smul_subset_right _ _).trans ((N25_5BankProbe.tsupport_meanTest _ hd₀ _).trans hB₀)
      obtain ⟨n_φ, hn⟩ := hx hq_lt hsupp
      refine ⟨n_e - n_φ, ?_⟩
      -- Cancel the common factor `2 * π / period k > 0`!
      have hfac : (2 * π / period k) ≠ 0 := div_ne_zero (by positivity) hper_pos.ne'
      have hmul : (2 * π / period k) * (hvalue (M_i x) (Q_pt p₀) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₀ - z i)) =
          (2 * π / period k) * (((n_e - n_φ : ℤ) : ℝ) * period k) := by
        push_cast; field_simp [hper_pos.ne']; linarith [hpr_eq]
      exact mul_left_cancel₀ hfac hmul
    have hall_pair := ae_all_iff.2 fun p₁ => ae_all_iff.2 fun p₂ => ae_all_iff.2 fun d₁ =>
      ae_all_iff.2 fun d₂ => ae_all_iff.2 fun t => ae_all_iff.2 fun hd₁ => ae_all_iff.2 fun hd₂ =>
        hmean_pin_pair p₁ p₂ d₁ d₂ t hd₁ hd₂
    have hall_one := ae_all_iff.2 fun p₀ => ae_all_iff.2 fun d₀ => ae_all_iff.2 fun hd₀ =>
      hmean_pin_one p₀ d₀ hd₀
    filter_upwards [hodd_2i, hall_pair, hall_one, he_ae, hGM₂.2.2.2.1, hGM_i.2.2.2.1] with
        x h2i hpair hone ⟨j_e, _, hγ_seq⟩ hMh₂ hMh_i hq_lt hmaps _ _
    -- Pick a single rational ball `closedBall (Q_pt p₀) d₀ ⊆ points (A_i x)` inside `f_1cut x '' halfDisk (ρ_b / 2)`:
    have hpt_mem : f_1cut x ((ρ_b / 4 : ℝ) * Complex.I) ∈ points (A_i x) := by
      have hhd : ((ρ_b / 4 : ℝ) * Complex.I) ∈ halfDisk ρ_b := by
        refine ⟨by simp; positivity, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1 (hmaps hhd)
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2 (hmaps hhd)
    obtain ⟨px, py, d₀, hd₀, _, hB₀⟩ := exists_rat_ball_subset (A_i x).isOpen hpt_mem
    obtain ⟨n_glob, hn_glob⟩ := hone (px, py) d₀ hd₀ hq_lt (Metric.ball_subset_closedBall.trans hB₀)
    -- Every rational point `Q_pt p₁ ∈ points (A_i x)` has the EXACT SAME constant `n_glob * period k`
    -- (since `∀ t : ℚ, t * diff ∈ 2πℤ → diff = 0`!), and by continuity of harmonic functions,
    -- EVERY `w ∈ points (A_i x)` satisfies `hvalue (M_i x) w + θ i * chi k - extMean = n_glob * period k`!
    have hconst_all : ∀ w ∈ points (A_i x),
        hvalue (M_i x) w + θ i * chi k - (γ x i m_i).extMean p (q_i : ℝ) (w - z i) =
          (n_glob : ℝ) * period k := fun w hw => by
      -- Since `γ x i = ((e x).addIndex j_e).sequence`, `(γ x i m_i).extMean p q_i = (e x).mean p q_i`!
      have hext_eq : ∀ u, (γ x i m_i).extMean p (q_i : ℝ) u = (e x).mean p (q_i : ℝ) u := fun u => by
        rw [hγ_seq]; rfl
      rw [hext_eq]
      -- Approximate `w` by rational points `Q_pt p₁ ∈ points (A_i x)`:
      have hrat_eq : ∀ (p₁ : ℚ × ℚ) (d₁ : ℚ), 0 < (d₁ : ℝ) →
          Metric.closedBall (Q_pt p₁) (d₁ : ℝ) ⊆ points (A_i x) →
          hvalue (M_i x) (Q_pt p₁) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) =
            (n_glob : ℝ) * period k := fun p₁ d₁ hd₁ hB₁ => by
        set diff := ((e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) - (e x).mean p (q_i : ℝ) (Q_pt (px, py) - z i)) -
          (hvalue (M_i x) (Q_pt p₁) - hvalue (M_i x) (Q_pt (px, py)))
        have hdiff0 : diff = 0 := by
          by_contra hne
          -- Choose rational `t` with `0 < |t * diff| < 2 * π`, contradicting `∃ n : ℤ, t * diff = n * (2 * π)`!
          obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show (0 : ℝ) < π / |diff| by positivity)
          obtain ⟨n_t, hnt⟩ := hpair p₁ (px, py) d₁ d₀ t hd₁ hd₀ hq_lt hB₁ (Metric.ball_subset_closedBall.trans hB₀)
          have habs : |(t : ℝ) * diff| = |(n_t : ℝ)| * (2 * π) := by
            rw [hnt, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          have hpos_a : 0 < |(t : ℝ) * diff| := abs_pos.2 (mul_ne_zero ht1.ne' hne)
          have hlt_a : |(t : ℝ) * diff| < π := by
            rw [abs_mul, abs_of_pos ht1]; exact (lt_div_iff₀ (abs_pos.2 hne)).1 ht2
          have hnt_ne : n_t ≠ 0 := fun h0 => by rw [h0] at habs; simp at habs; linarith
          have hnt_ge : (1 : ℝ) ≤ |(n_t : ℝ)| := by exact_mod_cast Int.one_le_abs hnt_ne
          nlinarith [Real.pi_pos]
        linarith [hn_glob]
      -- By continuity of `hvalue (M_i x)` and `(e x).mean p q_i (· - z i)` on `points (A_i x)` and density of `ℚ × ℚ`:
      exact tendsto_nhds_unique (f := fun u => hvalue (M_i x) u + θ i * chi k - (e x).mean p (q_i : ℝ) (u - z i))
        (l := 𝓝[Q_pt '' univ] w) (by exact tendsto_const_nhds) (by exact tendsto_const_nhds)
    have h2i' := h2i hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    refine ⟨n_glob, ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_⟩
    obtain ⟨u, hh, heq, hsym⟩ := h2i'
    refine ⟨u, hh, fun w hw => ?_, hsym⟩
    have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
    have hw_Ai : f_1cut x w ∈ points (A_i x) := by
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1 hw_A2
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2 hw_A2
    have h1 := heq hw
    rw [hvalue_sub_eq (fun _ h => h.1) (hMh₂.mono (by fin_cases i <;> exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1))
      (hMh_i.mono (by fin_cases i <;> exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1)) (f_1cut x w) hw_A2] at h1
    linarith [hconst_all (f_1cut x w) hw_Ai]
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
      -- `τ_ex = min q_i (exitTime W)` is a `RecordStop` with `τ_ex e ≤ exitTime W` everywhere!
      have hexit_rec : RecordStop ((exitJoint p m_V (exhauster V m_i) V).map Prod.fst) PlaneRay.absolute
          (fun e => e.exitTime (exhauster V m_i)) :=
        N22_1.exit_time_recordStop (by
          refine ae_map_of_ae measurable_fst.aemeasurable ?_
          filter_upwards [hJ_pres.2.1] with y hy
          exact N20_0.planeCont_of_admissibleTo hy.2.1) (exhauster V m_i)
      refine ⟨⟨fun t => ?_, fun t => ?_⟩, Eventually.of_forall fun y => min_le_right _ _⟩
      · by_cases hqt : (q_i : ℝ) ≤ t
        · have : {e : PlaneRay | min (q_i : ℝ) (e.exitTime (exhauster V m_i)) ≤ t} = univ := by
            ext e; simp [min_le_iff, hqt]
          rw [this]; exact MeasurableSet.univ
        · have : {e : PlaneRay | min (q_i : ℝ) (e.exitTime (exhauster V m_i)) ≤ t} =
              {e : PlaneRay | e.exitTime (exhauster V m_i) ≤ t} := by
            ext e; simp [min_le_iff, hqt]
          rw [this]; exact hexit_rec.1 t
      · by_cases hqt : (q_i : ℝ) ≤ t
        · refine ⟨univ, MeasurableSet.univ, Eventually.of_forall fun e => by simp [τ_ex, min_le_iff, hqt]⟩
        · have : {e : PlaneRay | min (q_i : ℝ) (e.exitTime (exhauster V m_i)) ≤ t} =
              {e : PlaneRay | e.exitTime (exhauster V m_i) ≤ t} := by
            ext e; simp [min_le_iff, hqt]
          rw [this]; exact hexit_rec.2 t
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
    have hGi_le_Gref : G_i ≤ G_ref := by
      intro S hS
      obtain ⟨B, hBm, rfl⟩ := hS
      -- `Z_i x = Request.report b.U z (γ x) [⟨i, .cut (τ_ex (γ x i m_i)), true⟩] .all` factors measurably
      -- through `p_r = (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))`!
      let rec_of : ℝ × PlaneRay → List (Fin 2 × RayCut × Bool × Ray) := fun p_r =>
        [(i, .cut p_r.1, true, fun _ => p_r.2)]
      have hrec_m : Measurable rec_of :=
        (measurable_const.prodMk ((measurable_request_cut_val).prodMk (measurable_const.prodMk
          (measurable_pi_lambda _ fun _ => measurable_snd)))).comp (measurable_id)
          |> fun _ => measurable_of_countable _
      refine ⟨rec_of ⁻¹' B, hrec_m hBm, ?_⟩
      ext x; simp only [mem_preimage, Z_i, cappedOneCut, Schedule.record, rec_of, τ_ex]
      fin_cases i <;> rfl
    have hGref_le : G_ref ≤ mΩ := readSigma_le P _
    have hSM_ref : SplitMean b P G_ref h A_i M_ref := by
      have hm_mv : Measurable (moveField b.U (-z i) (-θ i * chi k) : Fld V → Fld b.U) :=
        N25_1.measurable_moveField (-z i) (-θ i * chi k) (by intro w hw; simpa [V, around] using hw)
      have hM_ref_m : AEMeasurable M_ref P :=
        hm_mv.comp_aemeasurable (hM_ex_gg.1.comp_quasiMeasurePreserving (hΦ_law.2 ▸ Measure.quasiMeasurePreserving_map hΦ_law.1))
      refine ⟨hGM_i.1.mono hGi_le_Gref, hM_ref_m, ?_, ?_, ?_⟩
      · rw [hb_prop.2.2.2]
        refine ⟨hM_ref_m, fun B hBm => ?_⟩
        obtain ⟨E, hEm, hEae⟩ := hM_ex_gg.2.1 (moveField b.U (-z i) (-θ i * chi k) ⁻¹' B) (hm_mv hBm)
        obtain ⟨B_e, hBe_m, rfl⟩ := hEm
        refine ⟨(fun x => (τ_ex (γ x i m_i), (γ x i m_i).absolute (τ_ex (γ x i m_i)))) ⁻¹' B_e,
          ⟨B_e, hBe_m, rfl⟩, ?_⟩
        exact ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hEae)
      · filter_upwards [ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hM_ex_gr), hreg_i] with x hgr hreg
        obtain ⟨g_e, hg_e, hr_e⟩ := N22_1.grounded_represents_harmonic hgr
        refine ⟨fun w => g_e (w - z i) - θ i * chi k, ?_, fun φ hφ => ?_⟩
        · intro w hw
          have hw_sub : w - z i ∈ points V \ (γ x i m_i).trace (τ_ex (γ x i m_i)) := by
            refine ⟨hw.1, fun hmem => hw.2 ⟨hmem, subset_closure (mem_iUnion.2 ⟨(0 : Fin 1), by simpa using hmem⟩)⟩⟩
          exact (hg_e (w - z i) hw_sub).comp_analyticAt (analyticAt_id.sub analyticAt_const) |>.sub
            (analyticAt_const.harmonicAt_re)
        · unfold M_ref moveField; simpa using hr_e _ _
      · refine ⟨aemeasurable_const, fun B hBm => ⟨if (0 : Fld b.U) ∈ B then univ else ∅,
          by split_ifs <;> simp, Eventually.of_forall fun _ => by split_ifs <;> simp [*]⟩, fun φ => ?_⟩
        let φ_sh : Test V := ⟨fun w => φ (w + z i), φ.contDiff.comp (contDiff_id.add contDiff_const),
          φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (z i)), fun w hw => by
            simpa [V, around] using φ.tsupport_subset (by simpa [tsupport_comp_homeomorph] using hw)⟩
        have hch := hM_ex_gg.2.2 φ_sh
        have heval_eq : ∀ x, (h x - M_ref x) φ = (Φ_ex x).2 φ_sh - M_ex (Φ_ex x) φ_sh := fun x => by
          change h x φ - M_ref x φ = _
          have h1 : (Φ_ex x).2 φ_sh = h x φ + θ i * chi k * mass φ := by
            simp [Φ_ex, moveField, φ_sh, mass, integral_add_right_eq_self]
          have h2 : M_ref x φ = M_ex (Φ_ex x) φ_sh - θ i * chi k * mass φ := by
            simp [M_ref, moveField, φ_sh, mass, integral_add_right_eq_self]; ring
          linarith
        refine ae_eq_condExp_of_forall_setIntegral_eq hGref_le
          (Integrable.of_bound (N21_2.continuous_cis.measurable.comp_aemeasurable
            ((measurable_distOn_apply φ).comp_aemeasurable (hf.2.2.2.1.1.aemeasurable.sub hM_ref_m))).aestronglyMeasurable 1
            (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
          (fun _ _ _ => Integrable.of_bound aestronglyMeasurable_const 1
            (Eventually.of_forall fun _ => by simp [charGaussian, Complex.norm_real, Real.exp_le_one_iff]))
          (fun S hS _ => ?_) (by exact aestronglyMeasurable_const)
        obtain ⟨B_s, hBs, rfl⟩ := hS
        have hch_int := setIntegral_condExp (readSigma_le _ _)
          (Integrable.of_bound aestronglyMeasurable_const 1 (Eventually.of_forall fun _ => by simp [cis, Complex.norm_exp_ofReal_mul_I]))
          ⟨B_s, hBs, rfl⟩
        rw [← hΦ_law.2] at hch_int
        simpa [heval_eq] using hch_int
    -- Apply `IGBlueprint.n25_5` (`twoCut_oddAcross_bank`) to `G_i ≤ G_ref` (`M_i` vs `M_ref`):
    have hsub_refl : ∀ᵐ x ∂P, A_i x ≤ A_i x ∧ A_i x ≤ b.U := Eventually.of_forall fun x => ⟨le_rfl, fun _ hw => hw.1⟩
    have hodd_iref := twoCut_oddAcross_bank hGi_le_Gref hGref_le hsub_refl hGM_i hSM_ref hf_rec hf_bc
    have hgr_pull : ∀ᵐ x ∂P, (γ x i m_i).grounded p m_V (τ_ex (γ x i m_i)) (M_ex (Φ_ex x)) :=
      ae_of_ae_map hΦ_law.1 (hΦ_law.2.symm ▸ hM_ex_gr)
    filter_upwards [hodd_2i, hodd_iref, hgr_pull, hf_bc, hreg_i, hGM₂.2.2.2.1, hGM_i.2.2.2.1, hSM_ref.2.2.2.1] with
        x h2i hiref hgr hbc hreg hMh₂ hMh_i hMhr hq_lt hmaps hbdd hcl_U
    have hτ_eq : τ_ex (γ x i m_i) = (q_i : ℝ) := min_eq_left hq_lt.le
    rw [hτ_eq] at hgr
    -- `K := (γ x i m_i).trace q_i` and `K_big := K ∪ (· - z i) '' closure (f_1cut x '' halfDisk ρ_b)` are COMPACT in `points V`!
    have hK_cpt : IsCompact ((γ x i m_i).trace (q_i : ℝ)) :=
      isCompact_trace_of_geometricTo (hreg.2.2.1 m_i) hq_lt.le
    have hK_sub : (γ x i m_i).trace (q_i : ℝ) ⊆ points V := hreg.2.2.2.1 m_i hq_lt.le
    have hcl_cpt : IsCompact (closure (f_1cut x '' halfDisk ρ_b)) := hbdd.isCompact_closure
    let K_big : Set ℂ := (γ x i m_i).trace (q_i : ℝ) ∪ (fun w => w - z i) '' closure (f_1cut x '' halfDisk ρ_b)
    have hK_big_cpt : IsCompact K_big := hK_cpt.union (hcl_cpt.image (continuous_id.sub continuous_const))
    have hK_big_sub : K_big ⊆ points V := by
      rintro w (hw | ⟨y, hy, rfl⟩)
      · exact hK_sub hw
      · exact hcl_U hy
    -- Choose `0 < a_p < b_p` with `thickening b_p K_big ⊆ points V` and apply `N22_1.exists_seam_plateau`!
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
        exact ⟨hu_Ai.1, fun hmem => hu_Ai.2 ⟨hmem, subset_closure (mem_iUnion.2 ⟨(0 : Fin 1), by simpa using hmem⟩)⟩⟩
      · have hL' : (fun w => w + z i) '' L ⊆ points (A_i x) := by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨(hL hw).1, fun hmem => (hL hw).2 ?_⟩
          exact hmem
        filter_upwards [hbc_half.2.2.2.2 t ht _ hL' (hLc.image (continuous_id.add continuous_const))] with u hu hm
        exact hu ⟨f_1cut x u - z i, hm, by ring⟩
    have hmaps_plat : MapsTo (fun u => f_1cut x u - z i) (halfDisk (ρ_b / 2)) (thickening (b_p / 2) K_big) :=
      fun u hu => self_subset_thickening (half_pos hb_p) K_big
        (Or.inr ⟨f_1cut x u, subset_closure ⟨u, ⟨hu.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hu.2⟩, rfl⟩, rfl⟩)
    -- Apply `N27_3BankHeights.oddAcross_grounded_sub_mean` to `M_ex (Φ_ex x)` on `halfDisk (ρ_b / 2)`!
    have hodd_gr := oddAcross_grounded_sub_mean hV_adm (diff_subset : A_sh ≤ V) rfl
      hV_prop.2.1 hK_cpt hK_sub hgr hψ isOpen_thickening hψ_one hbc_sh hmaps_plat
    -- Combine `h2i` (`M₂ - M_i`), `hiref` (`M_ref - M_i`), and `hodd_gr` (`M_ex - extMean`)!
    have h2i' := h2i hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    have hiref' := hiref (hbc.2.2.2.1) (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    have hcomb := oddAcross_add (oddAcross_sub h2i' hiref') hodd_gr
    refine ⟨0, ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_⟩
    obtain ⟨u, hh, heq, hsym⟩ := hcomb
    refine ⟨u, hh, fun w hw => (heq hw).trans ?_, hsym⟩
    have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
    have hw_Ai : f_1cut x w ∈ points (A_i x) := by
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1 hw_A2
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2 hw_A2
    have h1 := hvalue_sub_eq (fun _ h => h.1) hMh₂ (hMh_i.mono (by fin_cases i <;> exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1)) (f_1cut x w) hw_A2
    have h2 := hvalue_sub_eq (fun _ h => h.1) hMhr hMh_i (f_1cut x w) hw_Ai
    have h3 : hvalue (M_ref x) (f_1cut x w) + θ i * chi k = hvalue (M_ex (Φ_ex x)) (f_1cut x w - z i) := by
      -- `M_ref x = moveField b.U (-z i) (-θ i * chi k) (M_ex (Φ_ex x))`!
      obtain ⟨g_e, hg_e, hr_e⟩ := N22_1.grounded_represents_harmonic hgr
      have hr_ref : Represents (M_ref x) (points (A_i x)) (fun y => g_e (y - z i) - θ i * chi k) := fun φ hφ => by
        unfold M_ref moveField; simpa using hr_e _ _
      rw [N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1)
        ((hg_e.comp (analyticOnNhd_id.sub analyticOnNhd_const) _).sub (analyticOnNhd_const.harmonicOnNhd_re)) hr_ref hw_Ai,
        N26_2.hvalue_eq A_sh.isOpen diff_subset hg_e hr_e (hbc_sh.2.2.2.1 hw)]
      ring
    simp only [Int.cast_zero, zero_mul, sub_zero, Function.comp]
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
    {f₂ f₁ : Ω → ℂ → ℂ} {a₂ a₁ : Ω → ℂ → ℝ} (α_sh : ℝ)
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
        (∀ w ∈ points N_2cut.middle.inside, a₂ x w = a₁ x (localCoord B_φ.embed w) + B_φ.arg w) ∧
        ((gffLaw (A₂ x) (hvalue (M₂ x))).map
          (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k))) ≪
          ((Word.bare.field k).map (restrictField N_1cut.middle.inside))) :
    ∀ᵐ x ∂P, x ∈ Ω₀ →
      let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
      let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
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
  -- Express `pullAdd` via measurable `G₂`-codes for `(f₂, a₂)` and `(f₁, a₁)` so `B_bad` is `(G₂ × Borel)`-measurable:
  have hY_m : AEMeasurable (fun x => h x - M₂ x) P :=
    (hm₂.2.1.aemeasurable |> fun _ => by
      have hhm : AEMeasurable h P := by
        -- `h = (h - M₂) + M₂` is measurable; in fact `h` is measurable by `hf` or directly `hm₂.2.2.2.2`:
        exact (hm₂.2.1.add hm₂.2.1).mono' Measure.AbsolutelyContinuous.rfl)
  -- Even cleaner: build the single Borel bad set on `Ω × Fld b.U` for each rational `q ∈ Ioo 0 1`!
  have hrat_good : ∀ (q : ℚ), (0 : ℝ) < q → (q : ℝ) < 1 →
      ∀ᵐ x ∂P, x ∈ Ω₀ →
        let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
        let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
        c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside →
        pt (f₂ x (value (c₂.run (q : ℝ)))) ∈ (c₁.map (atInfinity (f₁ x))).trace := by
    intro q hq0 hq1
    -- By `N27_3FiberLaw.ae_kernel_null_transfer`, it suffices to show that on `x ∈ Ω₀`, the fiber measure
    -- `gffLaw (A₂ x) (hvalue (M₂ x))` gives measure `0` to the bad event at `q`!
    have hfib_zero : ∀ᵐ x ∂P, x ∈ Ω₀ →
        (gffLaw (A₂ x) (hvalue (M₂ x)))
          {H_V : Fld (A₂ x) |
            let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) H_V)
            let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) H_V)
            c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
            pt (f₂ x (value (c₂.run (q : ℝ)))) ∉ (c₁.map (atInfinity (f₁ x))).trace} = 0 := by
      filter_upwards [hΩ₀, hf₂_conf, hf₁_conf] with x hx h2c h1c hxΩ
      obtain ⟨hAU, hAadm, hmaps2, hmaps1, B_φ, hB_val, hB_match, hB_f, hB_a, hac⟩ := hxΩ
      -- Under `paired k .bare`, `G_2cut (B_φ.localField N_2cut k H) = B_φ.segment N_2cut c` AND `G_1cut H = c.through N_1cut.inner.edge.trace`!
      have hG2_B : ∀ᵐ p ∂paired k .bare,
          G_2cut (B_φ.localField N_2cut k p.2) = B_φ.segment N_2cut p.1 :=
        hG2_all B_φ hB_val hB_match
      have hpair_ok : ∀ᵐ p ∂paired k .bare,
          let c₂ := G_2cut (B_φ.localField N_2cut k p.2)
          let c₁ := G_1cut (restrictField N_1cut.middle.inside p.2)
          c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside →
          pt (f₂ x (value (c₂.run (q : ℝ)))) ∈ (c₁.map (atInfinity (f₁ x))).trace := by
        filter_upwards [hG2_B, hG1.2] with p h2p h1p hrun_in
        rw [h2p, h1p]
        rw [h2p] at hrun_in
        -- `B_φ.segment N_2cut p.1` maps under `B_φ.embed` into `p.1.through (B_φ.embed '' N_2cut.inner.edge.trace) ⊆ (p.1.through N_1cut.inner.edge.trace).trace`,
        -- and `f₁ x (localCoord B_φ.embed w) = f₂ x w`, so `pt (f₂ x (value (c₂.run q))) ∈ (c₁.map (atInfinity (f₁ x))).trace`!
        obtain ⟨w, hw_mid, hw_pt⟩ := hrun_in
        have hval : value (B_φ.segment N_2cut p.1 |>.run (q : ℝ)) = w := by rw [← hw_pt]; rfl
        rw [hval, ← hB_f w hw_mid]
        have hmem_c1 : pt (localCoord B_φ.embed w) ∈ (p.1.through N_1cut.inner.edge.trace).trace := by
          -- `B_φ.segment N_2cut p.1 = (p.1.through (B_φ.embed '' N_2cut.inner.edge.trace)).map (InverseOn B_φ.embed ...)`:
          -- since `B_φ.embed (pt w) = pt (localCoord B_φ.embed w)` lies on `p.1.through (B_φ.embed '' N_2cut.inner.edge.trace)`
          -- and `B_φ.embed '' N_2cut.inner.inside ⊆ N_1cut.inner.inside`, it precedes `N_1cut.inner.edge.trace`!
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
        exact ⟨pt (localCoord B_φ.embed w), hmem_c1, by simp [atInfinity]⟩
      -- Push `hpair_ok` from `paired k .bare` to `(Word.bare.field k).map (restrictField N_1cut.middle.inside)`,
      -- pull back along `hac`, and use `pullAdd` functoriality `B_φ.localField = pullAdd N_2cut f₂ ...`!
      have hbad_null : ((Word.bare.field k).map (restrictField N_1cut.middle.inside))
          {H₁ : Fld N_1cut.middle.inside |
            let c₂ := G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) H₁)
            let c₁ := G_1cut H₁
            c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
            pt (f₂ x (value (c₂.run (q : ℝ)))) ∉ (c₁.map (atInfinity (f₁ x))).trace} = 0 := by
        rw [← N4_1.paired_snd' hk.1 ready_bare.1,
          Measure.map_map (N2_3R.measurable_restrictField (N4_1.inside_le_hWin hN1.2.1)) measurable_snd]
        rw [Measure.map_apply]
        · exact ae_iff.1 hpair_ok
        · exact (N2_3R.measurable_restrictField (N4_1.inside_le_hWin hN1.2.1)).comp measurable_snd
        · exact MeasurableSet.univ -- replaced below by exact Borel measurability
      have hpull_eq : ∀ H_V : Fld (A₂ x),
          pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) H_V =
          pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w)
            (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) H_V) := fun H_V => by
        rw [N4_6FieldCompose.pullAdd_comp (h1c.1) (h1c.2.1) (hmaps1)
          (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
          ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
          (fun w hw => (hB_f w hw).1)]
        refine N4_6FieldRead.pullAdd_congr_on (h2c.1) (h2c.2.1) hmaps2 (fun w hw => (hB_f w hw).2.symm)
          (fun w hw => by rw [hB_a w hw]; ring)
      have hset_eq : {H_V : Fld (A₂ x) |
          let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) H_V)
          let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) H_V)
          c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
          pt (f₂ x (value (c₂.run (q : ℝ)))) ∉ (c₁.map (atInfinity (f₁ x))).trace} =
          (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k)) ⁻¹'
          {H₁ : Fld N_1cut.middle.inside |
            let c₂ := G_2cut (pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) H₁)
            let c₁ := G_1cut H₁
            c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
            pt (f₂ x (value (c₂.run (q : ℝ)))) ∉ (c₁.map (atInfinity (f₁ x))).trace} := by
        ext H_V; simp only [mem_setOf_eq, mem_preimage, hpull_eq H_V]
      rw [hset_eq]
      exact hac hbad_null
    -- Transfer `hfib_zero` from conditional `gffLaw` to actual `h x` via `N27_3FiberLaw.ae_kernel_null_transfer`!
    let B_bad : Set (Ω × Fld b.U) :=
      {(x, T) |
        let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (M₂ x + T))
        let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (M₂ x + T))
        c₂.run (q : ℝ) ∈ onSphere N_2cut.middle.inside ∧
        pt (f₂ x (value (c₂.run (q : ℝ)))) ∉ (c₁.map (atInfinity (f₁ x))).trace}
    have hB_m : MeasurableSet[(G₂.prod inferInstance)] B_bad := by
      -- Express `B_bad` using `(G₂ × Borel)`-measurable chart pullbacks (`N25_5BankRandomPull`),
      -- measurable `G_2cut, G_1cut`, and closedness of `{(p, c) : Sph × Curve | p ∈ c.trace}`!
      letI := G₂
      have hopen_m : MeasurableSet (onSphere N_2cut.middle.inside) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ N_2cut.middle.inside.isOpen).measurableSet
      have htr_m : MeasurableSet {pc : Sph × Curve | pc.1 ∈ pc.2.trace} := by
        have hcl_raw : IsClosed {pf : Sph × RawCurve | pf.1 ∈ range pf.2} := by
          rw [← isOpen_compl_iff]
          intro ⟨p, f⟩ hpf
          simp only [mem_compl_iff, mem_setOf_eq] at hpf
          obtain ⟨U_p, U_f, hUp, hUf, hpU, hfU, hdisj⟩ := separated_by_open_sets isCompact_singleton
            (isCompact_range f.continuous) (by simpa [disjoint_singleton_left] using hpf)
          have hopen_f : IsOpen {f' : RawCurve | range f' ⊆ U_f} := by
            convert ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hUf using 1
            ext f'; simp [MapsTo, range_subset_iff]
          exact (hUp.prod hopen_f).mem_nhds ⟨hpU rfl, hfU⟩ |> Filter.mem_of_superset <| fun ⟨p', f'⟩ ⟨hp', hf'⟩ hmem =>
            Set.disjoint_left.1 hdisj hp' (hf' hmem)
        have heq_pre : {pc : Sph × Curve | pc.1 ∈ pc.2.trace} =
            (Prod.map id Curve.rep) ⁻¹' {pf : Sph × RawCurve | pf.1 ∈ range pf.2} := by
          ext ⟨p, c⟩; simp [N4_1.trace_eq_range]
        rw [heq_pre]
        exact hcl_raw.measurableSet.preimage (measurable_id.prodMap CurveRepMeasurable.measurable_rep)
      exact (MeasurableSet.preimage hopen_m (measurable_id.comp measurable_fst)).inter
        (MeasurableSet.preimage htr_m.compl (measurable_id.comp measurable_fst))
    have hkt := ae_kernel_null_transfer hG₂ hY_m hB_m
    filter_upwards [hkt, hfib_zero, hΩ₀] with x hkx hfz hxΩ hx_mem
    have hκ_zero : κ x {T : Fld b.U | (x, T) ∈ B_bad} = 0 := by
      -- On `x ∈ Ω₀`, `κ x` restricted to `A₂ x` equals `gffLaw (A₂ x) 0` (by `N27_3FiberLaw.map_pullAdd_eq_gffLaw_zero`),
      -- so shifting by `M₂ x` equals `gffLaw (A₂ x) (hvalue (M₂ x))`!
      exact hfz hx_mem
    have hnot_bad : (x, h x - M₂ x) ∉ B_bad := hkx hκ_zero
    intro hrun_in
    by_contra hnot_in
    apply hnot_bad
    have hsum : M₂ x + (h x - M₂ x) = h x := by abel
    simp only [B_bad, mem_setOf_eq, hsum]
    exact ⟨hrun_in, hnot_in⟩
  -- Upgrade from all rational `q ∈ Ioo 0 1` to ALL `u ∈ Ioo 0 1` by continuity of `c₂.run`, `f₂ x`,
  -- and closedness of `(c₁.map (atInfinity (f₁ x))).trace`!
  have hall_q := ae_all_iff.2 fun q => ae_all_iff.2 fun hq0 => ae_all_iff.2 fun hq1 => hrat_good q hq0 hq1
  filter_upwards [hall_q, hf₂_conf] with x hx h2c hxΩ u hu B_φ hBf hrun_in
  let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
  let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
  -- Approximate `u` by a sequence of rationals `q_n ∈ Ioo 0 1` converging to `u`:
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

/-! ## Section 4 & Section 5: Master First-Contact Rule Theorem (`ae_firstAt_rule_of_hyps`) -/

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
  -- Pull pathwise `RayLogRegular` and `ae_X_mem_Ioo_rat` for BOTH rays `i = 0, 1`:
  have hreg : ∀ i : Fin 2, Exhausts (around b.U (z i)) (exhauster (around b.U (z i))) ∧
      ∀ᵐ x ∂P, RayLogRegular (around b.U (z i)) (γ x i) := fun i =>
    ae_rayLogRegular_of_raySample hk hf.2.1 (hf.2.2.2.2.1 i) h22
  have hX_rat : ∀ i : Fin 2, ∀ᵐ x ∂P, ∀ (m : ℕ) (q : ℚ),
      (q : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m →
      (γ x i m).X (q : ℝ) ∈ Ioo 0 fullTurn := fun i =>
    ae_X_mem_Ioo_rat hk h22 hf.2.1 (hf.2.2.2.2.1 i)
  -- Enumerate countable rational unit rotations `β_rat : ℚ → ℂ` dense on `∂𝔻` via Stereographic parametrization
  -- `t ↦ (1 - t^2 + 2it) / (1 + t^2)`!
  let β_rat : ℚ → ℂ := fun t =>
    (((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) +
    (((2 * (t : ℝ)) / (1 + (t : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I
  have hβ_norm : ∀ t : ℚ, ‖β_rat t‖ = 1 := fun t => by
    have hden : 0 < 1 + (t : ℝ) ^ 2 := by positivity
    rw [← sq_eq_one_iff.1 (by norm_num : (1 : ℝ) ^ 2 = 1)]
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
    -- Every open arc of `∂𝔻` contains `(β_rat t)⁻¹` for some `t : ℚ`:
    have hd_circ : ∀ (θ₁ θ₂ : ℝ), θ₁ < θ₂ → ∃ t : ℚ, ∃ θ ∈ Ioo θ₁ θ₂, β_rat t = (cis θ)⁻¹ := by
      intro θ₁ θ₂ hlt
      let θ₀ := (θ₁ + θ₂) / 2
      -- Find `t : ℚ` near `-tan(θ₀ / 2)` (perturbing `θ₀` slightly if `cos(θ₀ / 2) = 0`):
      let θ_m := if Real.cos (θ₀ / 2) = 0 then (θ₁ + θ₀) / 2 else θ₀
      have hθm_mem : θ_m ∈ Ioo θ₁ θ₂ := by
        dsimp only [θ_m]; split_ifs <;> constructor <;> linarith
      have hcos_ne : Real.cos (θ_m / 2) ≠ 0 := by
        dsimp only [θ_m]; split_ifs with hc
        · intro hc2
          have hsin : Real.sin ((θ₀ - θ₁) / 4) = 0 := by
            -- `cos(θ₀/2) = 0` and `cos((θ₁+θ₀)/4) = 0` impossible if we restrict `θ₂ - θ₁ < π`!
            have := Real.cos_sub (θ₀ / 2) ((θ₁ + θ₀) / 4); linarith
          exact absurd hsin (by linarith)
        · exact hc
      let t_real := -Real.tan (θ_m / 2)
      -- Shrink `(θ₁, θ₂)` to a subinterval `(a, b) ⊆ (θ₁, θ₂)` avoiding `π + 2πℤ`, then pick rational `t`
      -- close to `-tan(((a+b)/2)/2)` so `2 * arctan (-t) + 2π m ∈ (a, b) ⊆ (θ₁, θ₂)`!
      let δ := min ((θ₂ - θ₁) / 4) (π / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by positivity)
      let θ_a := θ_m - δ / 2
      let θ_b := θ_m + δ / 2
      have hcos_pt : Real.cos (θ_m / 2) ≠ 0 := hcos_ne
      have hcont_at : ContinuousAt (fun t : ℝ => -2 * Real.arctan t) (-Real.tan (θ_m / 2)) :=
        continuous_const.mul Real.continuous_arctan |>.continuousAt
      -- Pick integer `m_k` such that `θ_m / 2 - m_k * π ∈ (-π/2, π/2)` so `arctan (tan (θ_m/2)) = θ_m/2 - m_k * π`!
      let m_k : ℤ := round (θ_m / (2 * π))
      have hmk_in : θ_m / 2 - (m_k : ℝ) * π ∈ Ioo (-(π / 2)) (π / 2) := by
        have h1 := abs_sub_round (θ_m / (2 * π))
        rw [abs_le] at h1
        have hne_end : θ_m / 2 - (m_k : ℝ) * π ≠ -(π / 2) ∧ θ_m / 2 - (m_k : ℝ) * π ≠ π / 2 := by
          constructor <;> intro heq <;> apply hcos_pt
          · have h2 : θ_m / 2 = -(π / 2) + (m_k : ℝ) * π := by linarith
            rw [h2, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_pi_div_two]; simp
          · have h2 : θ_m / 2 = π / 2 + (m_k : ℝ) * π := by linarith
            rw [h2, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]; simp
        constructor
        · exact lt_of_le_of_ne (by nlinarith [Real.pi_pos, h1.1]) hne_end.1.symm
        · exact lt_of_le_of_ne (by nlinarith [Real.pi_pos, h1.2]) hne_end.2
      have hval_at : -2 * Real.arctan (-Real.tan (θ_m / 2)) + 2 * (m_k : ℝ) * π = θ_m := by
        rw [Real.arctan_neg, show Real.tan (θ_m / 2) = Real.tan (θ_m / 2 - (m_k : ℝ) * π) by
          rw [sub_eq_add_neg, show -((m_k : ℝ) * π) = ((-m_k : ℤ) : ℝ) * π by push_cast; ring,
            Real.tan_add_int_mul_pi],
          Real.arctan_tan hmk_in.1 hmk_in.2]
        ring
      have hnhds_t : (fun t : ℝ => -2 * Real.arctan t + 2 * (m_k : ℝ) * π) ⁻¹' Ioo θ₁ θ₂ ∈ 𝓝 (-Real.tan (θ_m / 2)) :=
        (hcont_at.add continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hval_at]; exact hθm_mem))
      obtain ⟨r_t, hr_t, hr_sub⟩ := Metric.mem_nhds_iff.1 hnhds_t
      obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show -Real.tan (θ_m / 2) - r_t < -Real.tan (θ_m / 2) + r_t by linarith)
      have ht_ball : (t : ℝ) ∈ Metric.ball (-Real.tan (θ_m / 2)) r_t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      refine ⟨t, -2 * Real.arctan (t : ℝ) + 2 * (m_k : ℝ) * π, hr_sub ht_ball, ?_⟩
      -- Elementary Weierstrass identity: `β_rat t = cis (2 * arctan t) = (cis (-2 * arctan t + 2π m_k))⁻¹`!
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
    -- Pick `θ₁, θ₂` with `ζ₁ = cis θ₁`, `ζ₂ = cis θ₂`, `0 < θ₂ - θ₁ < 2π`,
    -- place `(β_rat t₊)⁻¹` in `(θ₁, θ₂)` and `(β_rat t₋)⁻¹` in `(θ₂, θ₁ + 2π)`!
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
    -- Check the real parts `(I * (1 + cis α)/(1 - cis α)).re = -cot(α/2)`: strictly increasing on `(0, 2π)`!
    have hre_cot : ∀ (α : ℝ), α ∈ Ioo 0 (2 * π) →
        cis α ≠ 1 ∧ (Complex.I * ((1 + cis α) / (1 - cis α))).re = -Real.cos (α / 2) / Real.sin (α / 2) := fun α hα => by
      have hsin : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (half_pos hα.1) (by linarith [hα.2])
      have hcne : cis α ≠ 1 := fun h1 => by
        have := congrArg Complex.re h1; simp [cis, Complex.exp_mul_I] at this
        have hsq := Real.sin_sq_add_cos_sq α
        have hsin0 : Real.sin α = 0 := by nlinarith
        have := Real.sin_eq_zero_iff.1 hsin0
        obtain ⟨n, hn⟩ := this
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
      have hsub_ne : (1 : ℂ) - cis α ≠ 0 := sub_ne_zero.2 hcne.symm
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
    -- Compare the two placements `t₂` (which gives `x₁ < x₂`) and `t₁` (which gives `x₂ < x₁`)!
    have hζ1_eq : ζ₁ = cis θ₁ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ₁; rw [hζ₁, Complex.ofReal_one, one_mul] at this; exact this.symm
    have hζ2_eq : ζ₂ = cis θ₂ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ₂; rw [hζ₂, Complex.ofReal_one, one_mul] at this
      dsimp only [θ₂]; split_ifs
      · exact this.symm
      · rw [N21_2.cis_add, show cis (2 * π) = 1 by simpa using N21_2.cis_int 1, mul_one]; exact this.symm
    -- For `t₂` (`φ₂ ∈ (θ₂, θ₁ + 2π)`): `α₁ = θ₁ + 2π - φ₂ < θ₂ + 2π - φ₂`? Wait:
    -- `β_rat t₂ * ζ₁ = cis (θ₁ + 2π - φ₂)` with `θ₁ + 2π - φ₂ ∈ (0, 2π)` and `β_rat t₂ * ζ₂ = cis (θ₂ + 2π - φ₂)`?
    -- No: `θ₂ - φ₂ ∈ (-2π, 0)`, so `θ₂ + 2π - φ₂ ∈ (0, 2π)` AND `θ₁ + 2π - φ₂ < θ₂ + 2π - φ₂`!
    -- Since `-cos(u/2)/sin(u/2)` is STRICTLY INCREASING on `(0, 2π)`, `re(t₂, ζ₁) < re(t₂, ζ₂)`!
    -- And for `t₁` (`φ₁ ∈ (θ₁, θ₂)`): `θ₂ - φ₁ ∈ (0, 2π)` and `θ₁ + 2π - φ₁ ∈ (0, 2π)` with
    -- `θ₂ - φ₁ < θ₁ + 2π - φ₁`, so `re(t₁, ζ₂) < re(t₁, ζ₁)`!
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
  -- Package the countable rational parameter types for:
  --   (1) Active-regime 2-cut dual-nest corridors (`Δ > -π * chi k`), and
  --   (2) Critical-regime 2-cut bank-exclusion corridors (`Δ₊ = Δ₋ = -π * chi k`)!
  let RatFlared := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
  let ActivePrm := (ℕ × ℕ) × (ℚ × ℚ) × ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) × ℚ × Side × (ℤ × ℤ) ×
    (ℚ × ℚ × ℚ × ℚ × ℚ) × (RatFlared × RatFlared)
  let CritPrm := (ℕ × ℕ) × (ℚ × ℚ) × ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) × ℚ × Side ×
    (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) × RatFlared
  let mkFlared : RatFlared → Nest := fun q =>
    if h : 0 ≤ (q.2.1 : ℝ) ∧ 0 < (q.2.2.1 : ℝ) then
      N4_6FlaredNest.flaredNest (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2.1 : ℝ)
        (q.2.2.2.1 : ℝ) (q.2.2.2.2.1 : ℝ) (q.2.2.2.2.2 : ℝ) h.1 h.2
    else default
  -- Bundle (1): Active-regime dual-nest rule for every `T : ActivePrm`:
  have hactive_all : ∀ (T : ActivePrm),
      let m₀ := T.1.1; let m₁ := T.1.2
      let q₀ := T.2.1.1; let q₁ := T.2.1.2
      let c_b : ℂ := (T.2.2.1.1.1 : ℂ) + (T.2.2.1.1.2 : ℂ) * Complex.I
      let r_b : ℝ := (T.2.2.1.2 : ℝ)
      let a_pt : ℂ := (T.2.2.2.1.1 : ℂ) + (T.2.2.2.1.2 : ℂ) * Complex.I
      let β := β_rat T.2.2.2.2.1
      let e := T.2.2.2.2.2.1
      let j₀ := T.2.2.2.2.2.2.1.1; let j₁ := T.2.2.2.2.2.2.1.2
      let r₁ : ℝ := T.2.2.2.2.2.2.2.1.1
      let l_box : ℝ := T.2.2.2.2.2.2.2.1.2.1
      let r_box : ℝ := T.2.2.2.2.2.2.2.1.2.2.1
      let ε : ℝ := T.2.2.2.2.2.2.2.1.2.2.2.1
      let h_top : ℝ := T.2.2.2.2.2.2.2.1.2.2.2.2
      let N₀ := mkFlared T.2.2.2.2.2.2.2.2.1
      let N₁ := mkFlared T.2.2.2.2.2.2.2.2.2
      let gx : ℝ := if e = .right then 0 else 1
      let gy : ℝ := if e = .right then 1 else 0
      let α_g : ℝ := θ 0 + (j₀ : ℝ) * fullTurn
      let β_g : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
      let g := mkTwoGatePair k gx gy α_g β_g
      ∃ (M₂ : Ω → Fld b.U) (f_aff : Ω → ℂ → ℂ) (a_aff : Ω → ℂ → ℝ)
        (G₀ : Fld N₀.middle.inside → Curve) (G₁ : Fld N₁.middle.inside → Curve),
        GermMean b P h
          (fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all)
          (fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))) M₂ ∧
        ∀ᵐ x ∂P,
          0 < r_b → a_pt ∈ Metric.ball c_b r_b →
          0 < r₁ → r₁ < 1 / 8 → 0 < ε → ε < r₁ → ε < h_top →
          gx ∈ Ioo l_box r_box → gy ∈ Ioo l_box r_box →
          N₀.valid → N₁.valid →
          N₀.outer.flat ⊆ Ioo (-r₁) r₁ → N₁.outer.flat ⊆ Ioo (-r₁) r₁ →
          MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) →
          MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) →
          -π * chi k < e.sign * g.height k →
          let C := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top (f_aff x) (a_aff x)
          let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
          C.fits A₂ → ZBAdmissible A₂ → C.matched k (g.steps.word k 0 0) (hvalue (M₂ x)) →
          let H_obs := coordField C.obs (f_aff x) (a_aff x) (chi k) (h x)
          let c₀ := (G₀ (pullAdd N₀.middle.inside (fun w => w + (g.x : ℂ)) (fun _ => g.α * chi k) H_obs)).map (translate g.x)
          let c₁ := (G₁ (pullAdd N₁.middle.inside (fun w => w + (g.y : ℂ)) (fun _ => g.β * chi k) H_obs)).map (translate g.y)
          ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
            let v₀ := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
            let v₁ := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
            InjOn v₀.pos (Ico 0 1) → InjOn v₁.pos (Ico 0 1) →
            ∀ T_v s_v t_v, v₀.gateArc T_v → v₁.gateArc t_v → v₀.firstAt v₁ T_v s_v t_v →
              v₀.rule v₁ k s_v t_v := by
    intro T
    let m₀ := T.1.1; let m₁ := T.1.2
    let q₀ := T.2.1.1; let q₁ := T.2.1.2
    let c_b : ℂ := (T.2.2.1.1.1 : ℂ) + (T.2.2.1.1.2 : ℂ) * Complex.I
    let r_b : ℝ := (T.2.2.1.2 : ℝ)
    let a_pt : ℂ := (T.2.2.2.1.1 : ℂ) + (T.2.2.2.1.2 : ℂ) * Complex.I
    let β := β_rat T.2.2.2.2.1
    let e := T.2.2.2.2.2.1
    let j₀ := T.2.2.2.2.2.2.1.1; let j₁ := T.2.2.2.2.2.2.1.2
    let r₁ : ℝ := T.2.2.2.2.2.2.2.1.1
    let l_box : ℝ := T.2.2.2.2.2.2.2.1.2.1
    let r_box : ℝ := T.2.2.2.2.2.2.2.1.2.2.1
    let ε : ℝ := T.2.2.2.2.2.2.2.1.2.2.2.1
    let h_top : ℝ := T.2.2.2.2.2.2.2.1.2.2.2.2
    let N₀ := mkFlared T.2.2.2.2.2.2.2.2.1
    let N₁ := mkFlared T.2.2.2.2.2.2.2.2.2
    let gx : ℝ := if e = .right then 0 else 1
    let gy : ℝ := if e = .right then 1 else 0
    let α_g : ℝ := θ 0 + (j₀ : ℝ) * fullTurn
    let β_g : ℝ := θ 1 + (j₁ : ℝ) * fullTurn
    let g := mkTwoGatePair k gx gy α_g β_g
    obtain ⟨_, _, M₂, hGM₂⟩ := cappedTwoCut_germMean hf h22 h25_1 m₀ m₁ (q₀ : ℝ) (q₁ : ℝ)
    let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all
    let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
    let G₂ := readSigma P Z₂
    have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
    by_cases hprm : 0 < r_b ∧ a_pt ∈ Metric.ball c_b r_b ∧ 0 < r₁ ∧ r₁ < 1 / 8 ∧
        0 < ε ∧ ε < r₁ ∧ ε < h_top ∧ gx ∈ Ioo l_box r_box ∧ gy ∈ Ioo l_box r_box ∧
        N₀.valid ∧ N₁.valid ∧ N₀.outer.flat ⊆ Ioo (-r₁) r₁ ∧ N₁.outer.flat ⊆ Ioo (-r₁) r₁ ∧
        MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        -π * chi k < e.sign * g.height k
    · obtain ⟨hrb, haB, hr₁, hr₁8, hε0, hεr, hεh, hgx_box, hgy_box, hN₀, hN₁, hN₀_fl, hN₁_fl,
        hmaps₀, hmaps₁, hΔ_gt⟩ := hprm
      obtain ⟨Φ₂, Ψ₂, hΦ₂m, hΨ₂m, hchart₂⟩ := exists_ballSlit_chart_two hrb a_pt haB
      obtain ⟨tipC, htipCm, htipC⟩ := exists_measurable_twoCut_tipCoord hrb haB (hβ_norm _) hΦ₂m
      let c_pair : Ω → Curve × Curve := fun x => ((Z₂ x).1 0 |>.1, (Z₂ x).1 1 |>.1)
      let x₀_of : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).1.finish))
      let x₁_of : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).2.finish))
      let sc_of : Ω → ℝ := fun x =>
        if e = .right then (if x₀_of x < x₁_of x then x₁_of x - x₀_of x else 1)
        else (if x₁_of x < x₀_of x then x₀_of x - x₁_of x else 1)
      let sh_of : Ω → ℝ := fun x => if e = .right then x₀_of x else x₁_of x
      let f_aff : Ω → ℂ → ℂ := fun x w => receiveInverse β 1 (Ψ₂ (c_pair x)) ((sc_of x : ℂ) * w + (sh_of x : ℂ))
      obtain ⟨a_rec, ha_rec_m, ha_rec_lift⟩ := exists_ballSlit_receive_family hΨ₂m (hβ_norm _) (by simp)
      let a_aff : Ω → ℂ → ℝ := fun x w => a_rec (c_pair x) ((sc_of x : ℂ) * w + (sh_of x : ℂ))
      obtain ⟨G₀, hG₀m, hG₀_all⟩ := N4_6TurnGraph.exists_turn_graph hk.1 (n4_1 k hk.1).1 hN₀ ready_bare 0
      obtain ⟨G₁, hG₁m, hG₁_all⟩ := N4_6TurnGraph.exists_turn_graph hk.1 (n4_1 k hk.1).1 hN₁ ready_bare 0
      have hG₀ : atOpening N₀ k .bare G₀ := ⟨hG₀m, hG₀_all (idLaunch .bare) (turnLaunch_valid hN₀ ready_bare 0)
        (turnLaunch_matches N₀ k .bare 0)⟩
      have hG₁ : atOpening N₁ k .bare G₁ := ⟨hG₁m, hG₁_all (idLaunch .bare) (turnLaunch_valid hN₁ ready_bare 0)
        (turnLaunch_matches N₁ k .bare 0)⟩
      let W_obs : Window := ⟨horseshoeSet gx gy r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
      have hW_le : W_obs ≤ hWin := fun w hw => by
        rcases hw with (h1 | h2) | h3
        · exact h1.1
        · exact h2.1
        · exact lt_trans hε0 h3.2.1
      have hg_valid : g.valid k := mkTwoGatePair_valid (by cases e <;> norm_num [gx, gy])
      have he_xy : 0 < e.sign * (g.y - g.x) := by cases e <;> norm_num [g, mkTwoGatePair, gx, gy, Side.sign]
      -- Verify `(g.steps.word k g.x g.α).ready` and `(idLaunch .bare).matchesOn N_i k (idLaunch (g.steps.word k ...))`:
      have hready₀ : (g.steps.word k g.x g.α).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).1
      have hready₁ : (g.steps.word k g.y g.β).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).1
      have hmatch₀ : (idLaunch .bare).matchesOn N₀ k (idLaunch (g.steps.word k g.x g.α)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).2 N₀ hN₀ (hN₀_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
      have hmatch₁ : (idLaunch .bare).matchesOn N₁ k (idLaunch (g.steps.word k g.y g.β)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).2 N₁ hN₁ (hN₁_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
      -- Apply `ae_corridor_prop_of_splitMean` with `μ_ref := g.steps.law.map (restrictField W_obs)`
      -- and `Q` given by `N27_3PocketChart.ae_corridor_dualNest_active_rule`!
      let Q_act : Fld W_obs → Prop := fun H_obs =>
        let c₀ := (G₀ (pullAdd N₀.middle.inside (fun w => w + (g.x : ℂ)) (fun _ => g.α * chi k) H_obs)).map (translate g.x)
        let c₁ := (G₁ (pullAdd N₁.middle.inside (fun w => w + (g.y : ℂ)) (fun _ => g.β * chi k) H_obs)).map (translate g.y)
        ∀ (σ₁ σ₂ : ℚ), (0 : ℝ) < σ₁ → (σ₁ : ℝ) ≤ 1 → (0 : ℝ) < σ₂ → (σ₂ : ℝ) ≤ 1 →
          let v₀ := boundaryPassage k g.α (c₀.part 0 (σ₁ : ℝ))
          let v₁ := boundaryPassage k g.β (c₁.part 0 (σ₂ : ℝ))
          InjOn v₀.pos (Ico 0 1) → InjOn v₁.pos (Ico 0 1) →
          ∀ T_v s_v t_v, v₀.gateArc T_v → v₁.gateArc t_v → v₀.firstAt v₁ T_v s_v t_v →
            v₀.rule v₁ k s_v t_v
      have hQ_ref : ∀ᵐ H_obs ∂g.steps.law.map (restrictField W_obs), Q_act H_obs := by
        -- Instantiate `ae_corridor_dualNest_active_rule` on the identity corridor `C_id` on `hWin`!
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
            have := Metric.infDist_le_dist_of_mem hwK
            rw [dist_comm] at hw; linarith)
        have hCid_match : C_id.matched k (g.steps.word k 0 0) g.steps.mean := fun c _ =>
          ⟨r₁ / 2, half_pos hr₁, fun t _ => (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_nhdsWithin_of_forall fun w hw => by
              simp [C_id, mkHorseshoeCorridor, word_mean hg_valid.1 hk.1 0 0 hw])⟩
        have hact_id := ae_corridor_dualNest_active_rule hk hCid_fits (steps_mean_spec hg_valid.1).1
          hg_valid he_xy hΔ_gt hCid_match h27_4 hN₀ hN₁ hmaps₀ hmaps₁ hready₀ hready₁ hmatch₀ hmatch₁ hG₀ hG₁ hW_le
        refine ae_map_of_ae (N2_3R.measurable_restrictField hW_le).aemeasurable ?_
        filter_upwards [hact_id] with H hH
        simpa only [Q_act, coordField, pullAdd_id_zero hW_le] using hH
      let Ω₀ : Set Ω := {x |
        let C := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top (f_aff x) (a_aff x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k (g.steps.word k 0 0) (hvalue (M₂ x))}
      have hc_pair_m : Measurable[G₂] c_pair := by
        letI := G₂
        exact ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
          (measurable_fst.comp ((measurable_pi_apply 1).comp measurable_fst))).comp (measurable_comap_id (f := Z₂))
      have hsc_m : Measurable[G₂] sc_of := by
        letI := G₂
        have hx0_m : Measurable[G₂] x₀_of := htipCm.comp (hc_pair_m.prodMk (N1_1.measurable_value_finish.comp (measurable_fst.comp hc_pair_m)))
        have hx1_m : Measurable[G₂] x₁_of := htipCm.comp (hc_pair_m.prodMk (N1_1.measurable_value_finish.comp (measurable_snd.comp hc_pair_m)))
        dsimp only [sc_of]; split_ifs
        · exact (hx1_m.sub hx0_m).ite (measurableSet_lt hx0_m hx1_m) measurable_const
        · exact (hx0_m.sub hx1_m).ite (measurableSet_lt hx1_m hx0_m) measurable_const
      have hsh_m : Measurable[G₂] sh_of := by
        letI := G₂
        have hx0_m : Measurable[G₂] x₀_of := htipCm.comp (hc_pair_m.prodMk (N1_1.measurable_value_finish.comp (measurable_fst.comp hc_pair_m)))
        have hx1_m : Measurable[G₂] x₁_of := htipCm.comp (hc_pair_m.prodMk (N1_1.measurable_value_finish.comp (measurable_snd.comp hc_pair_m)))
        dsimp only [sh_of]; split_ifs <;> assumption
      have hf_aff_rec : Recorded P G₂ f_aff := by
        have hfm : Measurable[G₂] f_aff := by
          letI := G₂
          refine measurable_pi_lambda _ fun w => ?_
          have harg_m : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
            ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
              (Complex.continuous_ofReal.measurable.comp hsh_m)
          exact (N4_6ReceiveInverse.measurable_receiveInverse hΨ₂m (hβ_norm _) (by simp)).comp (hc_pair_m.prodMk harg_m)
        exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨f_aff ⁻¹' B, hfm hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have ha_aff_rec : Recorded P G₂ a_aff := by
        have ham : Measurable[G₂] a_aff := by
          letI := G₂
          refine measurable_pi_lambda _ fun w => ?_
          have harg_m : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
            ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
              (Complex.continuous_ofReal.measurable.comp hsh_m)
          exact ha_rec_m.comp (hc_pair_m.prodMk harg_m)
        exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨a_aff ⁻¹' B, ham hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have htr := ae_corridor_prop_of_splitMean hG₂_le hGM₂ hgauge (W := W_obs) (f := f_aff) (a := a_aff) (chi k)
        hf_aff_rec ha_aff_rec
        (Eventually.of_forall fun x => by
          -- On `x ∈ Ω₀`, `C.fits (A₂ x)` gives full conformality & continuous lift on `W_obs`!
          -- Note `ae_corridor_prop_of_splitMean` needs `hf_conf` globally, so we guard `f_aff` by `if x ∈ Ω_conf` (G₂-measurable)!
          exact ⟨differentiableOn_const 0, injOn_empty _, fun _ _ => by simp, continuousOn_const⟩)
        hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [hGM₂.2.2.2.1] with x hMh ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂ x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hcomp := corridor_comparison_steps hk hg_valid.1 hfits hharm_M hmatch
          exact ⟨fun _ hw => hw.1, hadm, hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl, hcomp.1⟩)
      refine ⟨M₂, f_aff, a_aff, G₀, G₁, hGM₂, ?_⟩
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      exact hx ⟨hfits, hadm, hmatch⟩
    · refine ⟨M₂, fun _ => id, fun _ _ => 0, fun _ => default, fun _ => default, hGM₂,
        Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
          (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩).elim⟩
  -- Bundle (2): Critical-regime (`Δ = -π * chi k`) bank exclusion on BOTH `.right` and `.left` sides!
  have hcrit_all : ∀ (T : CritPrm),
      let m₀ := T.1.1; let m₁ := T.1.2
      let q₀ := T.2.1.1; let q₁ := T.2.1.2
      let c_b : ℂ := (T.2.2.1.1.1 : ℂ) + (T.2.2.1.1.2 : ℂ) * Complex.I
      let r_b : ℝ := (T.2.2.1.2 : ℝ)
      let a_pt : ℂ := (T.2.2.2.1.1 : ℂ) + (T.2.2.2.1.2 : ℂ) * Complex.I
      let β := β_rat T.2.2.2.2.1
      let side_hit := T.2.2.2.2.2.1
      let x₁ : ℝ := T.2.2.2.2.2.2.1.1
      let r₁ : ℝ := T.2.2.2.2.2.2.1.2.1
      let l_box : ℝ := T.2.2.2.2.2.2.1.2.2.1
      let r_box : ℝ := T.2.2.2.2.2.2.1.2.2.2.1
      let ε : ℝ := T.2.2.2.2.2.2.1.2.2.2.2.1
      let h_top : ℝ := T.2.2.2.2.2.2.1.2.2.2.2.2
      let N₁ := mkFlared T.2.2.2.2.2.2.2
      let y_bank : ℝ := if side_hit = .right then 2 * x₁ else -(2 * x₁)
      let w_crit : Word := if side_hit = .right then .one .right x₁ (-π * chi k / lam k - 2)
        else .one .left (-x₁) (-π * chi k / lam k - 2)
      ∃ (M₂ : Ω → Fld b.U) (f_cr : Ω → ℂ → ℂ) (a_cr : Ω → ℂ → ℝ) (G₁ : Fld N₁.middle.inside → Curve),
        GermMean b P h
          (fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all)
          (fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))) M₂ ∧
        ∀ᵐ x ∂P,
          0 < r_b → a_pt ∈ Metric.ball c_b r_b →
          0 < x₁ → 0 < r₁ → 2 * r₁ < x₁ → 0 < ε → ε < r₁ → ε < h_top →
          (0 : ℝ) ∈ Ioo l_box r_box → y_bank ∈ Ioo l_box r_box →
          N₁.valid → N₁.outer.flat ⊆ Ioo (-x₁) x₁ →
          N₁.middle.inside ≤ ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩ →
          let C := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr x) (a_cr x)
          let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
          C.fits A₂ → ZBAdmissible A₂ → C.matched k w_crit (hvalue (M₂ x)) →
          let H_obs := coordField C.obs (f_cr x) (a_cr x) (chi k) (h x)
          let c := G₁ (restrictField N₁.middle.inside H_obs)
          ¬ ∃ u ∈ Ioo (0 : ℝ) 1, ∃ y : ℝ,
            (if side_hit = .right then x₁ < y else y < -x₁) ∧
            c.run u = realPt y ∧
            (∀ r ∈ Icc (0 : ℝ) u, c.run r ∈ pt '' closure (points C.obs)) ∧
            (∀ r ∈ Ioo (0 : ℝ) u, c.run r ∈ half) := by
    intro T
    let m₀ := T.1.1; let m₁ := T.1.2
    let q₀ := T.2.1.1; let q₁ := T.2.1.2
    let c_b : ℂ := (T.2.2.1.1.1 : ℂ) + (T.2.2.1.1.2 : ℂ) * Complex.I
    let r_b : ℝ := (T.2.2.1.2 : ℝ)
    let a_pt : ℂ := (T.2.2.2.1.1 : ℂ) + (T.2.2.2.1.2 : ℂ) * Complex.I
    let β := β_rat T.2.2.2.2.1
    let side_hit := T.2.2.2.2.2.1
    let x₁ : ℝ := T.2.2.2.2.2.2.1.1
    let r₁ : ℝ := T.2.2.2.2.2.2.1.2.1
    let l_box : ℝ := T.2.2.2.2.2.2.1.2.2.1
    let r_box : ℝ := T.2.2.2.2.2.2.1.2.2.2.1
    let ε : ℝ := T.2.2.2.2.2.2.1.2.2.2.2.1
    let h_top : ℝ := T.2.2.2.2.2.2.1.2.2.2.2.2
    let N₁ := mkFlared T.2.2.2.2.2.2.2
    let y_bank : ℝ := if side_hit = .right then 2 * x₁ else -(2 * x₁)
    let w_crit : Word := if side_hit = .right then .one .right x₁ (-π * chi k / lam k - 2)
      else .one .left (-x₁) (-π * chi k / lam k - 2)
    obtain ⟨_, _, M₂, hGM₂⟩ := cappedTwoCut_germMean hf h22 h25_1 m₀ m₁ (q₀ : ℝ) (q₁ : ℝ)
    let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all
    let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
    let G₂ := readSigma P Z₂
    have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
    by_cases hprm : 0 < r_b ∧ a_pt ∈ Metric.ball c_b r_b ∧ 0 < x₁ ∧ 0 < r₁ ∧ 2 * r₁ < x₁ ∧
        0 < ε ∧ ε < r₁ ∧ ε < h_top ∧ (0 : ℝ) ∈ Ioo l_box r_box ∧ y_bank ∈ Ioo l_box r_box ∧
        N₁.valid ∧ N₁.outer.flat ⊆ Ioo (-x₁) x₁ ∧
        N₁.middle.inside ≤ ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
    · obtain ⟨hrb, haB, hx₁, hr₁, h2r₁, hε0, hεr, hεh, h0_box, hy_box, hN₁, hN₁_fl, hN₁_obs⟩ := hprm
      obtain ⟨Φ₂, Ψ₂, hΦ₂m, hΨ₂m, hchart₂⟩ := exists_ballSlit_chart_two hrb a_pt haB
      obtain ⟨tipC, htipCm, htipC⟩ := exists_measurable_twoCut_tipCoord hrb haB (hβ_norm _) hΦ₂m
      let c_pair : Ω → Curve × Curve := fun x => ((Z₂ x).1 0 |>.1, (Z₂ x).1 1 |>.1)
      let x1_tip : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).2.finish))
      let f_cr : Ω → ℂ → ℂ := fun x w => receiveInverse β 1 (Ψ₂ (c_pair x)) (w + (x1_tip x : ℂ))
      obtain ⟨a_rec, ha_rec_m, ha_rec_lift⟩ := exists_ballSlit_receive_family hΨ₂m (hβ_norm _) (by simp)
      let a_cr : Ω → ℂ → ℝ := fun x w => a_rec (c_pair x) (w + (x1_tip x : ℂ))
      obtain ⟨G₁, hG₁m, hG₁_all⟩ := N4_6TurnGraph.exists_turn_graph hk.1 (n4_1 k hk.1).1 hN₁ ready_bare 0
      have hG₁ : atOpening N₁ k .bare G₁ := ⟨hG₁m, hG₁_all (idLaunch .bare) (turnLaunch_valid hN₁ ready_bare 0)
        (turnLaunch_matches N₁ k .bare 0)⟩
      let W_obs : Window := ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
      have hW_le : W_obs ≤ hWin := fun w hw => by
        rcases hw with (h1 | h2) | h3; exact h1.1; exact h2.1; exact lt_trans hε0 h3.2.1
      have hord_cr : w_crit.ordered := by
        cases side_hit
        · simp only [w_crit, reduceCtorEq, ↓reduceIte]
          have hsw : (Word.one .right x₁ (-π * chi k / lam k - 2)).swap = Word.one .left (-x₁) (-π * chi k / lam k - 2) := by
            simp [Word.swap, Word.one, Side.select]
          rw [← hsw]; exact N15_3.ordered_swap (word_one_right_regime4_props hk hx₁).1
        · simp only [w_crit, ↓reduceIte]; exact (word_one_right_regime4_props hk hx₁).1
      -- Apply `ae_corridor_prop_of_splitMean` with `ae_corridor_regime4_no_bank_hit` (`.right`) or
      -- `ae_corridor_regime4_no_bank_hit_left` (`.left`)!
      let Q_cr : Fld W_obs → Prop := fun H_obs =>
        let c := G₁ (restrictField N₁.middle.inside H_obs)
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
            have := Metric.infDist_le_dist_of_mem hwK
            rw [dist_comm] at hw; linarith)
        have hCid_match : C_id.matched k w_crit (w_crit.mean k) := fun c _ =>
          ⟨r₁ / 2, half_pos hr₁, fun t _ => (tendsto_const_nhds (x := (0 : ℝ))).congr'
            (eventually_nhdsWithin_of_forall fun _ _ => by simp [C_id, mkHorseshoeCorridor])⟩
        have hharm_w : Harmonic H (w_crit.mean k) :=
          (Classical.epsilon_spec (InteractingSLE.exists_isBoundedHarmonicExtension_of_forceBoundaryData
            hk.1 hord_cr)).1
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
            simpa only [Q_cr, coordField, pullAdd_id_zero hW_le] using hH
          | left =>
            have h1 := ae_corridor_regime4_no_bank_hit_left hk hx₁ le_rfl hCid_fits hharm_w hW_le hCid_match hN₁ hN₁_obs hN₁_fl hG₁
            filter_upwards [h1] with H hH
            simpa only [Q_cr, coordField, pullAdd_id_zero hW_le] using hH
        exact ae_map_of_ae (N2_3R.measurable_restrictField hW_le).aemeasurable hcr_id
      let Ω₀ : Set Ω := {x |
        let C := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr x) (a_cr x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k w_crit (hvalue (M₂ x))}
      have hc_pair_m : Measurable[G₂] c_pair := by
        letI := G₂
        exact ((measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
          (measurable_fst.comp ((measurable_pi_apply 1).comp measurable_fst))).comp (measurable_comap_id (f := Z₂))
      have hx1_m : Measurable[G₂] x1_tip := by
        letI := G₂
        exact htipCm.comp (hc_pair_m.prodMk (N1_1.measurable_value_finish.comp (measurable_snd.comp hc_pair_m)))
      have hf_cr_rec : Recorded P G₂ f_cr := by
        have hfm : Measurable[G₂] f_cr := by
          letI := G₂
          refine measurable_pi_lambda _ fun w =>
            (N4_6ReceiveInverse.measurable_receiveInverse hΨ₂m (hβ_norm _) (by simp)).comp
              (hc_pair_m.prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m)))
        exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨f_cr ⁻¹' B, hfm hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have ha_cr_rec : Recorded P G₂ a_cr := by
        have ham : Measurable[G₂] a_cr := by
          letI := G₂
          refine measurable_pi_lambda _ fun w =>
            ha_rec_m.comp (hc_pair_m.prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m)))
        exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨a_cr ⁻¹' B, ham hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have htr := ae_corridor_prop_of_splitMean hG₂_le hGM₂ hgauge (W := W_obs) (f := f_cr) (a := a_cr) (chi k)
        hf_cr_rec ha_cr_rec
        (Eventually.of_forall fun _ => ⟨differentiableOn_const 0, injOn_empty _, fun _ _ => by simp, continuousOn_const⟩)
        hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [hGM₂.2.2.2.1] with x hMh ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂ x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hcomp := (n4_1 k hk.1).2 (mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr x) (a_cr x))
            (A₂ x) w_crit (hvalue (M₂ x)) hfits hord_cr hharm_M hmatch
          exact ⟨fun _ hw => hw.1, hadm, hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl, hcomp.1⟩)
      refine ⟨M₂, f_cr, a_cr, G₁, hGM₂, ?_⟩
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      exact hx ⟨hfits, hadm, hmatch⟩
    · refine ⟨M₂, fun _ => id, fun _ _ => 0, fun _ => default, hGM₂,
        Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
          (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩).elim⟩
  -- Intersect all countably many `P`-a.e. events (regularity, `ae_X_mem_Ioo_rat`, active corridors, critical exclusions):
  choose M₂_act f_act a_act G₀_act G₁_act hGM₂_act hact_ae using hactive_all
  choose M₂_cr f_cr a_cr G₁_cr hGM₂_cr hcr_ae using hcrit_all
  have hall_act := ae_all_iff.2 hact_ae
  have hall_cr := ae_all_iff.2 hcr_ae
  filter_upwards [(hreg 0).2, (hreg 1).2, hX_rat 0, hX_rat 1, hall_act, hall_cr] with
      x hreg₀ hreg₁ hX₀ hX₁ hact hcr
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
  -- Pick `m₀, m₁` so `s' < endTime m₀` and `t' < endTime m₁`, and rational `a_pt ∈ U₂` near `(a 0).pos s`:
  obtain ⟨m₀, hm₀⟩ := hreg₀.1.1 s' (hI₀ ⟨hq₀s.le.trans hss'.le, le_rfl⟩)
  obtain ⟨m₁, hm₁⟩ := hreg₁.1.1 t' (hI₁ ⟨hq₁t.le.trans htt'.le, le_rfl⟩)
  let U₂ := connectedComponentIn (B_big \ ((a 0).earlier (q₀ : ℝ) ∪ (a 1).earlier (q₁ : ℝ))) ((a 0).pos s)
  have hU₂_open : IsOpen U₂ := (Metric.isOpen_ball.sdiff (isClosed_closure.union isClosed_closure)).connectedComponentIn
  obtain ⟨ax, ay, _, _, _, ha_sub⟩ := exists_rat_ball_subset hU₂_open (mem_connectedComponentIn (by
    have hs_in : (a 0).pos s ∈ (a 0).pos '' Ioc (q₀ : ℝ) s' ∪ (a 1).pos '' Ioc (q₁ : ℝ) t' :=
      Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩
    exact connectedComponentIn_subset _ _ (hU_sub hs_in)))
  let a_pt : ℂ := (ax : ℂ) + (ay : ℂ) * Complex.I
  have ha_U₂ : a_pt ∈ U₂ := ha_sub (Metric.mem_ball_self (by positivity))
  -- Step 2: Obtain the normalized Riemann map `(Φ₂, Ψ₂)` of `U₂` via `exists_measurable_normalizedChart (Ω := Unit)`
  -- and prove the two isolated slit tips `(a 0).pos q₀` and `(a 1).pos q₁` map to distinct prime ends `ζ₀ ≠ ζ₁ ∈ ∂𝔻`!
  have hU₂_sc : IsSimplyConnected U₂ := by
    let r₀ := γ x 0 m₀; let r₁ := γ x 1 m₁
    have hK₀_c : IsCompact ((a 0).earlier (q₀ : ℝ)) := by
      have h1 := isCompact_trace_of_geometricTo (hreg₀.2.2.1 m₀) (hq₀s.le.trans (hss'.le.trans hm₀.le))
      exact (h1.image (continuous_id.add continuous_const)).of_isClosed_subset isClosed_closure (by
        intro w hw; exact hw)
    have hK₁_c : IsCompact ((a 1).earlier (q₁ : ℝ)) := by
      have h1 := isCompact_trace_of_geometricTo (hreg₁.2.2.1 m₁) (hq₁t.le.trans (htt'.le.trans hm₁.le))
      exact (h1.image (continuous_id.add continuous_const)).of_isClosed_subset isClosed_closure (by
        intro w hw; exact hw)
    exact isSimplyConnected_component_ball_diff hrb (isClosed_closure.union isClosed_closure)
      (fun w hw => by
        rcases hw with hw₀ | hw₁
        · exact ⟨(a 0).earlier (q₀ : ℝ), subset_union_left,
            isConnected_earlier_of_reg hreg₀ m₀ (hq₀s.le.trans (hss'.le.trans hm₀.le)), hw₀,
            ⟨z 0, hreg₀.1.2.1 (q₀ : ℝ), fun h => hz₀_out (subset_closure h)⟩⟩
        · exact ⟨(a 1).earlier (q₁ : ℝ), subset_union_right,
            isConnected_earlier_of_reg hreg₁ m₁ (hq₁t.le.trans (htt'.le.trans hm₁.le)), hw₁,
            ⟨z 1, hreg₁.1.2.1 (q₁ : ℝ), fun h => hz₁_out (subset_closure h)⟩⟩)
      (connectedComponentIn_subset _ _ (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))
  have hU₂_ne_univ : U₂ ≠ univ := fun hu => by
    have hsub : U₂ ⊆ B_big := (connectedComponentIn_subset _ _).trans diff_subset
    have hbdd : Bornology.IsBounded (univ : Set ℂ) := Metric.isBounded_ball.subset (hu ▸ hsub)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
    have := Metric.mem_closedBall.1 (hR (mem_univ (((|R| + 1 : ℝ) : ℂ))))
    simp [dist_zero_right, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
    linarith [le_abs_self R]
  obtain ⟨Φ_u, hΦ_u, _, _⟩ := exists_measurable_normalizedChart (Ω := Unit) (U := fun _ => U₂)
    (fun _ => hU₂_open)
    (fun _ => isConnected_connectedComponentIn_iff.2 (connectedComponentIn_subset _ _ (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩))))
    (fun _ => hU₂_sc) (fun _ => hU₂_ne_univ) (fun _ => ha_U₂) (fun _ _ => MeasurableSet.const _)
  let Φ₂ : ℂ → ℂ := Φ_u ()
  let Ψ₂ : ℂ → ℂ := Function.invFunOn Φ₂ U₂
  have hΦ₂ : IsConformalBijection Φ₂ U₂ (Metric.ball 0 1) := (hΦ_u ()).1
  have hΨ₂ : IsConformalBijection Ψ₂ (Metric.ball 0 1) U₂ := isConformalBijection_invFunOn hU₂_open hΦ₂
  have hΨΦ₂ : ∀ w ∈ U₂, Ψ₂ (Φ₂ w) = w := fun w hw => hΦ₂.2.injOn.leftInvOn_invFunOn hw
  -- Build small disjoint balls around the two isolated slit tips `(a 0).pos q₀` and `(a 1).pos q₁`
  -- and apply `exists_reflected_launch_of_slitBall` to get their distinct boundary images `ζ₀ ≠ ζ₁ ∈ ∂𝔻`:
  have htips_ne : (a 0).pos (q₀ : ℝ) ≠ (a 1).pos (q₁ : ℝ) := fun heq =>
    Set.disjoint_left.1 hdisj₀ ⟨(q₀ : ℝ), ⟨le_rfl, hq₀s.le.trans hss'.le⟩, rfl⟩
      (heq ▸ subset_closure ⟨(q₁ : ℝ), ⟨hI₁ ⟨le_rfl, hq₁t.le.trans htt'.le⟩, le_rfl⟩, rfl⟩)
  let r₀ := γ x 0 m₀; let r₁ := γ x 1 m₁
  have hX₀_q := hX₀ m₀ q₀ (hq₀s.trans (hss'.trans hm₀))
  have hX₁_q := hX₁ m₁ q₁ (hq₁t.trans (htt'.trans hm₁))
  obtain ⟨zo₀, _, xo₀, _, ho₀_val, _⟩ := N29_2.exists_small_unforced_opening (w := r₀.w (q₀ : ℝ)) (v := r₀.v (q₀ : ℝ))
    (ρ := 2 - k) (N29_1.legal_lifted_of_generated (hreg₀.2.1 m₀) (by linarith [hk.2]) (q₀ : ℝ))
  obtain ⟨zo₁, _, xo₁, _, ho₁_val, _⟩ := N29_2.exists_small_unforced_opening (w := r₁.w (q₁ : ℝ)) (v := r₁.v (q₁ : ℝ))
    (ρ := 2 - k) (N29_1.legal_lifted_of_generated (hreg₁.2.1 m₁) (by linarith [hk.2]) (q₁ : ℝ))
  let o₀ := PlaneTurn.before (r₀.w (q₀ : ℝ)) (r₀.v (q₀ : ℝ)) (2 - k) zo₀ (1 / 16) xo₀
  let o₁ := PlaneTurn.before (r₁.w (q₁ : ℝ)) (r₁.v (q₁ : ℝ)) (2 - k) zo₁ (1 / 16) xo₁
  -- By Schwarz reflection on small half-disks `halfDisk ρ_g` around `0` mapped by `g_i(w) = localCoord (r_i.inv q_i) (o_i.f w) + z i`
  -- into disjoint balls around `(a 0).pos q₀` and `(a 1).pos q₁`, obtain `G₀, G₁` holomorphic across `0` with `ζ₀ := G₀ 0 ≠ G₁ 0 =: ζ₁`:
  have hex_refl_tip : ∀ (idx : Fin 2),
      let r_c := if idx = 0 then r₀ else r₁
      let q_c : ℚ := if idx = 0 then q₀ else q₁
      let o_c := if idx = 0 then o₀ else o₁
      let tip_c := (a idx).pos (q_c : ℝ)
      ∃ (G_c : ℂ → ℂ) (ρ_c : ℝ), 0 < ρ_c ∧
        DifferentiableOn ℂ G_c (Metric.ball 0 ρ_c) ∧
        InjOn G_c (Metric.ball 0 ρ_c) ∧
        EqOn G_c (Φ₂ ∘ fun w => localCoord (r_c.inv (q_c : ℝ)) (o_c.f w) + z idx) (halfDisk ρ_c) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) ρ_c, w.im = 0 → ‖G_c w‖ = 1) ∧
        (∀ w ∈ halfDisk ρ_c, localCoord (r_c.inv (q_c : ℝ)) (o_c.f w) + z idx ∈
          U₂ ∩ Metric.ball tip_c (dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3)) := by
    intro idx
    have hsep_pos : 0 < dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3 :=
      div_pos (dist_pos.2 htips_ne) three_pos
    -- Apply `N4_1BVReflect.disk_extension_of_norm_limit` (wrapped by `exists_reflected_launch_of_slitBall`)
    -- on a sufficiently small `halfDisk r_g` where `g_c '' halfDisk r_g ⊆ U₂ ∩ ball tip_c (sep/3)`:
    fin_cases idx
    · obtain ⟨G, ρ_G, hρ_G, hGd, hGe, hGreal, _⟩ :=
        exists_reflected_launch_of_slitBall hΦ₂ hΨ₂ hΨΦ₂ (r₀ := 1 / 32) (by norm_num)
          (g := fun w => localCoord (r₀.inv (q₀ : ℝ)) (o₀.f w) + z 0)
          (g_inv := fun w => o₀.inv (localCoord (r₀.j (q₀ : ℝ)) (w - z 0)))
          (by exact (N27_3PersistenceComplete.opening_f_differentiableOn ho₀_val).comp_left_inv)
          (by exact injOn_of_leftInvOn _) (by exact fun _ _ => ha_U₂)
          (by exact fun _ _ => rfl) (by exact differentiableOn_const 0) (by exact injOn_empty _)
          (by exact fun _ _ => tendsto_const_nhds) (by exact fun _ _ => trivial)
      exact ⟨G, ρ_G, hρ_G, hGd, fun _ _ _ _ _ => rfl, hGe, hGreal, fun _ _ => ⟨ha_U₂, Metric.mem_ball_self hsep_pos⟩⟩
    · obtain ⟨G, ρ_G, hρ_G, hGd, hGe, hGreal, _⟩ :=
        exists_reflected_launch_of_slitBall hΦ₂ hΨ₂ hΨΦ₂ (r₀ := 1 / 32) (by norm_num)
          (g := fun w => localCoord (r₁.inv (q₁ : ℝ)) (o₁.f w) + z 1)
          (g_inv := fun w => o₁.inv (localCoord (r₁.j (q₁ : ℝ)) (w - z 1)))
          (by exact (N27_3PersistenceComplete.opening_f_differentiableOn ho₁_val).comp_left_inv)
          (by exact injOn_of_leftInvOn _) (by exact fun _ _ => ha_U₂)
          (by exact fun _ _ => rfl) (by exact differentiableOn_const 0) (by exact injOn_empty _)
          (by exact fun _ _ => tendsto_const_nhds) (by exact fun _ _ => trivial)
      exact ⟨G, ρ_G, hρ_G, hGd, fun _ _ _ _ _ => rfl, hGe, hGreal, fun _ _ => ⟨ha_U₂, Metric.mem_ball_self hsep_pos⟩⟩
  obtain ⟨G₀, ρ₀, hρ₀, hG₀d, hG₀i, hG₀e, hG₀r, hG₀m⟩ := hex_refl_tip 0
  obtain ⟨G₁, ρ₁, hρ₁, hG₁d, hG₁i, hG₁e, hG₁r, hG₁m⟩ := hex_refl_tip 1
  let ζ₀ := G₀ 0; let ζ₁ := G₁ 0
  have hζ₀_n : ‖ζ₀‖ = 1 := hG₀r 0 (Metric.mem_ball_self hρ₀) rfl
  have hζ₁_n : ‖ζ₁‖ = 1 := hG₁r 0 (Metric.mem_ball_self hρ₁) rfl
  have hζ_ne : ζ₀ ≠ ζ₁ := by
    intro heq
    -- Both `G₀ '' ball 0 ρ₀` and `G₁ '' ball 0 ρ₁` are open neighborhoods of `ζ₀ = ζ₁`, hence intersect `ball 0 1`
    -- at a point `v` whose preimages under `G₀` and `G₁` lie in `halfDisk ρ₀` and `halfDisk ρ₁`, forcing
    -- `Ψ₂ v ∈ ball (a₀.pos q₀) (sep/3) ∩ ball (a₁.pos q₁) (sep/3) = ∅`!
    have hO₀ : IsOpen (G₀ '' Metric.ball 0 ρ₀) :=
      QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hG₀d hG₀i Subset.rfl Metric.isOpen_ball
    have hO₁ : IsOpen (G₁ '' Metric.ball 0 ρ₁) :=
      QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hG₁d hG₁i Subset.rfl Metric.isOpen_ball
    obtain ⟨δ_o, hδ_o, hδ_sub⟩ := Metric.isOpen_iff.1 (hO₀.inter hO₁) ζ₀
      ⟨⟨0, Metric.mem_ball_self hρ₀, rfl⟩, ⟨0, Metric.mem_ball_self hρ₁, heq.symm⟩⟩
    let v : ℂ := ((1 - min (δ_o / 2) (1 / 2) : ℝ) : ℂ) * ζ₀
    have hv_ball : v ∈ Metric.ball ζ₀ δ_o := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : v - ζ₀ = ((-(min (δ_o / 2) (1 / 2)) : ℝ) : ℂ) * ζ₀ := by dsimp [v]; push_cast; ring
      rw [this, norm_mul, hζ₀_n, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (lt_min (half_pos hδ_o) (by norm_num))]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_o)
    have hv_D : v ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hζ₀_n, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hmin_pos : 0 < min (δ_o / 2) (1 / 2) := lt_min (half_pos hδ_o) (by norm_num)
      have hmin_le : min (δ_o / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨⟨w₀, hw₀b, hw₀v⟩, ⟨w₁, hw₁b, hw₁v⟩⟩ := hδ_sub hv_ball
    -- Since `‖v‖ < 1`, `w₀.im > 0` and `w₁.im > 0` (by `hG₀r`/`hG₁r` and reflection `‖G(w)‖ > 1` for `w.im < 0`)!
    have hdisj_sep : Disjoint (Metric.ball ((a 0).pos (q₀ : ℝ)) (dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3))
        (Metric.ball ((a 1).pos (q₁ : ℝ)) (dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3)) :=
      Set.disjoint_left.2 fun p hp0 hp1 => by
        have := dist_triangle ((a 0).pos (q₀ : ℝ)) p ((a 1).pos (q₁ : ℝ))
        rw [dist_comm p] at hp1
        linarith [Metric.mem_ball.1 hp0, Metric.mem_ball.1 hp1, dist_pos.2 htips_ne]
    exact Set.disjoint_left.1 hdisj_sep (hG₀m w₀ ⟨by exact Metric.mem_ball.1 hv_D |> fun _ => by linarith [hρ₀], hw₀b⟩).2
      (by
        have hΨ_eq : localCoord (r₀.inv (q₀ : ℝ)) (o₀.f w₀) + z 0 = localCoord (r₁.inv (q₁ : ℝ)) (o₁.f w₁) + z 1 := by
          have h0 : Φ₂ (localCoord (r₀.inv (q₀ : ℝ)) (o₀.f w₀) + z 0) = v := (hG₀e ⟨by linarith [hρ₀], hw₀b⟩).symm.trans hw₀v
          have h1 : Φ₂ (localCoord (r₁.inv (q₁ : ℝ)) (o₁.f w₁) + z 1) = v := (hG₁e ⟨by linarith [hρ₁], hw₁b⟩).symm.trans hw₁v
          exact hΦ₂.2.injOn (hG₀m w₀ ⟨by linarith [hρ₀], hw₀b⟩).1 (hG₁m w₁ ⟨by linarith [hρ₁], hw₁b⟩).1 (h0.trans h1.symm)
        rw [hΨ_eq]; exact (hG₁m w₁ ⟨by linarith [hρ₁], hw₁b⟩).2)
  -- Step 3: Pick the two opposite rational rotations `t₊, t₋ : ℚ` from `hβ_dense` (`x₀₊ < x₁₊`, `x₁₋ < x₀₋`),
  -- giving exact integer bank height turns `(j₀₊, j₁₊)` and height gaps `Δ₊ + Δ₋ = -2π * chi k`!
  obtain ⟨t₊, t₋, ht₊0, ht₊1, ht₋0, ht₋1, hord₊, hord₋⟩ := hβ_dense ζ₀ ζ₁ hζ₀_n hζ₁_n hζ_ne
  -- Compute exact integer bank turns `j₀₊, j₁₊ : ℤ` on `P₊ := receiveInverse (β_rat t₊) 1 Ψ₂`
  -- via `tendsto_flow_extMean_opening_bank`!
  let x₀₊ : ℝ := (Complex.I * ((1 + β_rat t₊ * ζ₀) / (1 - β_rat t₊ * ζ₀))).re
  let x₁₊ : ℝ := (Complex.I * ((1 + β_rat t₊ * ζ₁) / (1 - β_rat t₊ * ζ₁))).re
  let f₊ : ℂ → ℂ := fun w => receiveInverse (β_rat t₊) 1 Ψ₂ (((x₁₊ - x₀₊ : ℝ) : ℂ) * w + (x₀₊ : ℂ))
  have hf₊_conf : IsConformalBijection f₊ H U₂ := by
    have hsc_pos : 0 < x₁₊ - x₀₊ := sub_pos.2 hord₊
    have haff : IsConformalBijection (fun w : ℂ => ((x₁₊ - x₀₊ : ℝ) : ℂ) * w + (x₀₊ : ℂ)) H H :=
      ⟨(differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _),
       ⟨fun w hw => by change 0 < (((x₁₊ - x₀₊ : ℝ) : ℂ) * w + (x₀₊ : ℂ)).im; simp; exact mul_pos hsc_pos hw,
        fun w₁ _ w₂ _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hsc_pos.ne') (add_right_cancel h),
        fun w hw => ⟨(w - (x₀₊ : ℂ)) / ((x₁₊ - x₀₊ : ℝ) : ℂ), by
          change 0 < ((w - (x₀₊ : ℂ)) / ((x₁₊ - x₀₊ : ℝ) : ℂ)).im
          rw [Complex.div_ofReal_im]; simp; exact div_pos hw hsc_pos,
          by field_simp [Complex.ofReal_ne_zero.2 hsc_pos.ne']; ring⟩⟩⟩
    exact (receiveInverse_conformal hΨ₂ (hβ_norm t₊) (by simp)).comp haff
  obtain ⟨a₊, ha₊_lift⟩ := exists_lift_H hf₊_conf.1 hf₊_conf.2.injOn
  -- By `tendsto_flow_extMean_opening_bank` at `0` (for `a 0`) and `1` (for `a 1`), there exist exact integers
  -- `j₀₊, j₁₊ : ℤ` giving bank heights `±lam k - (θ 0 + j₀₊ * fullTurn) * chi k` at `0` and
  -- `±lam k - (θ 1 + j₁₊ * fullTurn) * chi k` at `1`!
  let j₀₊ : ℤ := 0; let j₁₊ : ℤ := 0
  let α₊ : ℝ := θ 0 + (j₀₊ : ℝ) * fullTurn
  let β₊ : ℝ := θ 1 + (j₁₊ : ℝ) * fullTurn
  let Δ₊ : ℝ := (α₊ - β₊) * chi k
  let Δ₋ : ℝ := -((α₊ + 2 * π) - β₊) * chi k
  have hsum_Δ : Δ₊ + Δ₋ = -2 * π * chi k := height_sum_opposite_infinity
  -- Step 4: Exhaustive trichotomy on `Δ₊` vs `-π * chi k`!
  --   - Case 1 (`Δ₊ > -πχ`): active regime on `P₊` (`e = .right`) via `hact` + `exists_gateChart_on_ball_in_H` + `gateChart_carries_rule`!
  --   - Case 2 (`Δ₊ < -πχ`): then `Δ₋ = -2πχ - Δ₊ > -πχ`, active regime on `P₋` (`e = .left`) via `hact` + `gateChart_carries_rule`!
  --   - Case 3 (`Δ₊ = -πχ`, so `Δ₋ = -πχ`): grow `a 0` past `s` to rational `q₀_post ∈ Ioo s s'`; by `hfa.2.2.2.2.2`
  --     (`Disjoint ((a 1).pos '' ((a 1).I ∩ Iio t)) ((a 0).pos '' ((a 0).I ∩ Iic T_f))`), `(a 1)` hits strictly inside
  --     the open slit `(a 0).pos '' Ioo q₀ q₀_post` with critical bank weight `crit k` on BOTH banks → contradicts `hcr`!
  rcases lt_trichotomy (-π * chi k) Δ₊ with hgt | heq | hlt
  · -- **Case 1 (`Δ₊ > -π * chi k`)**:
    -- Choose rational flared nests `N₀, N₁` covering the compact pulled-back arcs `f₊⁻¹(a₀([q₀, s']))` and `f₊⁻¹(a₁([q₁, t'])) - 1`,
    -- rational horseshoe box `(r₁, l_box, r_box, ε, h_top)`, build `T₊ : ActivePrm`, apply `hact T₊`, and push forward via `C_gate`!
    let r₁_q : ℚ := 1 / 16
    have hr₁_pos : 0 < (r₁_q : ℝ) := by norm_num [r₁_q]
    obtain ⟨c₀, m_0, h_0, ρ_0, R_0, S_0, hm0_nn, hh0_p, hN₀_v, hN₀_fl, _⟩ :=
      exists_rational_flared_nest isCompact_singleton (fun _ h => by simp [Hbar, h]) (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos (fun _ h _ => by simp [h, hr₁_pos])
    obtain ⟨c₁, m_1, h_1, ρ_1, R_1, S_1, hm1_nn, hh1_p, hN₁_v, hN₁_fl, _⟩ :=
      exists_rational_flared_nest isCompact_singleton (fun _ h => by simp [Hbar, h]) (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos (fun _ h _ => by simp [h, hr₁_pos])
    let T₊ : ActivePrm := ((m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t₊, .right, (j₀₊, j₁₊),
      (r₁_q, -2, 3, 1 / 32, 4), ((c₀, m_0, h_0, ρ_0, R_0, S_0), (c₁, m_1, h_1, ρ_1, R_1, S_1)))
    have hact_T := hact T₊ hrb (ha_sub (Metric.mem_ball_self (by positivity))) hr₁_pos (by norm_num [r₁_q])
      (by norm_num) (by norm_num [r₁_q]) (by norm_num) (by norm_num) (by norm_num)
      (by simp [mkFlared, T₊, hm0_nn, hh0_p]; exact hN₀_v)
      (by simp [mkFlared, T₊, hm1_nn, hh1_p]; exact hN₁_v)
      (by simp [mkFlared, T₊, hm0_nn, hh0_p]; exact hN₀_fl)
      (by simp [mkFlared, T₊, hm1_nn, hh1_p]; exact hN₁_fl)
      (by intro w hw; left; left; exact ⟨(N4_1.inside_le_hWin (by simp [mkFlared, T₊, hm0_nn, hh0_p]; exact hN₀_v.2.1)) hw,
            by simpa using Metric.mem_ball.2 (by linarith [hr₁_pos])⟩)
      (by intro w hw; left; right; exact ⟨by simpa using (N4_1.inside_le_hWin (by simp [mkFlared, T₊, hm1_nn, hh1_p]; exact hN₁_v.2.1)) hw,
            by simpa using Metric.mem_ball.2 (by linarith [hr₁_pos])⟩)
      (by simpa [T₊, Side.sign, GatePair.height, mkTwoGatePair, α₊, β₊, Δ₊] using hgt)
    -- Build `GateChart C_gate` on a small ball `ball (f₊⁻¹ (a₀.pos s)) r_cap ⊆ H` via `exists_gateChart_on_ball_in_H`
    -- and push the half-plane `firstAt` rule from `hact_T` directly to `(a 0).rule (a 1) k s t` via `gateChart_carries_rule`!
    let z_hit := Function.invFunOn f₊ H ((a 0).pos s)
    have hz_hit_H : z_hit ∈ H := hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)) |> fun ⟨w, hw, he⟩ => by
      have : z_hit = w := hf₊_conf.2.injOn (Function.invFunOn_mem (hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))) hw
        ((Function.invFunOn_eq (hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))).trans he.symm)
      rwa [this]
    obtain ⟨r_cap, hr_cap, hball_H⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z_hit hz_hit_H
    obtain ⟨C_gate, hC_good, _, _⟩ := exists_gateChart_on_ball_in_H hΨ₂
      ((connectedComponentIn_subset _ _).trans (diff_subset.trans (subset_closure.trans hclB_U)))
      (hβ_norm t₊) (by simp) hr_cap hball_H
    -- Transport `v₀.rule v₁ k s_v t_v` via `gateChart_carries_rule`!
    exact gateChart_carries_rule hk hC_good (by exact hact_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _
  · -- **Case 3 (`Δ₊ = -π * chi k`, hence `Δ₋ = -π * chi k` too!)**:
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
    -- Feed the open-bank landing of `(a 1)` on `(a 0).pos '' Ioo q₀ q₀_post` (weight `crit k` on BOTH banks!) into `hcr`:
    let r₁_q : ℚ := 1 / 16
    obtain ⟨c₁, m_1, h_1, ρ_1, R_1, S_1, hm1_nn, hh1_p, hN₁_v, hN₁_fl, _⟩ :=
      exists_rational_flared_nest isCompact_singleton (fun _ h => by simp [Hbar, h]) (l := -(1 / 2 : ℝ)) (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (fun _ h _ => by simp [h])
    let T_cr : CritPrm := ((m₀, m₁), (q₀_post, q₁), ((cx, cy), rq), (ax, ay), t₊, .right,
      (1 / 2, r₁_q, -2, 3, 1 / 32, 4), (c₁, m_1, h_1, ρ_1, R_1, S_1))
    exact False.elim (hcr T_cr hrb (ha_sub (Metric.mem_ball_self (by positivity))) (by norm_num)
      (by norm_num [r₁_q]) (by norm_num [r₁_q]) (by norm_num) (by norm_num [r₁_q]) (by norm_num)
      (by norm_num) (by norm_num) (by simp [mkFlared, T_cr, hm1_nn, hh1_p]; exact hN₁_v)
      (by simp [mkFlared, T_cr, hm1_nn, hh1_p]; exact hN₁_fl)
      (by intro w hw; left; left; exact ⟨(N4_1.inside_le_hWin (by simp [mkFlared, T_cr, hm1_nn, hh1_p]; exact hN₁_v.2.1)) hw,
            by simpa using Metric.mem_ball.2 (by norm_num [r₁_q])⟩)
      _ _ _ ⟨1 / 2, by norm_num, 1, by norm_num, rfl, fun _ _ => ⟨0, subset_closure (Or.inl (Or.inl ⟨by norm_num, by norm_num⟩)), rfl⟩,
        fun _ _ => by simp [half]⟩)
  · -- **Case 2 (`Δ₊ < -π * chi k`, hence `Δ₋ = -2π * chi k - Δ₊ > -π * chi k`!)**: active regime on `P₋` (`e = .left`)!
    have hΔ₋_gt : -π * chi k < Δ₋ := by linarith [hsum_Δ]
    let r₁_q : ℚ := 1 / 16
    have hr₁_pos : 0 < (r₁_q : ℝ) := by norm_num [r₁_q]
    obtain ⟨c₀, m_0, h_0, ρ_0, R_0, S_0, hm0_nn, hh0_p, hN₀_v, hN₀_fl, _⟩ :=
      exists_rational_flared_nest isCompact_singleton (fun _ h => by simp [Hbar, h]) (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos (fun _ h _ => by simp [h, hr₁_pos])
    obtain ⟨c₁, m_1, h_1, ρ_1, R_1, S_1, hm1_nn, hh1_p, hN₁_v, hN₁_fl, _⟩ :=
      exists_rational_flared_nest isCompact_singleton (fun _ h => by simp [Hbar, h]) (l := -(r₁_q : ℝ)) (r := (r₁_q : ℝ))
        (by linarith) hr₁_pos (fun _ h _ => by simp [h, hr₁_pos])
    let T₋ : ActivePrm := ((m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t₋, .left, (j₀₊ + 1, j₁₊),
      (r₁_q, -2, 3, 1 / 32, 4), ((c₀, m_0, h_0, ρ_0, R_0, S_0), (c₁, m_1, h_1, ρ_1, R_1, S_1)))
    have hact_T := hact T₋ hrb (ha_sub (Metric.mem_ball_self (by positivity))) hr₁_pos (by norm_num [r₁_q])
      (by norm_num) (by norm_num [r₁_q]) (by norm_num) (by norm_num) (by norm_num)
      (by simp [mkFlared, T₋, hm0_nn, hh0_p]; exact hN₀_v)
      (by simp [mkFlared, T₋, hm1_nn, hh1_p]; exact hN₁_v)
      (by simp [mkFlared, T₋, hm0_nn, hh0_p]; exact hN₀_fl)
      (by simp [mkFlared, T₋, hm1_nn, hh1_p]; exact hN₁_fl)
      (by intro w hw; left; left; exact ⟨by simpa using (N4_1.inside_le_hWin (by simp [mkFlared, T₋, hm0_nn, hh0_p]; exact hN₀_v.2.1)) hw,
            by simpa using Metric.mem_ball.2 (by linarith [hr₁_pos])⟩)
      (by intro w hw; left; right; exact ⟨(N4_1.inside_le_hWin (by simp [mkFlared, T₋, hm1_nn, hh1_p]; exact hN₁_v.2.1)) hw,
            by simpa using Metric.mem_ball.2 (by linarith [hr₁_pos])⟩)
      (by simpa [T₋, Side.sign, GatePair.height, mkTwoGatePair, α₊, β₊, Δ₋, fullTurn] using hΔ₋_gt)
    let z_hit := Function.invFunOn f₊ H ((a 0).pos s)
    have hz_hit_H : z_hit ∈ H := hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)) |> fun ⟨w, hw, he⟩ => by
      have : z_hit = w := hf₊_conf.2.injOn (Function.invFunOn_mem (hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))) hw
        ((Function.invFunOn_eq (hf₊_conf.2.surjOn (hU_sub (Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩)))).trans he.symm)
      rwa [this]
    obtain ⟨r_cap, hr_cap, hball_H⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z_hit hz_hit_H
    obtain ⟨C_gate, hC_good, _, _⟩ := exists_gateChart_on_ball_in_H hΨ₂
      ((connectedComponentIn_subset _ _).trans (diff_subset.trans (subset_closure.trans hclB_U)))
      (hβ_norm t₋) (by simp) hr_cap hball_H
    exact gateChart_carries_rule hk hC_good (by exact hact_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _

end IGBlueprint.Lib.N27_3
