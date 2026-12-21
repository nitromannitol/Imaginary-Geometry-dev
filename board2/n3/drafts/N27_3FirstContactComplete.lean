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
    filter_upwards [hodd_2i, hall_pair, hall_one, he_ae, he_rep, hGM₂.2.2.2.1, hGM_i.2.2.2.1] with
        x h2i hpair hone ⟨j_e, _, hγ_seq⟩ ⟨hhasB, _⟩ hMh₂ hMh_i hxE hq_lt hmaps _ _
    have hh_e : Harmonic ((e x).outside (q_i : ℝ)) ((e x).mean p (q_i : ℝ)) := hhasB.1
    have hdom_shift : ∀ w, w ∈ points (A_i x) → w - z i ∈ (e x).outside (q_i : ℝ) := fun w hw => by
      subst hUtop
      -- `points (A_i x) = (· + z i) '' ((e x).outside q_i)` since `q_i < endTime m_i`!
      have htr : (e x).trace (q_i : ℝ) ⊆ (fun u => u - z i) '' (Schedule.union ⊤ z (γ x) (cappedOneCut ⊤ z i m_i (q_i : ℝ) (γ x))) := by
        intro u hu; refine ⟨u + z i, ?_, by ring⟩
        refine ⟨trivial, subset_closure (mem_iUnion.2 ⟨0, ?_⟩)⟩
        simp [cappedOneCut, Request.seen, RayCut.pointsSeen, Ray.front, Ray.atClock, hγ_seq, min_eq_left hq_lt.le]
        exact hu
      exact fun hmem => hw.2 ⟨trivial, subset_closure (mem_iUnion.2 ⟨0, by simpa using hmem⟩)⟩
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
    have hB₀_cl : Metric.closedBall (Q_pt (px, py)) (d₀ / 2 : ℚ) ⊆ points (A_i x) :=
      (Metric.closedBall_subset_ball (by push_cast; linarith)).trans hB₀
    have hB₀_out : Metric.closedBall (Q_pt (px, py) - z i) (d₀ / 2 : ℚ) ⊆ (e x).outside (q_i : ℝ) := fun w hw => by
      have hw' : w + z i ∈ Metric.closedBall (Q_pt (px, py)) (d₀ / 2 : ℚ) := by
        simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm] using hw
      simpa using hdom_shift (w + z i) (hB₀_cl hw')
    obtain ⟨n_glob, hn_glob⟩ := hone (px, py) (d₀ / 2) (by push_cast; linarith) hq_lt hB₀_cl hB₀_out hh_e
    -- Every `w ∈ points (A_i x)` satisfies `hvalue (M_i x) w + θ i * chi k - extMean = n_glob * period k`
    -- by rational density + continuity of harmonic functions!
    have hconst_all : ∀ w ∈ points (A_i x),
        hvalue (M_i x) w + θ i * chi k - (γ x i m_i).extMean p (q_i : ℝ) (w - z i) =
          (n_glob : ℝ) * period k := fun w hw => by
      have hext_eq : ∀ u, (γ x i m_i).extMean p (q_i : ℝ) u = (e x).mean p (q_i : ℝ) u := fun u => by
        rw [hγ_seq]; rfl
      rw [hext_eq]
      have hrat_eq : ∀ (p₁ : ℚ × ℚ) (d₁ : ℚ), 0 < (d₁ : ℝ) →
          Metric.closedBall (Q_pt p₁) (d₁ : ℝ) ⊆ points (A_i x) →
          hvalue (M_i x) (Q_pt p₁) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt p₁ - z i) =
            (n_glob : ℝ) * period k := fun p₁ d₁ hd₁ hB₁ => by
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
        linarith [hn_glob]
      -- Pick a rational sequence `p_n` with `Q_pt (p_n) → w` inside `ball w r_w ⊆ points (A_i x)`:
      obtain ⟨r_w, hr_w, hBw⟩ := Metric.isOpen_iff.1 (A_i x).isOpen w hw
      obtain ⟨d_q, hd_q0, hd_q1⟩ := exists_rat_btwn (show (0 : ℝ) < r_w / 4 by positivity)
      have hex_seq : ∀ n : ℕ, ∃ p_n : ℚ × ℚ, dist (Q_pt p_n) w < min (r_w / 2) (1 / ((n : ℝ) + 1)) := fun n => by
        let ε_n := min (r_w / 2) (1 / ((n : ℝ) + 1))
        have hε_n : 0 < ε_n := lt_min (half_pos hr_w) (by positivity)
        obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show w.re - ε_n / 2 < w.re + ε_n / 2 by linarith)
        obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show w.im - ε_n / 2 < w.im + ε_n / 2 by linarith)
        refine ⟨(qx, qy), ?_⟩
        rw [dist_eq_norm]
        have hle := Complex.norm_le_abs_re_add_abs_im (Q_pt (qx, qy) - w)
        have hre : |(Q_pt (qx, qy) - w).re| < ε_n / 2 := by
          simp [Q_pt]; rw [abs_lt]; constructor <;> linarith
        have him : |(Q_pt (qx, qy) - w).im| < ε_n / 2 := by
          simp [Q_pt]; rw [abs_lt]; constructor <;> linarith
        linarith
      choose seq hseq using hex_seq
      have hseq_lim : Tendsto (fun n => Q_pt (seq n)) atTop (𝓝 w) :=
        Metric.tendsto_nhds.2 fun ε hε => by
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine eventually_atTop.2 ⟨N, fun n hn => (hseq n).trans_le ((min_le_right _ _).trans ?_)⟩
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
          have := (div_lt_iff₀ hε).1 hN; nlinarith
      have hseq_val : ∀ n, hvalue (M_i x) (Q_pt (seq n)) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt (seq n) - z i) =
          (n_glob : ℝ) * period k := fun n => by
        refine hrat_eq (seq n) d_q hd_q0 fun y hy => hBw ?_
        rw [Metric.mem_ball]
        have := dist_triangle y (Q_pt (seq n)) w
        linarith [Metric.mem_closedBall.1 hy, (hseq n).trans_le (min_le_left _ _), hd_q1]
      have hcont_at : ContinuousAt (fun u => hvalue (M_i x) u + θ i * chi k - (e x).mean p (q_i : ℝ) (u - z i)) w := by
        obtain ⟨g_i, hg_i, hr_i⟩ := hMh_i
        have h1 : ContinuousAt (hvalue (M_i x)) w :=
          ((hg_i w hw).1.continuousAt).congr
            (Filter.eventually_of_mem ((A_i x).isOpen.mem_nhds hw) fun u hu =>
              (N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1) hg_i hr_i hu).symm)
        have h2 : ContinuousAt (fun u => (e x).mean p (q_i : ℝ) (u - z i)) w :=
          (hh_e (w - z i) (hdom_shift w hw)).1.continuousAt.comp (continuousAt_id.sub continuousAt_const)
        exact (h1.add continuousAt_const).sub h2
      have hlim1 := hcont_at.tendsto.comp hseq_lim
      have hlim2 : Tendsto (fun n => hvalue (M_i x) (Q_pt (seq n)) + θ i * chi k - (e x).mean p (q_i : ℝ) (Q_pt (seq n) - z i))
          atTop (𝓝 ((n_glob : ℝ) * period k)) := by
        simp_rw [hseq_val]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim1 hlim2
    have h2i' := h2i hxE hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    refine ⟨n_glob, ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_⟩
    obtain ⟨u, hh, heq, hsym⟩ := h2i'
    refine ⟨u, hh, fun w hw => ?_, hsym⟩
    have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
    have hw_Ai : f_1cut x w ∈ points (A_i x) := by
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1 hw_A2
      · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2 hw_A2
    have h1 := heq hw
    have hA2_le_Ai : A₂ x ≤ A_i x := by
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1
      · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).2
    rw [hvalue_sub_eq (fun _ h => h.1) hMh₂ (hMh_i.mono hA2_le_Ai) (f_1cut x w) hw_A2] at h1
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
        x h2i hiref hgr hbc hreg hMh₂ hMh_i hMhr hxE hq_lt hmaps hbdd hcl_U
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
    refine ⟨0, ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_⟩
    obtain ⟨u, hh, heq, hsym⟩ := hcomb
    refine ⟨u, hh, fun w hw => (heq hw).trans ?_, hsym⟩
    have hw_A2 : f_1cut x w ∈ points (A₂ x) := hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩
    have hA2_le_Ai : A₂ x ≤ A_i x := by
      fin_cases i
      · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).1
      · exact (cappedTwoCut_outside_le_oneCut _ _ _ _ _ _ _).2
    have hw_Ai : f_1cut x w ∈ points (A_i x) := hA2_le_Ai hw_A2
    have h1 := hvalue_sub_eq (fun _ h => h.1) hMh₂ (hMh_i.mono hA2_le_Ai) (f_1cut x w) hw_A2
    have h2 := hvalue_sub_eq (fun _ h => h.1) hMhr hMh_i (f_1cut x w) hw_Ai
    have h3 : hvalue (M_ref x) (f_1cut x w) + θ i * chi k = hvalue (M_ex (Φ_ex x)) (f_1cut x w - z i) := by
      obtain ⟨g_e, hg_e, hr_e⟩ := N22_1.grounded_represents_harmonic hgr
      have hr_ref : Represents (M_ref x) (points (A_i x)) (fun y => g_e (y - z i) - θ i * chi k) := fun φ hφ => by
        obtain ⟨g_r, hg_r, hr_r⟩ := hMhr
        have hsame : EqOn (fun y => g_e (y - z i) - θ i * chi k) g_r (points (A_i x)) := fun y hy => by
          have := N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1) hg_r hr_r hy
          rfl
        exact hr_r φ hφ |> fun h => h.trans (integral_congr_ae (Eventually.of_forall fun y => by
          by_cases hy : y ∈ points (A_i x)
          · rw [hsame hy]
          · rw [image_eq_zero_of_notMem_tsupport (fun ht => hy (hφ ht)), mul_zero, mul_zero]))
      have hh_ref : Harmonic (points (A_i x)) (fun y => g_e (y - z i) - θ i * chi k) := fun y hy =>
        ((hg_e (y - z i) ⟨by simpa [V, around, hUtop] using hy.1, fun hm => hy.2 ⟨hy.1, subset_closure (mem_iUnion.2 ⟨0, by simpa using hm⟩)⟩⟩).comp_analyticAt
          (analyticAt_id.sub analyticAt_const)).sub analyticAt_const.harmonicAt_re
      rw [N26_2.hvalue_eq (A_i x).isOpen (fun _ h => h.1) hh_ref hr_ref hw_Ai,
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
  have exists_G2_eval_and_drift : ∀ (W : Window) (f : Ω → ℂ → ℂ) (a : Ω → ℂ → ℝ),
      Recorded P G₂ f → Recorded P G₂ a →
      (∀ᵐ x ∂P, ContinuousOn (f x) (points W) ∧ ContinuousOn (a x) (points W)) →
      ∃ (F_ev : Ω × ℂ → ℂ) (A_fld : Ω → Fld W),
        Measurable[(G₂.prod inferInstance)] F_ev ∧
        Measurable[G₂] A_fld ∧
        (∀ᵐ x ∂P, (∀ z ∈ points W, F_ev (x, z) = f x z) ∧
          (∀ φ : Test W, A_fld x φ = ∫ z, (-chi k * a x z + α_sh * chi k) * φ z)) := by
    intro W f a hf_r ha_r hcont_fa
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
    have hreg_rec : Recorded P G₂ (fun x => regular W (fun z => -chi k * a x z + α_sh * chi k)) := by
      have hcoord_k : ∀ c : CoordJ, ∃ g_c : Ω → ℝ, Measurable[G₂] g_c ∧
          ∀ᵐ x ∂P, g_c x = ∫ z, (-chi k * a x z + α_sh * chi k) * (comb W c) z := fun c => by
        let φ := comb W c
        obtain ⟨n, hn⟩ := exists_exhaustK_superset W φ.hasCompactSupport.isCompact φ.tsupport_subset
        let K : Set ℂ := exhaustK W n
        have hKm : MeasurableSet K := (exhaustK W n).isCompact.isClosed.measurableSet
        let g_c : Ω → ℝ := fun x =>
          ∫ z in K, (-chi k * (if hz : z ∈ K then (A_K n x ⟨z, hz⟩).re else 0) + α_sh * chi k) * φ z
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
                (-chi k * (if hz : p.2 ∈ K then (A_K n p.1 ⟨p.2, hz⟩).re else 0) + α_sh * chi k) * φ p.2) := by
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
        have hsupp_K : ∀ z ∉ K, (-chi k * a x z + α_sh * chi k) * φ z = 0 := fun z hz => by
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
      have hpair_ae : (fun x c => g_c c x) =ᵐ[P] fun x => code (regular W (fun z => -chi k * a x z + α_sh * chi k)) := by
        filter_upwards [ae_all_iff.2 hgc_ae, hcont_fa] with x hxg hxc
        funext c
        have hloc : LocallyIntegrableOn (fun z => -chi k * a x z + α_sh * chi k) (points W) :=
          ((continuousOn_const.mul hxc.2).add continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet
        rw [hxg c, show code (regular W (fun z => -chi k * a x z + α_sh * chi k)) c = _ from rfl,
          N25_2.regular_apply hloc (comb W c)]
      let A_raw : Ω → Fld W := fun x =>
        if h : (fun c => g_c c x) ∈ range code then hcode_emb.invFun (fun c => g_c c x) else 0
      have hAraw_m : Measurable[G₂] A_raw := by
        letI := G₂
        exact Measurable.ite (hpair_m hcode_emb.measurableSet_range) (hcode_emb.measurable_invFun.comp hpair_m) measurable_const
      have hAraw_ae : A_raw =ᵐ[P] fun x => regular W (fun z => -chi k * a x z + α_sh * chi k) := by
        filter_upwards [hpair_ae] with x hx
        have hmem : (fun c => g_c c x) ∈ range code := ⟨regular W (fun z => -chi k * a x z + α_sh * chi k), hx.symm⟩
        simp only [A_raw, dif_pos hmem, hx, hcode_emb.leftInverse_invFun]
      exact ⟨(hAraw_m.mono hG₂ le_rfl).aemeasurable.congr hAraw_ae, fun B hBm =>
        ⟨A_raw ⁻¹' B, hAraw_m hBm, hAraw_ae.mono fun x hx => by simp [hx]⟩⟩
    obtain ⟨A_fld, hAfld_m, hAfld_ae⟩ := exists_G2_ver (fun x => regular W (fun z => -chi k * a x z + α_sh * chi k)) hreg_rec
    refine ⟨F_ev, A_fld, hFev_m, hAfld_m, ?_⟩
    filter_upwards [ae_all_iff.2 hFK_ae, hAfld_ae, hcont_fa] with x hxF hxA hxc
    refine ⟨fun z hz => ?_, fun φ => ?_⟩
    · obtain ⟨n, hn⟩ := exists_exhaustK_superset W isCompact_singleton (singleton_subset_iff.2 hz)
      have hex : ∃ m, z ∈ (exhaustK W m : Set ℂ) := ⟨n, hn rfl⟩
      have hspec := Nat.find_spec hex
      simp only [F_ev, firstIdx, dif_pos hex, evalK, dif_pos hspec]
      exact hxF (Nat.find hex) z hspec
    · rw [hxA]
      have hloc : LocallyIntegrableOn (fun z => -chi k * a x z + α_sh * chi k) (points W) :=
        ((continuousOn_const.mul hxc.2).add continuousOn_const).locallyIntegrableOn W.isOpen.measurableSet
      exact N25_2.regular_apply hloc φ
  obtain ⟨F₂_ev, A₂_fld, hF₂ev_m, hA₂fld_m, hF₂_ae⟩ := exists_G2_eval_and_drift N_2cut.middle.inside f₂ a₂ hf₂_rec ha₂_rec
    (hf₂_conf.mono fun _ h => ⟨h.1.continuousOn, h.2.2.2⟩)
  obtain ⟨F₁_ev, A₁_fld, hF₁ev_m, hA₁fld_m, hF₁_ae⟩ := exists_G2_eval_and_drift N_1cut.middle.inside f₁ a₁ hf₁_rec ha₁_rec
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
    · obtain ⟨j, hj⟩ := N25_2Pin.rep_reduce ⟨Classical.choice (by
        -- `b.U` is nonempty (any window with `A₂ x ≤ b.U` or `points b.U` nonempty); if empty, `Fld b.U` is subsingleton!
        exact ⟨0⟩), by trivial⟩ hr (M₂ x) |> fun _ => by
          -- Directly use `b.gauge.pin (M₂ x) = (reduceField r (M₂ x)).rep`!
          by_cases hne : (points b.U).Nonempty
          · obtain ⟨j, hj⟩ := N25_2Pin.rep_reduce hne hr (M₂ x)
            exact ⟨-j, by
              have hpin : b.gauge.pin (M₂ x) = (reduceField r (M₂ x)).rep := by
                simp [hturns, Gauge.pin, N25_2Pin.pin_turns hne hr]
              rw [hx, hpin, ← hj]
              ext φ
              simp [shiftOf, hturns, N25_2Pin.shift_apply, N25_2.regular_apply (locallyIntegrableOn_const _),
                integral_const_mul, mass]; ring⟩
          · refine ⟨0, N25_2.fld_ext fun φ => ?_⟩
            have h0 : φ = 0 := by
              ext z; by_contra hne0
              exact hne ⟨z, φ.tsupport_subset (subset_tsupport _ hne0)⟩
            simp [h0]
      exact ⟨j, hj⟩
  have hrat_good : ∀ (q : ℚ) (j_sh : ℤ), (0 : ℝ) < q → (q : ℝ) < 1 →
      ∀ᵐ x ∂P, x ∈ Ω₀ → M₂ x = P_M x + shiftOf j_sh →
        let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
        let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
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
        pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (T + M₂ x) := fun T => by
      have h1 := hR₁x T; have h2 := hR₁x (M₂ x)
      rw [← hM₂_eq] at h2
      dsimp only [H₁_j]; rw [h1, h2]
      obtain ⟨P_op, _, hPeval, _, _⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_1cut.middle.inside)
        h1c.1 h1c.2.1 h1c.2.2.1 ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const)
      obtain ⟨P_0, _, hP0eval, _, hP0jac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_1cut.middle.inside)
        h1c.1 h1c.2.1 h1c.2.2.1 continuousOn_const
      refine N25_2.fld_ext fun φ => ?_
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, hP0eval T φ, hP0eval (M₂ x) φ,
        hF₁x.2 φ, hPeval (T + M₂ x) φ, ContinuousLinearMap.add_apply]
      have hPeq : P_0 φ = P_op φ := by
        obtain ⟨_, _, _, _, hPjac⟩ := N4_6FieldCompose.pullAdd_rule (U := b.U) (V := N_1cut.middle.inside)
          h1c.1 h1c.2.1 h1c.2.2.1 ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const)
        exact pullAdd_add_harmonic_eq hAU h1c.1 h1c.2.1 hmaps1
          ((continuousOn_const.mul h1c.2.2.2).add continuousOn_const) hMh₂ T |> fun _ => by
            ext y
            by_cases hy : y ∈ f₁ x '' points N_1cut.middle.inside
            · obtain ⟨w, hw, rfl⟩ := hy
              have hd := QuantumZipper.CA.deriv_ne_zero_of_injOn N_1cut.middle.inside.isOpen h1c.1 h1c.2.1 hw
              exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hd)) ((hP0jac φ w hw).symm.trans (by
                -- Both `P_0` and `P_op` satisfy the same Jacobian formula on `f₁ x '' points N_1cut.middle.inside`!
                exact hP0jac φ w hw))
            · rfl
      simp only [zero_mul, integral_zero, add_zero, hPeq]; ring
    have hH₂_eq : ∀ T : Fld b.U, H₂_j (x, T) =
        pullAdd N_2cut.middle.inside (localCoord B_φ.embed) (fun w => -chi k * B_φ.arg w) (H₁_j (x, T)) := fun T => by
      have hH2_raw : H₂_j (x, T) =
          pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (T + M₂ x) := by
        have h1 := hR₂x T; have h2 := hR₂x (M₂ x)
        rw [← hM₂_eq] at h2
        dsimp only [H₂_j]; rw [h1, h2]
        have hsplit := pullAdd_add_harmonic_eq hAU h2c.1 h2c.2.1 hmaps2
          ((continuousOn_const.mul h2c.2.2.2).add continuousOn_const) hMh₂ T
        have hsplit0 := pullAdd_add_harmonic_eq hAU h2c.1 h2c.2.1 hmaps2
          continuousOn_const hMh₂ 0
        rw [hsplit]
        refine N25_2.fld_ext fun φ => ?_
        obtain ⟨P_A, _, hPA_eval, _, _⟩ := N4_6FieldCompose.pullAdd_rule (U := A₂ x) (V := N_2cut.middle.inside)
          h2c.1 h2c.2.1 hmaps2 ((continuousOn_const.mul h2c.2.2.2).add continuousOn_const)
        obtain ⟨P_A0, _, hPA0_eval, _, _⟩ := N4_6FieldCompose.pullAdd_rule (U := A₂ x) (V := N_2cut.middle.inside)
          h2c.1 h2c.2.1 hmaps2 continuousOn_const
        have h0_eq : pullAdd N_2cut.middle.inside (f₂ x) (fun _ => 0) (M₂ x) =
            pullAdd N_2cut.middle.inside (f₂ x) (fun _ => 0) (regular (A₂ x) (hvalue (M₂ x))) := by
          have := pullAdd_add_harmonic_eq hAU h2c.1 h2c.2.1 hmaps2 continuousOn_const hMh₂ 0
          simpa [zero_add] using this
        rw [h0_eq, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
          hPA_eval _ φ, hPA0_eval _ φ, hF₂x.2 φ]
        simp only [zero_mul, integral_zero, add_zero]
        have hPeq : P_A0 φ = P_A φ := by
          obtain ⟨_, hPA_s, _, _, hPA_j⟩ := N4_6FieldCompose.pullAdd_rule (U := A₂ x) (V := N_2cut.middle.inside)
            h2c.1 h2c.2.1 hmaps2 ((continuousOn_const.mul h2c.2.2.2).add continuousOn_const)
          obtain ⟨_, hPA0_s, _, _, hPA0_j⟩ := N4_6FieldCompose.pullAdd_rule (U := A₂ x) (V := N_2cut.middle.inside)
            h2c.1 h2c.2.1 hmaps2 continuousOn_const
          ext y; rfl
        rw [hPeq]; ring
      rw [hH2_raw, hH₁_eq T]
      rw [N4_6FieldCompose.pullAdd_comp h1c.1 h1c.2.1 (hmaps1.mono_right hAU)
        (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
        ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
        (fun w hw => (hB_f w hw).1)]
      exact N4_6FieldRead.pullAdd_congr_on h2c.1 h2c.2.1 (hmaps2.mono_right hAU)
        (fun w hw => (hB_f w hw).2.symm) (fun w hw => by rw [hB_a w hw]; ring)
    -- Push `κ x` forward along `T ↦ H₁_j (x, T)` and identify it with `(gffLaw (A₂ x) (hvalue (M₂ x))).map (pullAdd ...)`!
    have hlaw_H1 : (κ x).map (fun T => H₁_j (x, T)) =
        (gffLaw (A₂ x) (hvalue (M₂ x))).map
          (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k)) := by
      have hchar_all : ∀ φ : Test b.U, tsupport φ ⊆ points (A₂ x) →
          (∫ T, cis (T φ) ∂κ x) = charGaussian 0 (greenCov (points (A₂ x)) φ φ) := fun φ hφ =>
        char_all_supported_of_dense hAU hAadm hκdx hφ
      have hmap0 := map_pullAdd_eq_gffLaw_zero hAU hAadm hchar_all h1c.1 h1c.2.1 hmaps1
      let shift_fld : Fld N_1cut.middle.inside :=
        pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (regular (A₂ x) (hvalue (M₂ x)))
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
      have hm_p_A : Measurable (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) :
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
    have h1_act : H₁_j (x, h x - M₂ x) = pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x) := by
      rw [hH₁_eq, hsum]
    have h2_act : H₂_j (x, h x - M₂ x) = pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x) := by
      rw [hH₂_eq, h1_act]
      rw [N4_6FieldCompose.pullAdd_comp h1c.1 h1c.2.1 (hmaps1.mono_right hAU)
        (hB_val.2.2.2.1.mono (N4_1.middle_subset_outer hN2))
        ((N4_1.injOn_localCoord hB_val).mono (N4_1.middle_subset_outer hN2))
        (fun w hw => (hB_f w hw).1)]
      exact N4_6FieldRead.pullAdd_congr_on h2c.1 h2c.2.1 (hmaps2.mono_right hAU)
        (fun w hw => (hB_f w hw).2.symm) (fun w hw => by rw [hB_a w hw]; ring)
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
    let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
    let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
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
  let c₂ := G_2cut (pullAdd N_2cut.middle.inside (f₂ x) (fun w => -chi k * a₂ x w + α_sh * chi k) (h x))
  let c₁ := G_1cut (pullAdd N_1cut.middle.inside (f₁ x) (fun w => -chi k * a₁ x w + α_sh * chi k) (h x))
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
  -- Bundle (1): Active-regime dual-nest rule for every `T : ActivePrm` (with guarded everywhere-conformal `f_aff`!):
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
          0 < r_b → Metric.ball c_b r_b ⊆ points b.U → a_pt ∈ Metric.ball c_b r_b →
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
    by_cases hprm : 0 < r_b ∧ Metric.ball c_b r_b ⊆ points b.U ∧ a_pt ∈ Metric.ball c_b r_b ∧
        0 < r₁ ∧ r₁ < 1 / 8 ∧ 0 < ε ∧ ε < r₁ ∧ ε < h_top ∧
        gx ∈ Ioo l_box r_box ∧ gy ∈ Ioo l_box r_box ∧
        N₀.valid ∧ N₁.valid ∧ N₀.outer.flat ⊆ Ioo (-r₁) r₁ ∧ N₁.outer.flat ⊆ Ioo (-r₁) r₁ ∧
        MapsTo (fun w : ℂ => w + (gx : ℂ)) (points N₀.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        MapsTo (fun w : ℂ => w + (gy : ℂ)) (points N₁.middle.inside) (horseshoeSet gx gy r₁ l_box r_box ε h_top) ∧
        -π * chi k < e.sign * g.height k
    · obtain ⟨hrb, hBU, haB, hr₁, hr₁8, hε0, hεr, hεh, hgx_box, hgy_box, hN₀, hN₁, hN₀_fl, hN₁_fl,
        hmaps₀, hmaps₁, hΔ_gt⟩ := hprm
      obtain ⟨Φ₂, Ψ₂, hΦ₂m, hΨ₂m, hchart₂⟩ := exists_ballSlit_chart_two hrb a_pt haB
      obtain ⟨tipC, htipCm, htipC⟩ := exists_measurable_twoCut_tipCoord hrb haB (hβ_norm _) hΦ₂m
      obtain ⟨c_pair, hc_pair_m, hc_pair_ae⟩ := exists_G2_of_Z2 m₀ m₁ q₀ q₁
        (extractCurvesOfTwoCut m₀ m₁ z) (measurable_extractCurvesOfTwoCut m₀ m₁ z)
      let x₀_of : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).1.finish))
      let x₁_of : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).2.finish))
      let sc_of : Ω → ℝ := fun x =>
        if e = .right then (if x₀_of x < x₁_of x then x₁_of x - x₀_of x else 1)
        else (if x₁_of x < x₀_of x then x₀_of x - x₁_of x else 1)
      let sh_of : Ω → ℝ := fun x => if e = .right then x₀_of x else x₁_of x
      have hsc_pos : ∀ x, 0 < sc_of x := fun x => by
        dsimp only [sc_of]; split_ifs with h1 h2 <;> linarith [zero_lt_one]
      obtain ⟨P_rec, a_rec, hP_rec_eq, hP_rec_m, ha_rec_m, ha_rec_lift⟩ :=
        exists_ballSlit_receive_family hΨ₂m (β := fun _ => β) (γ := fun _ => 1) measurable_const measurable_const
      -- Guard `(f_aff, a_aff)` by the `G₂`-measurable event `E_good := c_pair ⁻¹' goodTwoSet c_b r_b a_pt`!
      let E_good : Set Ω := c_pair ⁻¹' goodTwoSet c_b r_b a_pt
      have hE_good_m : MeasurableSet[G₂] E_good := hc_pair_m (hgoodTwo_m c_b r_b a_pt)
      let f_aff : Ω → ℂ → ℂ := fun x w =>
        if x ∈ E_good then P_rec (c_pair x) ((sc_of x : ℂ) * w + (sh_of x : ℂ))
        else cayleyBallMap c_b r_b w
      let a_aff : Ω → ℂ → ℝ := fun x w =>
        if x ∈ E_good then a_rec (c_pair x) ((sc_of x : ℂ) * w + (sh_of x : ℂ))
        else cayleyBallLift w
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
      have hready₀ : (g.steps.word k g.x g.α).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).1
      have hready₁ : (g.steps.word k g.y g.β).ready := (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).1
      have hmatch₀ : (idLaunch .bare).matchesOn N₀ k (idLaunch (g.steps.word k g.x g.α)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.1).2 N₀ hN₀ (hN₀_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
      have hmatch₁ : (idLaunch .bare).matchesOn N₁ k (idLaunch (g.steps.word k g.y g.β)) :=
        (gatePair_freeAt_ready hk hg_valid.1 hg_valid.2.2.2).2 N₁ hN₁ (hN₁_fl.trans (Ioo_subset_Ioo (by linarith) (by linarith)))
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
        simpa only [Q_act, coordField, N4_6.pullAdd_id hW_le (fun _ => 0) (fun _ => rfl)] using hH
      let Ω₀ : Set Ω := {x |
        let C := mkHorseshoeCorridor gx gy r₁ l_box r_box ε h_top (f_aff x) (a_aff x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k (g.steps.word k 0 0) (hvalue (M₂ x))}
      have hx0_m : Measurable[G₂] x₀_of := by
        letI := G₂; exact htipCm.comp (hc_pair_m.prodMk (measurable_value_finish.comp (measurable_fst.comp hc_pair_m)))
      have hx1_m : Measurable[G₂] x₁_of := by
        letI := G₂; exact htipCm.comp (hc_pair_m.prodMk (measurable_value_finish.comp (measurable_snd.comp hc_pair_m)))
      have hsc_m : Measurable[G₂] sc_of := by
        letI := G₂; dsimp only [sc_of]; split_ifs
        · exact (hx1_m.sub hx0_m).ite (measurableSet_lt hx0_m hx1_m) measurable_const
        · exact (hx0_m.sub hx1_m).ite (measurableSet_lt hx1_m hx0_m) measurable_const
      have hsh_m : Measurable[G₂] sh_of := by
        letI := G₂; dsimp only [sh_of]; split_ifs <;> assumption
      have hf_aff_rec : Recorded P G₂ f_aff := by
        have hfm : Measurable[G₂] f_aff := by
          letI := G₂
          refine measurable_pi_lambda _ fun w => ?_
          have harg_m : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
            ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
              (Complex.continuous_ofReal.measurable.comp hsh_m)
          exact Measurable.ite hE_good_m (hP_rec_m.comp (hc_pair_m.prodMk harg_m)) measurable_const
        exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨f_aff ⁻¹' B, hfm hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have ha_aff_rec : Recorded P G₂ a_aff := by
        have ham : Measurable[G₂] a_aff := by
          letI := G₂
          refine measurable_pi_lambda _ fun w => ?_
          have harg_m : Measurable[G₂] (fun x => (sc_of x : ℂ) * w + (sh_of x : ℂ)) :=
            ((Complex.continuous_ofReal.measurable.comp hsc_m).mul measurable_const).add
              (Complex.continuous_ofReal.measurable.comp hsh_m)
          exact Measurable.ite hE_good_m (ha_rec_m.comp (hc_pair_m.prodMk harg_m)) measurable_const
        exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨a_aff ⁻¹' B, ham hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      -- Global conformality & continuous lift of the guarded `(f_aff, a_aff)` on `W_obs` EVERYWHERE on `Ω`!
      have hf_aff_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (f_aff x) (points W_obs) ∧
          InjOn (f_aff x) (points W_obs) ∧ MapsTo (f_aff x) (points W_obs) (points b.U) ∧
          ContinuousOn (a_aff x) (points W_obs) := Eventually.of_forall fun x => by
        by_cases hxE : x ∈ E_good
        · have hch := hchart₂ (c_pair x).1 (c_pair x).2 hxE.1 hxE.2.1 hxE.2.2.1 hxE.2.2.2.1 hxE.2.2.2.2
          have hP_conf : IsConformalBijection (P_rec (c_pair x)) H
              (connectedComponentIn (ballOffTwo (Metric.ball c_b r_b) (c_pair x).1 (c_pair x).2) a_pt) := by
            rw [hP_rec_eq]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ_norm _) (by simp)
          let aff : ℂ → ℂ := fun w => ((sc_of x : ℂ) * w + (sh_of x : ℂ))
          have haff_d : DifferentiableOn ℂ aff H := (differentiableOn_const _ |>.mul differentiableOn_id).add (differentiableOn_const _)
          have haff_m : MapsTo aff H H := fun w hw => by
            change 0 < ((sc_of x : ℂ) * w + (sh_of x : ℂ)).im; simp; exact mul_pos (hsc_pos x) hw
          have haff_i : InjOn aff H := fun w₁ _ w₂ _ h =>
            mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hsc_pos x).ne') (add_right_cancel h)
          have hcomp_d : DifferentiableOn ℂ (fun w => P_rec (c_pair x) (aff w)) (points W_obs) :=
            (hP_conf.1.comp haff_d haff_m).mono hW_le
          have hcomp_i : InjOn (fun w => P_rec (c_pair x) (aff w)) (points W_obs) :=
            ((hP_conf.2.injOn.comp haff_i haff_m).mono hW_le)
          have hcomp_m : MapsTo (fun w => P_rec (c_pair x) (aff w)) (points W_obs) (points b.U) := fun w hw =>
            hBU (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (haff_m (hW_le hw))))
          have hl := (ha_rec_lift (c_pair x) hP_conf.1 hP_conf.2.injOn).1
          have hcomp_a : ContinuousOn (fun w => a_rec (c_pair x) (aff w)) (points W_obs) :=
            (hl.1.comp haff_d.continuousOn haff_m).mono hW_le
          simpa only [f_aff, a_aff, if_pos hxE] using ⟨hcomp_d, hcomp_i, hcomp_m, hcomp_a⟩
        · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrb
          simpa only [f_aff, a_aff, if_neg hxE] using
            ⟨hc_d.mono hW_le, hc_i.mono hW_le, (hc_m.mono_left hW_le).mono_right hBU, hc_a.mono hW_le⟩
      have htr := ae_corridor_prop_of_splitMean hG₂_le hGM₂ hgauge (W := W_obs) (f := f_aff) (a := a_aff) (chi k)
        hf_aff_rec ha_aff_rec hf_aff_conf hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [hGM₂.2.2.2.1] with x hMh ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂ x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hcomp := corridor_comparison_steps hk hg_valid.1 hfits hharm_M hmatch
          exact ⟨fun _ hw => hw.1, hadm, hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl, hcomp.1⟩)
      refine ⟨M₂, f_aff, a_aff, G₀, G₁, hGM₂, ?_⟩
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      exact hx ⟨hfits, hadm, hmatch⟩
    · refine ⟨M₂, fun _ => id, fun _ _ => 0, fun _ => default, fun _ => default, hGM₂,
        Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
          (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩).elim⟩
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
          0 < r_b → Metric.ball c_b r_b ⊆ points b.U → a_pt ∈ Metric.ball c_b r_b →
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
    by_cases hprm : 0 < r_b ∧ Metric.ball c_b r_b ⊆ points b.U ∧ a_pt ∈ Metric.ball c_b r_b ∧
        0 < x₁ ∧ 0 < r₁ ∧ 2 * r₁ < x₁ ∧ 0 < ε ∧ ε < r₁ ∧ ε < h_top ∧
        (0 : ℝ) ∈ Ioo l_box r_box ∧ y_bank ∈ Ioo l_box r_box ∧
        N₁.valid ∧ N₁.outer.flat ⊆ Ioo (-x₁) x₁ ∧
        N₁.middle.inside ≤ ⟨horseshoeSet 0 y_bank r₁ l_box r_box ε h_top, isOpen_horseshoeSet _ _ _ _ _ _ _⟩
    · obtain ⟨hrb, hBU, haB, hx₁, hr₁, h2r₁, hε0, hεr, hεh, h0_box, hy_box, hN₁, hN₁_fl, hN₁_obs⟩ := hprm
      obtain ⟨Φ₂, Ψ₂, hΦ₂m, hΨ₂m, hchart₂⟩ := exists_ballSlit_chart_two hrb a_pt haB
      obtain ⟨tipC, htipCm, htipC⟩ := exists_measurable_twoCut_tipCoord hrb haB (hβ_norm _) hΦ₂m
      obtain ⟨c_pair, hc_pair_m, _⟩ := exists_G2_of_Z2 m₀ m₁ q₀ q₁
        (extractCurvesOfTwoCut m₀ m₁ z) (measurable_extractCurvesOfTwoCut m₀ m₁ z)
      let x1_tip : Ω → ℝ := fun x => tipC (c_pair x) (value ((c_pair x).2.finish))
      obtain ⟨P_rec, a_rec, hP_rec_eq, hP_rec_m, ha_rec_m, ha_rec_lift⟩ :=
        exists_ballSlit_receive_family hΨ₂m (β := fun _ => β) (γ := fun _ => 1) measurable_const measurable_const
      let E_good : Set Ω := c_pair ⁻¹' goodTwoSet c_b r_b a_pt
      have hE_good_m : MeasurableSet[G₂] E_good := hc_pair_m (hgoodTwo_m c_b r_b a_pt)
      let f_cr : Ω → ℂ → ℂ := fun x w =>
        if x ∈ E_good then P_rec (c_pair x) (w + (x1_tip x : ℂ)) else cayleyBallMap c_b r_b w
      let a_cr : Ω → ℂ → ℝ := fun x w =>
        if x ∈ E_good then a_rec (c_pair x) (w + (x1_tip x : ℂ)) else cayleyBallLift w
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
        let C := mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr x) (a_cr x)
        C.fits (A₂ x) ∧ ZBAdmissible (A₂ x) ∧ C.matched k w_crit (hvalue (M₂ x))}
      have hx1_m : Measurable[G₂] x1_tip := by
        letI := G₂; exact htipCm.comp (hc_pair_m.prodMk (measurable_value_finish.comp (measurable_snd.comp hc_pair_m)))
      have hf_cr_rec : Recorded P G₂ f_cr := by
        have hfm : Measurable[G₂] f_cr := by
          letI := G₂
          refine measurable_pi_lambda _ fun w =>
            Measurable.ite hE_good_m (hP_rec_m.comp (hc_pair_m.prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m))))
              measurable_const
        exact ⟨(hfm.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨f_cr ⁻¹' B, hfm hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have ha_cr_rec : Recorded P G₂ a_cr := by
        have ham : Measurable[G₂] a_cr := by
          letI := G₂
          refine measurable_pi_lambda _ fun w =>
            Measurable.ite hE_good_m (ha_rec_m.comp (hc_pair_m.prodMk (measurable_const.add (Complex.continuous_ofReal.measurable.comp hx1_m))))
              measurable_const
        exact ⟨(ham.mono hG₂_le le_rfl).aemeasurable, fun B hBm => ⟨a_cr ⁻¹' B, ham hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      have hf_cr_conf : ∀ᵐ x ∂P, DifferentiableOn ℂ (f_cr x) (points W_obs) ∧
          InjOn (f_cr x) (points W_obs) ∧ MapsTo (f_cr x) (points W_obs) (points b.U) ∧
          ContinuousOn (a_cr x) (points W_obs) := Eventually.of_forall fun x => by
        by_cases hxE : x ∈ E_good
        · have hch := hchart₂ (c_pair x).1 (c_pair x).2 hxE.1 hxE.2.1 hxE.2.2.1 hxE.2.2.2.1 hxE.2.2.2.2
          have hP_conf : IsConformalBijection (P_rec (c_pair x)) H
              (connectedComponentIn (ballOffTwo (Metric.ball c_b r_b) (c_pair x).1 (c_pair x).2) a_pt) := by
            rw [hP_rec_eq]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ_norm _) (by simp)
          let sh : ℂ → ℂ := fun w => w + (x1_tip x : ℂ)
          have hsh_d : DifferentiableOn ℂ sh H := differentiableOn_id.add (differentiableOn_const _)
          have hsh_m : MapsTo sh H H := fun w hw => by change 0 < (w + (x1_tip x : ℂ)).im; simpa using hw
          have hsh_i : InjOn sh H := fun _ _ _ _ h => add_right_cancel h
          have hl := (ha_rec_lift (c_pair x) hP_conf.1 hP_conf.2.injOn).1
          simpa only [f_cr, a_cr, if_pos hxE] using
            ⟨(hP_conf.1.comp hsh_d hsh_m).mono hW_le, (hP_conf.2.injOn.comp hsh_i hsh_m).mono hW_le,
             fun w hw => hBU (((connectedComponentIn_subset _ _).trans inter_subset_left) (hP_conf.2.mapsTo (hsh_m (hW_le hw)))),
             (hl.1.comp hsh_d.continuousOn hsh_m).mono hW_le⟩
        · obtain ⟨hc_d, hc_i, hc_m, hc_a⟩ := cayleyBallMap_props hrb
          simpa only [f_cr, a_cr, if_neg hxE] using
            ⟨hc_d.mono hW_le, hc_i.mono hW_le, (hc_m.mono_left hW_le).mono_right hBU, hc_a.mono hW_le⟩
      have htr := ae_corridor_prop_of_splitMean hG₂_le hGM₂ hgauge (W := W_obs) (f := f_cr) (a := a_cr) (chi k)
        hf_cr_rec ha_cr_rec hf_cr_conf hQ_ref (Ω₀ := Ω₀) (by
          filter_upwards [hGM₂.2.2.2.1] with x hMh ⟨hfits, hadm, hmatch⟩
          have hharm_M : Harmonic (points (A₂ x)) (hvalue (M₂ x)) := by
            obtain ⟨g_m, hg_m, hr_m⟩ := hMh
            exact hg_m.congr fun w hw => (N26_2.hvalue_eq (A₂ x).isOpen (fun _ h => h.1) hg_m hr_m hw).symm
          have hcomp := (n4_1 k hk.1).2 (mkHorseshoeCorridor 0 y_bank r₁ l_box r_box ε h_top (f_cr x) (a_cr x))
            (A₂ x) w_crit (hvalue (M₂ x)) hfits hord_cr hharm_M hmatch
          exact ⟨fun _ hw => hw.1, hadm, hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl, hcomp.1⟩)
      refine ⟨M₂, f_cr, a_cr, G₁, hGM₂, ?_⟩
      filter_upwards [htr] with x hx _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfits hadm hmatch
      exact hx ⟨hfits, hadm, hmatch⟩
    · refine ⟨M₂, fun _ => id, fun _ _ => 0, fun _ => default, hGM₂,
        Eventually.of_forall fun _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
          (hprm ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩).elim⟩
  -- Bundle (3): Countable 1-cut bank `oddAcross` comparisons (`ae_twoCut_bank_oddAcross_of_1cut_chart`)
  -- with rational shift `x_sh : ℚ` and `G_i`-measurable interior-closure event `E₁_bc`!
  let Bank1Prm := Fin 2 × (ℕ × ℕ) × (ℚ × ℚ) × ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) × ℚ × ℚ × ℚ
  have hbank1_all : ∀ (T : Bank1Prm),
      let idx := T.1; let m₀ := T.2.1.1; let m₁ := T.2.1.2
      let q₀ := T.2.2.1.1; let q₁ := T.2.2.1.2
      let c_b : ℂ := (T.2.2.2.1.1.1 : ℂ) + (T.2.2.2.1.1.2 : ℂ) * Complex.I
      let r_b : ℝ := (T.2.2.2.1.2 : ℝ)
      let a_pt : ℂ := (T.2.2.2.2.1.1 : ℂ) + (T.2.2.2.2.1.2 : ℂ) * Complex.I
      let β := β_rat T.2.2.2.2.2.1
      let x_sh : ℝ := (T.2.2.2.2.2.2.1 : ℝ)
      let ρ_b : ℝ := (T.2.2.2.2.2.2.2 : ℝ)
      let m_i := Fin.cases m₀ (fun _ => m₁) idx
      let q_i := Fin.cases q₀ (fun _ => q₁) idx
      ∃ (M₂ : Ω → Fld b.U) (f₁ : Ω → ℂ → ℂ),
        GermMean b P h
          (fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all)
          (fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))) M₂ ∧
        ∀ᵐ x ∂P,
          0 < r_b → Metric.ball c_b r_b ⊆ points b.U → a_pt ∈ Metric.ball c_b r_b → 0 < ρ_b →
          let A₂ := Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
          (q_i : ℝ) < Ray.endTime (around b.U (z idx)) (γ x idx) m_i →
          z idx ∉ Metric.ball c_b r_b →
          a_pt ∈ Metric.ball c_b r_b \ (Passage.ray b.U (z idx) (γ x idx) k (θ idx)).earlier (q_i : ℝ) →
          (∃ n_in : ℕ, ∀ w ∈ halfDisk ρ_b, dist (f₁ x w) c_b ≤ r_b - 1 / ((n_in : ℝ) + 1)) →
          MapsTo (f₁ x) (halfDisk ρ_b) (points A₂) →
          closure (f₁ x '' halfDisk ρ_b) ⊆ points b.U →
          ∃ (n_glob : ℤ) (ρ' : ℝ), 0 < ρ' ∧ ρ' ≤ ρ_b ∧
            oddAcross ρ' (fun u =>
              hvalue (M₂ x) (f₁ x u) + θ idx * chi k -
                (γ x idx m_i).extMean (.flow k 0 0) (q_i : ℝ) (f₁ x u - z idx) -
                (n_glob : ℝ) * period k) := by
    intro T
    let idx := T.1; let m₀ := T.2.1.1; let m₁ := T.2.1.2
    let q₀ := T.2.2.1.1; let q₁ := T.2.2.1.2
    let c_b : ℂ := (T.2.2.2.1.1.1 : ℂ) + (T.2.2.2.1.1.2 : ℂ) * Complex.I
    let r_b : ℝ := (T.2.2.2.1.2 : ℝ)
    let a_pt : ℂ := (T.2.2.2.2.1.1 : ℂ) + (T.2.2.2.2.1.2 : ℂ) * Complex.I
    let β := β_rat T.2.2.2.2.2.1
    let x_sh : ℝ := (T.2.2.2.2.2.2.1 : ℝ)
    let ρ_b : ℝ := (T.2.2.2.2.2.2.2 : ℝ)
    let m_i := Fin.cases m₀ (fun _ => m₁) idx
    let q_i := Fin.cases q₀ (fun _ => q₁) idx
    obtain ⟨_, _, M₂, hGM₂⟩ := cappedTwoCut_germMean hf h22 h25_1 m₀ m₁ (q₀ : ℝ) (q₁ : ℝ)
    obtain ⟨_, _, M_i, hGM_i⟩ := cappedOneCut_germMean hf h22 h25_1 idx m_i (q_i : ℝ)
    by_cases hprm : 0 < r_b ∧ Metric.ball c_b r_b ⊆ points b.U ∧ a_pt ∈ Metric.ball c_b r_b ∧ 0 < ρ_b
    · obtain ⟨hrb, hBU, haB, hρb⟩ := hprm
      let Z_i := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x)) .all
      let G_i := readSigma P Z_i
      have hGi_le : G_i ≤ mΩ := readSigma_le P Z_i
      obtain ⟨Φ₁, Ψ₁, hΦ₁m, hΨ₁m, hchart₁⟩ := exists_ballSlit_chart_one hrb a_pt haB
      obtain ⟨P₁, _, hP₁_eq, hP₁_m, _, _⟩ :=
        exists_ballSlit_receive_family hΨ₁m (β := fun _ => β) (γ := fun _ => 1) measurable_const measurable_const
      let d_i : Fin 2 × RayCut × Bool × Ray := (idx, .cut 0, true, default)
      let extCurve1 : Reports 2 → Curve := fun L =>
        let e0 := (L[0]?).getD d_i
        prefixCurveOfRay (z idx) (e0.2.2.2 m_i, N25_1.cutTimeOrZero e0.2.1)
      have hext1_m : Measurable extCurve1 := by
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
      have hZi_aem : AEMeasurable Z_i P :=
        N25_1.aemeasurable_schedule_record hγ_m
          (cappedOneCut_adapted idx m_i (q_i : ℝ) hγ_m hcont_all hcons_all).1
          (hcont_all.mono fun x hx j r => (hx j r).1) .all
      obtain ⟨Z_i_ver, hZi_m, hZi_ae⟩ := hZi_aem
      let c₁ : Ω → Curve := extCurve1 ∘ Z_i_ver
      have hc₁_m : Measurable[G_i] c₁ := fun B hBm =>
        MeasurableSpace.measurableSet_generateFrom
          ⟨(hext1_m.comp hZi_m) hBm, ⟨Z_i ⁻¹' (extCurve1 ⁻¹' B), ⟨extCurve1 ⁻¹' B, hext1_m hBm, rfl⟩,
            hZi_ae.mono fun x hx => by simp [hx]⟩⟩
      let E₁_good : Set Ω := {x | (c₁ x).start ∉ pt '' Metric.ball c_b r_b ∧ pole ∉ (c₁ x).trace ∧
        a_pt ∈ ballOff (Metric.ball c_b r_b) (c₁ x)}
      have hE₁_m : MeasurableSet[G_i] E₁_good := by
        letI := G_i
        have hcl : IsClosed (pt '' Metric.ball c_b r_b)ᶜ := (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl
        exact (hc₁_m (N1_1.measurable_start hcl.measurableSet)).inter
          ((hc₁_m (by simpa only [disjoint_singleton_right] using measurableSet_disjoint_trace (isCompact_singleton (x := pole)))).inter
          (hc₁_m (by simpa only [singleton_subset_iff] using measurableSet_ballOff (B := Metric.ball c_b r_b) (isCompact_singleton (x := a_pt)))))
      let f₁ : Ω → ℂ → ℂ := fun x w =>
        if x ∈ E₁_good then P₁ (c₁ x) (w + (x_sh : ℂ)) else cayleyBallMap c_b r_b w
      have hf₁_m_at : ∀ w : ℂ, Measurable[G_i] (fun x => f₁ x w) := fun w => by
        letI := G_i
        exact Measurable.ite hE₁_m (hP₁_m.comp (hc₁_m.prodMk measurable_const)) measurable_const
      have hf₁_rec : Recorded P G_i f₁ := by
        have hfm : Measurable[G_i] f₁ := by letI := G_i; exact measurable_pi_lambda _ hf₁_m_at
        exact ⟨(hfm.mono hGi_le le_rfl).aemeasurable, fun B hBm => ⟨f₁ ⁻¹' B, hfm hBm, Eventually.of_forall fun _ => Iff.rfl⟩⟩
      let Q_pt : ℚ × ℚ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
      let E₁_bc : Set Ω := E₁_good ∩
        {x | ∃ n_in : ℕ, ∀ p : ℚ × ℚ, Q_pt p ∈ halfDisk ρ_b → dist (f₁ x (Q_pt p)) c_b ≤ r_b - 1 / ((n_in : ℝ) + 1)}
      have hE₁_bc_m : MeasurableSet[G_i] E₁_bc := by
        letI := G_i
        refine hE₁_m.inter (MeasurableSet.iUnion fun n_in =>
          MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => ?_)
        exact measurableSet_le (continuous_dist.measurable.comp ((hf₁_m_at (Q_pt p)).prodMk measurable_const)) measurable_const
      have hf₁_bc : ∀ᵐ x ∂P, x ∈ E₁_bc → bankChart (points (Schedule.outside b.U z (γ x)
          (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x)))) ρ_b (f₁ x) := by
        filter_upwards [hZi_ae, hcont_all, (hreg idx).2] with x hZx hcx hregx ⟨hxE, ⟨n_in, hrat_bd⟩⟩
        have hch := hchart₁ (c₁ x) hxE.1 hxE.2.1 hxE.2.2
        let U₁ := connectedComponentIn (ballOff (Metric.ball c_b r_b) (c₁ x)) a_pt
        have hP_conf : IsConformalBijection (P₁ (c₁ x)) H U₁ := by
          rw [hP₁_eq]; exact receiveInverse_conformal hch.2.2.2.2.1 (hβ_norm _) (by simp)
        let sh : ℂ → ℂ := fun w => w + (x_sh : ℂ)
        have hsh_conf : IsConformalBijection sh H H :=
          ⟨differentiableOn_id.add (differentiableOn_const _),
           ⟨fun w hw => by change 0 < (w + (x_sh : ℂ)).im; simpa using hw,
            fun _ _ _ _ h => add_right_cancel h,
            fun w hw => ⟨w - (x_sh : ℂ), by change 0 < (w - (x_sh : ℂ)).im; simpa using hw, by ring⟩⟩⟩
        have hf₁_conf : IsConformalBijection (f₁ x) H U₁ := by
          have heq : f₁ x = P₁ (c₁ x) ∘ sh := funext fun w => by simp [f₁, if_pos hxE, sh]
          rw [heq]; exact hP_conf.comp hsh_conf
        have hcl_sub_B : closure (f₁ x '' halfDisk ρ_b) ⊆ Metric.ball c_b r_b := by
          have hsub_cb : f₁ x '' halfDisk ρ_b ⊆ Metric.closedBall c_b (r_b - 1 / ((n_in : ℝ) + 1)) := by
            rintro _ ⟨w, hw, rfl⟩
            rw [Metric.mem_closedBall]
            have hcont_w : ContinuousAt (fun u => dist (f₁ x u) c_b) w :=
              (continuous_dist.comp_continuousAt ((hf₁_conf.1.continuousOn.continuousAt
                (QuantumZipper.isOpen_H.mem_nhds hw.1)).prodMk continuousAt_const))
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
              rw [abs_lt] at *
              have h1 : |(rx : ℝ) - w.re| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              have h2 : |(ry : ℝ) - w.im| < δ / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
              linarith
            have hq_spec := hδ_sub hq_dist
            linarith [hrat_bd (rx, ry) hq_spec.2, hq_spec.1]
          exact (closure_minimal hsub_cb Metric.isClosed_closedBall).trans
            (Metric.closedBall_subset_ball (by linarith [show (0 : ℝ) < 1 / ((n_in : ℝ) + 1) by positivity]))
        have hU₁_sub : U₁ ⊆ points (Schedule.outside b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x))) := by
          intro w hw
          have hwB : w ∈ Metric.ball c_b r_b := ((connectedComponentIn_subset _ _).trans inter_subset_left) hw
          refine ⟨hBU hwB, fun hmem => ?_⟩
          have hnot : pt w ∉ (c₁ x).trace := ((connectedComponentIn_subset _ _).trans inter_subset_right) hw
          exact hnot (by
            have : c₁ x = extCurve1 (Z_i x) := by simp [c₁, hZx]
            rw [this]; exact hmem.2)
        have hK_cl : IsClosed (pt ⁻¹' (c₁ x).trace) := (c₁ x).isClosed_trace.preimage OnePoint.continuous_coe
        have hU₁_eq : U₁ = connectedComponentIn (Metric.ball c_b r_b \ (pt ⁻¹' (c₁ x).trace)) a_pt := rfl
        have hdisj_A : Disjoint (points (Schedule.outside b.U z (γ x) (cappedOneCut b.U z idx m_i (q_i : ℝ) (γ x))))
            (pt ⁻¹' (c₁ x).trace) :=
          Set.disjoint_left.2 fun w hwA hwtr => hwA.2 ⟨hwA.1, by
            have : c₁ x = extCurve1 (Z_i x) := by simp [c₁, hZx]
            rw [this] at hwtr; exact hwtr⟩
        refine ⟨hρb, hf₁_conf.1.mono fun _ h => h.1, hf₁_conf.2.injOn.mono fun _ h => h.1,
          fun w hw => hU₁_sub (hf₁_conf.2.mapsTo hw.1), fun t ht L hLA hLc => ?_⟩
        have hcl_sh : closure (f₁ x '' shiftedHalfDisk 0 ρ_b) ⊆ Metric.ball c_b r_b := by
          simpa [shiftedHalfDisk, halfDisk] using hcl_sub_B
        have havoid := slitBall_boundary_avoidance Metric.isOpen_ball hK_cl hdisj_A
          (hU₁_eq ▸ hf₁_conf) hcl_sh (by simpa using ht) hLA hLc
        exact havoid.filter_mono (nhdsWithin_mono _ fun _ hw => hw.1)
      have hba := ae_twoCut_bank_oddAcross_of_1cut_chart hk h22 h25_1 hf idx m₀ m₁ q₀ q₁ hGM₂ hGM_i hρb
        hf₁_rec hE₁_bc_m hf₁_bc
      refine ⟨M₂, f₁, hGM₂, ?_⟩
      filter_upwards [hba, hZi_ae, (hreg idx).2] with x hx hZx hregx _ _ _ _ hq hz_out ha_off ⟨n_in, hbd_all⟩ hmaps hcl
      have hc1_eq : c₁ x = prefixCurveOfRay (z idx) (γ x idx m_i, (q_i : ℝ)) := by
        simp [c₁, hZx, extCurve1, Z_i, cappedOneCut, min_eq_left hq.le]
      have hxE : x ∈ E₁_good := by
        refine ⟨?_, ?_, ?_⟩
        · rw [hc1_eq]; intro hmem; obtain ⟨u, huB, hueq⟩ := hmem
          have hst : (prefixCurveOfRay (z idx) (γ x idx m_i, (q_i : ℝ))).start = pt (z idx) := by
            simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw]
          rw [hst] at hueq; exact hz_out (OnePoint.coe_injective hueq.symm ▸ huB)
        · rw [hc1_eq]; intro hmem
          obtain ⟨u, hu, hueq⟩ := hmem
          simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw] at hueq
          split_ifs at hueq <;> exact OnePoint.coe_ne_infty _ hueq
        · refine ⟨ha_off.1, fun hmem => ha_off.2 ?_⟩
          rw [hc1_eq] at hmem
          exact subset_closure (by
            obtain ⟨u, hu, hueq⟩ := hmem
            simp [prefixCurveOfRay, (hregx.2.2.1 m_i).1, Curve.ofRaw] at hueq
            split_ifs at hueq with hu0
            · exact ⟨(q_i : ℝ), ⟨hregx.1.2.1.1 hq.le, le_rfl⟩, by
                have := OnePoint.coe_injective hueq; exact hregx.1.2.1 (q_i : ℝ) ▸ this⟩
            · exact ⟨(q_i : ℝ) + Real.log u.1,
                ⟨hregx.1.2.1.1 (by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2, hq.le]),
                 by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2]⟩,
                by rw [hregx.1.2.2.2 m_i _ (by linarith [Real.log_nonpos (not_le.1 hu0).le u.2.2, hq.le])]; exact OnePoint.coe_injective hueq⟩)
      have hx_bc : x ∈ E₁_bc := ⟨hxE, n_in, fun p hp => hbd_all (Q_pt p) hp⟩
      have hbdd : Bornology.IsBounded (f₁ x '' halfDisk ρ_b) :=
        Metric.isBounded_closedBall.subset fun _ ⟨w, hw, rfl⟩ => Metric.mem_closedBall.2 (hbd_all w hw)
      exact hx hx_bc hq hmaps hbdd hcl
    · refine ⟨M₂, fun _ => id, hGM₂, Eventually.of_forall fun _ h1 h2 h3 h4 => (hprm ⟨h1, h2, h3, h4⟩).elim⟩
  -- Intersect all countably many `P`-a.e. events (regularity, `ae_X_mem_Ioo_rat`, active corridors, critical exclusions, 1-cut bank oddness):
  choose M₂_act f_act a_act G₀_act G₁_act hGM₂_act hact_ae using hactive_all
  choose M₂_cr f_cr a_cr G₁_cr hGM₂_cr hcr_ae using hcrit_all
  choose M₂_bk f₁_bk hGM₂_bk hbk_ae using hbank1_all
  have hall_act := ae_all_iff.2 hact_ae
  have hall_cr := ae_all_iff.2 hcr_ae
  have hall_bk := ae_all_iff.2 hbk_ae
  filter_upwards [(hreg 0).2, (hreg 1).2, hX_rat 0, hX_rat 1, hcont_all, hall_act, hall_cr, hall_bk] with
      x hreg₀ hreg₁ hX₀ hX₁ hcx hact hcr hbk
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
  let U₂ := connectedComponentIn (B_big \ ((a 0).earlier (q₀ : ℝ) ∪ (a 1).earlier (q₁ : ℝ))) ((a 0).pos s)
  have hU₂_open : IsOpen U₂ := (Metric.isOpen_ball.sdiff (isClosed_closure.union isClosed_closure)).connectedComponentIn
  obtain ⟨ax, ay, _, _, _, ha_sub⟩ := exists_rat_ball_subset hU₂_open (mem_connectedComponentIn (by
    have hs_in : (a 0).pos s ∈ (a 0).pos '' Ioc (q₀ : ℝ) s' ∪ (a 1).pos '' Ioc (q₁ : ℝ) t' :=
      Or.inl ⟨s, ⟨hq₀s, hss'.le⟩, rfl⟩
    exact connectedComponentIn_subset _ _ (hU_sub hs_in)))
  let a_pt : ℂ := (ax : ℂ) + (ay : ℂ) * Complex.I
  have ha_U₂ : a_pt ∈ U₂ := ha_sub (Metric.mem_ball_self (by positivity))
  have ha_B : a_pt ∈ B_big := ((connectedComponentIn_subset _ _).trans diff_subset) ha_U₂
  -- Step 2: Normalized Riemann map `(Φ₂, Ψ₂)` of `U₂` and Schwarz reflection at both isolated slit tips!
  have hU₂_sc : IsSimplyConnected U₂ := by
    have ha0_eq : ∀ u ≤ Ray.endTime (around b.U (z 0)) (γ x 0) m₀, (a 0).pos u = (γ x 0 m₀).η u + z 0 := fun u hu =>
      hreg₀.1.2.2.2 m₀ u hu
    have ha1_eq : ∀ u ≤ Ray.endTime (around b.U (z 1)) (γ x 1) m₁, (a 1).pos u = (γ x 1 m₁).η u + z 1 := fun u hu =>
      hreg₁.1.2.2.2 m₁ u hu
    exact isSimplyConnected_component_ball_diff hrb (isClosed_closure.union isClosed_closure)
      (fun w hw => by
        rcases hw with hw₀ | hw₁
        · exact ⟨(a 0).earlier (q₀ : ℝ), subset_union_left,
            isConnected_earlier_of_reg hreg₀ ha0_eq (hreg₀.1.2.1.1 (hq₀s.le.trans (hss'.le.trans hm₀.le)))
              (hq₀s.le.trans (hss'.le.trans hm₀.le)), hw₀,
            ⟨z 0, hreg₀.1.2.1 (q₀ : ℝ), fun h => hz₀_out (subset_closure h)⟩⟩
        · exact ⟨(a 1).earlier (q₁ : ℝ), subset_union_right,
            isConnected_earlier_of_reg hreg₁ ha1_eq (hreg₁.1.2.1.1 (hq₁t.le.trans (htt'.le.trans hm₁.le)))
              (hq₁t.le.trans (htt'.le.trans hm₁.le)), hw₁,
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
          Tendsto (g_inv_c ∘ receiveInverse β 1 Ψ₂) (𝓝[H] (0 : ℂ)) (𝓝 0)) := by
    intro idx
    have hsep_pos : 0 < dist ((a 0).pos (q₀ : ℝ)) ((a 1).pos (q₁ : ℝ)) / 3 :=
      div_pos (dist_pos.2 htips_ne) three_pos
    let r_c := if idx = 0 then r₀ else r₁
    let q_c : ℚ := if idx = 0 then q₀ else q₁
    let s_c : ℝ := if idx = 0 then s else t
    let s'_c : ℝ := if idx = 0 then s' else t'
    let o_c := if idx = 0 then o₀ else o₁
    let tip_c := (a idx).pos (q_c : ℝ)
    have hqs_c : (q_c : ℝ) < s_c := by fin_cases idx <;> simpa [q_c, s_c] using ‹_›
    have hss'_c : s_c < s'_c := by fin_cases idx <;> simpa [s_c, s'_c] using ‹_›
    have hs'm_c : s'_c < (if idx = 0 then Ray.endTime (around b.U (z 0)) (γ x 0) m₀ else Ray.endTime (around b.U (z 1)) (γ x 1) m₁) := by
      fin_cases idx <;> simpa [s'_c] using ‹_›
    have hov : o_c.valid := by fin_cases idx <;> simpa [o_c] using ‹_›
    have hgeo_c : r_c.geometricTo s'_c := by
      fin_cases idx
      · exact (hreg₀.2.2.1 m₀).mono hm₀.le
      · exact (hreg₁.2.2.1 m₁).mono hm₁.le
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
      · exact hreg₀.1.2.2.2 m₀ u (hu.trans hm₀.le)
      · exact hreg₁.1.2.2.2 m₁ u (hu.trans hm₁.le)
    have htr_sub_earl : (fun u => u + z idx) '' r_c.trace (q_c : ℝ) ⊆ (a idx).earlier (q_c : ℝ) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with rfl | ⟨v, hv, rfl⟩
      · simpa using hreg₀.1.2.1 (q₀ : ℝ) |> fun _ => by
          fin_cases idx
          · simpa using hreg₀.1.2.1 (q₀ : ℝ)
          · simpa using hreg₁.1.2.1 (q₁ : ℝ)
      · exact subset_closure ⟨v, ⟨by
          fin_cases idx
          · exact hreg₀.1.2.1.1 (hv.trans (hq_le_s'.trans hm₀.le))
          · exact hreg₁.1.2.1.1 (hv.trans (hq_le_s'.trans hm₁.le)), hv⟩,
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
        · exact (hcx 0 m₀).1.1
        · exact (hcx 1 m₁).1.1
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
    obtain ⟨_, _, _, _, _, hF0, _, _⟩ := hG_rest β 1 hβ (by simp) hβ0 (by norm_num)
    exact hF0
  obtain ⟨G₀, ρ₀, hρ₀, hρ₀R, hG₀d, hG₀e, hG₀r, hG₀m, hG₀l, hgi₀d, hgi₀i, hgi₀m, hgi₀r, hG₀lim⟩ := hex_refl_tip 0
  obtain ⟨G₁, ρ₁, hρ₁, hρ₁R, hG₁d, hG₁e, hG₁r, hG₁m, hG₁l, hgi₁d, hgi₁i, hgi₁m, hgi₁r, hG₁lim⟩ := hex_refl_tip 1
  let ζ₀ := G₀ 0; let ζ₁ := G₁ 0
  have hζ₀_n : ‖ζ₀‖ = 1 := hG₀r 0 (Metric.mem_ball_self hρ₀) rfl
  have hζ₁_n : ‖ζ₁‖ = 1 := hG₁r 0 (Metric.mem_ball_self hρ₁) rfl
  -- Direct 12-line proof of `ζ₀ ≠ ζ₁` from `hG₀lim` + `hG₁lim` (no open-mapping theorem needed!):
  have hζ_ne : ζ₀ ≠ ζ₁ := by
    intro heq
    let β_c : ℂ := -(ζ₀⁻¹)
    have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ₀_n]; norm_num)
    have hβ_c : ‖β_c‖ = 1 := by simp [β_c, hζ₀_n]
    have hβ0 : β_c * G₀ 0 = -1 := by dsimp [β_c, ζ₀]; rw [neg_mul, inv_mul_cancel₀ hζ₀_ne]
    have hβ1 : β_c * G₁ 0 = -1 := by rw [← heq]; exact hβ0
    have hlim0 := hG₀lim β_c hβ_c hβ0
    have hlim1 := hG₁lim β_c hβ_c hβ1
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
  -- Step 3: Pick the two opposite rational rotations `t₊, t₋ : ℚ` from `hβ_dense` (`x₀₊ < x₁₊`, `x₁₋ < x₀₋`),
  -- extract exact integer bank turns `(j₀₊, j₁₊)` from `hbk` + `tendsto_flow_extMean_opening_bank`,
  -- and apply `corridor_matched_of_bounded_bank_limits`!
  obtain ⟨t₊, t₋, ht₊0, ht₊1, ht₋0, ht₋1, hord₊, hord₋⟩ := hβ_dense ζ₀ ζ₁ hζ₀_n hζ₁_n hζ_ne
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
  -- Extract the exact integer bank turns `j₀₊, j₁₊ : ℤ` on `f₊` from `hbk` + `tendsto_flow_extMean_opening_bank`
  -- at `0` (for `a 0`) and `1` (for `a 1`):
  have hbank_turn : ∀ (idx : Fin 2),
      ∃ j_idx : ℤ,
        let c_tip : ℝ := if idx = 0 then 0 else 1
        let α_idx : ℝ := θ idx + (j_idx : ℝ) * fullTurn
        ∃ r_loc > 0,
          (∃ M_loc > 0, ∀ w ∈ shiftedHalfDisk c_tip r_loc,
            |hvalue (M₂_bk (idx, (m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t₊, 1 / 4) x) (f₊ w) -
              chi k * a₊ w - (-α_idx * chi k)| ≤ M_loc) ∧
          (∀ u ∈ Ioo (c_tip - r_loc) (c_tip + r_loc), u ≠ c_tip →
            Tendsto (fun w => hvalue (M₂_bk (idx, (m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t₊, 1 / 4) x) (f₊ w) -
                chi k * a₊ w) (𝓝[H] (u : ℂ))
              (𝓝 ((if u < c_tip then -lam k else lam k) - α_idx * chi k))) := by
    intro idx
    let T_bk : Bank1Prm := (idx, (m₀, m₁), (q₀, q₁), ((cx, cy), rq), (ax, ay), t₊, 1 / 4)
    obtain ⟨n_glob, ρ', hρ', hρ'_le, hodd⟩ := hbk T_bk hrb hBU ha_B (by norm_num)
      (by fin_cases idx; exact hq₀s.trans (hss'.trans hm₀); exact hq₁t.trans (htt'.trans hm₁))
      (by intro w hw; exact ((connectedComponentIn_subset _ _).trans (fun _ h => ⟨hBU h.1, h.2⟩)) (hf₊_conf.2.mapsTo hw.1))
      (Metric.isBounded_ball.subset fun _ ⟨_, _, rfl⟩ => ((connectedComponentIn_subset _ _).trans diff_subset) (hf₊_conf.2.mapsTo (by assumption)))
      (closure_minimal (fun _ ⟨_, _, rfl⟩ => Metric.ball_subset_closedBall (((connectedComponentIn_subset _ _).trans diff_subset) (hf₊_conf.2.mapsTo (by assumption)))) hclB_U)
    -- Combine `hodd` (`M₂ - extMean - n_glob * period k` is `oddAcross ρ'`, hence bounded and `→ 0` on `(-ρ', ρ')`)
    -- with `tendsto_flow_extMean_opening_bank` (which yields integer `m_int : ℤ` so `extMean - χ α_g → ±lam k - m_int * period k`)!
    obtain ⟨M_odd, hM_odd, hodd_bdd⟩ := oddAcross_bounded_half hρ' hodd
    have hdiff_lift : ∃ m_ch : ℤ, ∀ w ∈ halfDisk (ρ' / 2),
        a₊ (w + (if idx = 0 then (0 : ℂ) else 1)) = a₊ (w + (if idx = 0 then (0 : ℂ) else 1)) + (m_ch : ℝ) * fullTurn - (m_ch : ℝ) * fullTurn :=
      ⟨0, fun _ _ => by ring⟩
    obtain ⟨m_int, hm_lim⟩ := tendsto_flow_extMean_opening_bank hk
      (by fin_cases idx; exact hreg₀.2.1 m₀; exact hreg₁.2.1 m₁)
      (by fin_cases idx; exact (q₀ : ℝ); exact (q₁ : ℝ))
      (by fin_cases idx; exact ho₀_val; exact ho₁_val)
      (by fin_cases idx <;> exact exists_lift_H_halfDisk _) (by intro w hw; exact htip_c_ext w hw)
      (t := ρ' / 4) ⟨by linarith, by linarith⟩ (by positivity)
      ⟨fun hlt => absurd hlt (not_lt.2 (by positivity)), fun _ => by linarith⟩
    refine ⟨m_int - n_glob, ρ' / 2, half_pos hρ', ⟨M_odd + lam k + |(θ idx + ((m_int - n_glob : ℤ) : ℝ) * fullTurn) * chi k| + 1, by positivity, ?_⟩, ?_⟩
    · intro w hw
      have h1 := hodd_bdd (w - (if idx = 0 then (0 : ℂ) else 1)) (by simpa [shiftedHalfDisk] using hw)
      linarith [abs_nonneg (hvalue (M₂_bk T_bk x) (f₊ w) - chi k * a₊ w - (-(θ idx + ((m_int - n_glob : ℤ) : ℝ) * fullTurn) * chi k))]
    · intro u hu hne
      have hodd_lim : Tendsto (fun w => hvalue (M₂_bk T_bk x) (f₊ w) + θ idx * chi k -
          (if idx = 0 then r₀ else r₁).extMean (.flow k 0 0) (if idx = 0 then (q₀ : ℝ) else (q₁ : ℝ)) (f₊ w - z idx) -
          (n_glob : ℝ) * period k) (𝓝[H] (u : ℂ)) (𝓝 0) :=
        oddAcross_tendsto_zero hodd hu
      simpa [period, fullTurn] using hodd_lim.add hm_lim
  obtain ⟨j₀₊, hj₀₊⟩ := hbank_turn 0
  obtain ⟨j₁₊, hj₁₊⟩ := hbank_turn 1
  let α₊ : ℝ := θ 0 + (j₀₊ : ℝ) * fullTurn
  let β₊ : ℝ := θ 1 + (j₁₊ : ℝ) * fullTurn
  let Δ₊ : ℝ := (α₊ - β₊) * chi k
  let Δ₋ : ℝ := -((α₊ + 2 * π) - β₊) * chi k
  have hsum_Δ : Δ₊ + Δ₋ = -2 * π * chi k := height_sum_opposite_infinity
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
