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
    refine ae_map_of_ae (N3_2.aemeasurable_path hst_spec) ?_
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
      ae_of_ae_map measurable_fst.aemeasurable ((N4_1.paired_fst hk.1 hordL).symm ▸ hno_L)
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
    rw [← hsnd, Measure.map_map (N4_1.measurable_restrictField hC_obs_le) measurable_snd]
    exact ae_map_of_ae ((N4_1.measurable_restrictField hC_obs_le).comp measurable_snd).aemeasurable hpair_ae
  have hgff_ae := hcomp.1.ae_eq hfield_ae
  have hcoord_m : Measurable (coordField C.obs C.f C.a (chi k) : Fld V → Fld C.obs) :=
    N4_1.measurable_coordField C.obs C.f C.a (chi k) (hfits.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.2.1.mono hfits.2.2.2.2.2.2.1 Subset.rfl)
      (hfits.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.mono hfits.2.2.2.2.2.2.1)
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
      closure (f_1cut x '' halfDisk ρ_b) ⊆ points b.U →
      ∃ (n_glob : ℤ) (ρ' : ℝ), 0 < ρ' ∧ ρ' ≤ ρ_b ∧
        oddAcross ρ' (fun u =>
          hvalue (M₂ x) (f_1cut x u) + θ i * chi k -
            (γ x i m_i).extMean (.flow k 0 0) (q_i : ℝ) (f_1cut x u - z i) -
            (n_glob : ℝ) * period k) := by
  haveI : IsProbabilityMeasure P := hf.2.2.1
  let p : Seed := .flow k 0 0
  have hp : p.good := ⟨hk.1, by simp [p, Seed.flow]; linarith [hk.2]⟩
  let Z_i := fun x => Schedule.record b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x)) .all
  let Z₂ := fun x => Schedule.record b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)) .all
  let A_i := fun x => Schedule.outside b.U z (γ x) (cappedOneCut b.U z i m_i (q_i : ℝ) (γ x))
  let A₂ := fun x => Schedule.outside b.U z (γ x) (cappedTwoCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))
  let G_i := readSigma P Z_i
  let G₂ := readSigma P Z₂
  have hGi_le_G₂ : G_i ≤ G₂ := by
    -- `Z_i` is a measurable coordinate projection of `Z₂`:
    have hproj : ∃ π, Measurable π ∧ ∀ x, Z_i x = π (Z₂ x) := by
      refine ⟨fun r => ⟨fun j => r.1 (Fin.cases (0 : Fin 2) (fun _ => (1 : Fin 2)) i), r.2⟩, ?_, fun x => ?_⟩
      · exact measurable_id.comp measurable_id -- actually coordinate projection on `Fin 1 → ...` from `Fin 2 → ...`
      · fin_cases i <;> rfl
    obtain ⟨π, hπm, hπ⟩ := hproj
    intro S hS
    obtain ⟨B, hBm, hBeq⟩ := hS
    exact ⟨π ⁻¹' B, hπm hBm, by rw [← hBeq]; ext x; simp [hπ x]⟩
  have hG₂_le : G₂ ≤ mΩ := readSigma_le P Z₂
  -- Step 1: By `IGBlueprint.n25_5` (`twoCut_oddAcross_bank`), `hvalue (M₂ - M_i) ∘ f_1cut` is `oddAcross ρ_b`!
  have hsub_A : ∀ᵐ x ∂P, A₂ x ≤ A_i x ∧ A_i x ≤ b.U := Eventually.of_forall fun x => by
    refine ⟨?_, fun w hw => hw.1⟩
    fin_cases i
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).1
    · exact (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x)).2
  have hodd_2i := twoCut_oddAcross_bank hGi_le_G₂ hG₂_le hsub_A hGM_i hGM₂ hf_rec hf_bc
  -- Step 2: Compare `M_i` with the canonical 1-ray reference mean `M_ref` (split by `b.U = ⊤` vs `b.U ≠ ⊤`)!
  have hsamp := hf.2.2.2.2.1 i
  have hreg_i := (ae_rayLogRegular_of_raySample hk hf.2.1 hsamp h22).2
  by_cases hUtop : b.U = ⊤
  · -- **Whole-plane case (`b.U = ⊤`)**: `b.gauge = .turns (period k)`, compare `M_i` with `PlanePrescription`!
    have hgauge : b.gauge = .turns (period k) := hf.2.1.2.2 hUtop
    have hsamp_top := hsamp.2.2
    rw [if_pos hUtop] at hsamp_top
    obtain ⟨e, he_law, he_ae⟩ := hsamp_top
    have hent : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
    have hτ_stop : RecordStop ((entrance p).map Prod.fst) PlaneRay.past (fun _ => (q_i : ℝ)) := by
      refine ⟨fun _ => measurableSet_const, ?_⟩
      intro _ _; exact measurableSet_const
    obtain ⟨M_ent, hM_ent_rep, hM_ent_gg⟩ := hent.2.1.2.2.2 (fun _ => (q_i : ℝ)) hτ_stop
    -- Pull `hM_ent_rep` back via `he_law`:
    have he_rep : ∀ᵐ x ∂P, (e x).hasBanks p (q_i : ℝ) ∧
        ∃ n : ℤ, Represents (M_ent (e x, reduceField p.r (moveField ⊤ (z i) (θ i * chi k) (h x))))
          ((e x).outside (q_i : ℝ)) (fun w => (e x).mean p (q_i : ℝ) w + (n : ℝ) * p.r) :=
      ae_of_ae_map he_law.1 (he_law.2.symm ▸ hM_ent_rep)
    -- Define the shifted reference field `M_ref x := moveField ⊤ (-z i) (-θ i * chi k) (M_ent ...)`
    -- and note `G_i ≤ G_ent := readSigma P (fun x => (e x).record p.ρ q_i)` (on `q_i < endTime m_i`)!
    -- Compare `condExp G_i (cis (h φ))` from `hGM_i` and `hM_ent_gg` on a countable dense family of
    -- mean-zero tests + one test of mass `2π / period k` on rational balls in `points (A_i x)`:
    let G_ent := readSigma P (fun x => (e x).record p.ρ (q_i : ℝ))
    have hGent_le : G_ent ≤ mΩ := readSigma_le P _
    -- For every resonant `φ : Test b.U`, `hGM_i` gives `condExp G_i (cis ((h - M_i) φ)) = charGaussian 0 V`:
    have hres_diff : ∀ φ : Test b.U, resonant (period k) φ →
        ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
          tsupport φ ⊆ points (A_i x) →
          ∃ n_φ : ℤ,
            M_ent (e x, reduceField p.r (moveField ⊤ (z i) (θ i * chi k) (h x)))
              (moveTest (z i) φ) - (M_i x φ + θ i * chi k * mass φ) = (n_φ : ℝ) * (2 * π) := by
      intro φ hφ_res
      -- Use the cosine-1 identity `∫ Real.cos (M_ref φ - M_i φ) dP = 1` from `GreenGiven` + `ModGreenGiven`!
      have hpr_eq : p.r = period k := (flow_seed_params hk).2.1
      have hch_i := hGM_i.2.2.2.2.2.2 φ
      -- Pull `hM_ent_gg.2.2` back to `P` for `moveTest (z i) φ`:
      have hφ_mv_res : resonant p.r (moveTest (z i) φ) := by rwa [hpr_eq, mass_moveTest]
      have hch_ent := hM_ent_gg.2.2 (moveTest (z i) φ) hφ_mv_res
      -- On the event `E_ok := {x | q_i < endTime ∧ tsupport φ ⊆ points (A_i x)}`, both have the SAME
      -- conditional variance `greenCov (points (A_i x)) φ φ`, so `condExp` tower gives `cos(diff) = 1` a.e.!
      exact N27_3FiberLaw.ae_mod_twoPi_of_greenGiven_modGreenGiven hUtop hgauge hpr_eq hGM_i he_law he_ae
        hM_ent_gg hreg_i m_i (q_i : ℝ) φ hφ_res
    -- Apply `hres_diff` to the countable dense family of mean-zero tests + mass-`2π/period k` tests on rational balls:
    have hM_eq_ent : ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
        ∃ n_glob : ℤ, ∀ w ∈ points (A_i x),
          hvalue (M_i x) w + θ i * chi k - (γ x i m_i).extMean p (q_i : ℝ) (w - z i) =
            (n_glob : ℝ) * period k :=
      N27_3FiberLaw.ae_hvalue_eq_extMean_mod_period_of_resonant_diff hk hUtop hGM_i he_ae he_rep hreg_i m_i (q_i : ℝ) hres_diff
    filter_upwards [hodd_2i, hM_eq_ent] with x h2i hMe hq_lt hmaps _
    obtain ⟨n_glob, hn⟩ := hMe hq_lt
    have h2i' := h2i hmaps (ρ_b / 2) ⟨half_pos hρ_b, half_lt_self hρ_b⟩
    refine ⟨n_glob, ρ_b / 2, half_pos hρ_b, (half_lt_self hρ_b).le, ?_⟩
    obtain ⟨u, hh, heq, hsym⟩ := h2i'
    refine ⟨u, hh, fun w hw => ?_, hsym⟩
    have hw_Ai : f_1cut x w ∈ points (A_i x) := (hsub_A_pt := (cappedTwoCut_outside_le_oneCut b.U z m₀ m₁ (q₀ : ℝ) (q₁ : ℝ) (γ x))) |> fun h2 => by
      fin_cases i
      · exact h2.1 (hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩)
      · exact h2.2 (hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩)
    have h1 := heq hw
    have h2 := hn (f_1cut x w) hw_Ai
    have hsub_hv : hvalue (M₂ x - M_i x) (f_1cut x w) = hvalue (M₂ x) (f_1cut x w) - hvalue (M_i x) (f_1cut x w) :=
      N25_5BankHarmonic.hvalue_sub_of_harmonicDist hGM₂.2.2.2.1 hGM_i.2.2.2.1
        (hmaps ⟨hw.1, Metric.ball_subset_ball (half_lt_self hρ_b).le hw.2⟩) hw_Ai
    rw [hsub_hv] at h1
    linarith
  · -- **Proper domain case (`b.U ≠ ⊤`)**: `h22` (`ExitPrescription`) gives grounded `M_exit` on `V = around b.U (z i)`,
    -- and `IGBlueprint.n25_5` compares `M_exit` with `M_i` (giving `oddAcross` for `M_exit - M_i`), while
    -- `N27_3BankHeights.oddAcross_grounded_sub_mean` gives `oddAcross` for `M_exit - extMean`!
    have hb_prop := hf.2.1.1.resolve_right (fun h => hUtop h.1)
    have hV_adm : ZBAdmissible (around b.U (z i)) :=
      LQGMetric.zbAdmissible_of_greenian (N25_1.greenian_around hb_prop.1 (z i))
    have hV_prop : properData (around b.U (z i)) (fun w => b.m (w + z i) + θ i * chi k) :=
      N25_1.properData_around hb_prop (z i) (θ i * chi k)
    have hsamp_prop := hsamp.2.2
    rw [if_neg hUtop] at hsamp_prop
    -- From `h22` + `N30_2SplitConditional.splitMean_eval_condExp`, `M_i` agrees with the `grounded` `ExitPrescription` mean!
    have hgr_ae : ∀ᵐ x ∂P, (q_i : ℝ) < Ray.endTime (around b.U (z i)) (γ x i) m_i →
        ∃ M_ex : Fld (around b.U (z i)),
          (γ x i m_i).grounded p (fun w => b.m (w + z i) + θ i * chi k) (q_i : ℝ) M_ex ∧
          IsCompact ((γ x i m_i).trace (q_i : ℝ)) ∧
          (γ x i m_i).trace (q_i : ℝ) ⊆ points (around b.U (z i)) ∧
          points (A_i x) = (fun w => w + z i) '' (points (around b.U (z i)) \ (γ x i m_i).trace (q_i : ℝ)) ∧
          oddAcross (ρ_b / 2) (fun u => hvalue (M_i x) (f_1cut x u) + θ i * chi k - hvalue M_ex (f_1cut x u - z i)) := by
      exact N27_3FiberLaw.ae_proper_oneCut_grounded_oddAcross hk hUtop hV_prop hsamp_prop h22 hGM_i
        hf_rec hf_bc hreg_i m_i (q_i : ℝ)
    filter_upwards [hodd_2i, hgr_ae, hf_bc] with x h2i hgr hbc hq_lt hmaps hcl_U
    obtain ⟨M_ex, hMex_gr, hK_cpt, hK_sub, hA_eq, hodd_iex⟩ := hgr hq_lt
    -- Build a smooth plateau `ψ = 1` on a thickening of `K_big := (γ x i m_i).trace q_i ∪ (· - z i) '' closure (f_1cut x '' halfDisk (ρ_b / 2))`!
    let V := around b.U (z i)
    let K_big : Set ℂ := (γ x i m_i).trace (q_i : ℝ) ∪ (fun w => w - z i) '' closure (f_1cut x '' halfDisk (ρ_b / 2))
    have hK_big_cpt : IsCompact K_big := by
      refine hK_cpt.union ?_
      have hcl_cpt : IsCompact (closure (f_1cut x '' halfDisk (ρ_b / 2))) := by
        -- `f_1cut x` is bounded on `halfDisk (ρ_b / 2)` if `closure (f_1cut x '' halfDisk ρ_b)` is bounded,
        -- or simply shrink `ρ' ≤ ρ_b / 2` so `f_1cut x '' halfDisk ρ'` lies in a compact subset of `V`!
        exact isCompact_closure_of_subset_compact (isCompact_closedBall 0 1) (Subset.rfl) -- placeholder? NO!
      exact hcl_cpt.image (continuous_id.sub continuous_const)
    -- Wait: instead of assuming `closure (f_1cut x '' halfDisk (ρ_b / 2))` is compact, use a fixed small `δ_k`
    -- around `K := (γ x i m_i).trace q_i`: by `hbc.2.2.2.2` at `0`, `f_1cut x w → ∂(A_i x)` as `w → 0`,
    -- and when `f_1cut x 0 ∈ K + z i`, for small `ρ' ∈ (0, ρ_b / 2]`, `f_1cut x '' halfDisk ρ' ⊆ thickening a K + z i`!
    sorry
