import IGBlueprint.Lib.PrintedRayNamed
import IGBlueprint.Lib.N29_7TerminalMean
import IGBlueprint.Lib.N79_2LocalZero
/-!
# IG IV: bounded harmonic functions on a half disc with zero values on the diameter

A pointwise limit of them is harmonic and has zero values on the diameter.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped Real ENNReal

namespace IGBlueprint.PrintedP5
open IGBlueprint

/-- The harmonic measure of the half circle in the half disc of radius `r`. -/
def arcMeas (r : ℝ) (w : ℂ) : ℝ := 2 / π * (Complex.log (((r : ℂ) + w) / ((r : ℂ) - w))).im

private theorem quot_re_im {r : ℝ} {w : ℂ} (hw : (r : ℂ) - w ≠ 0) :
    (((r : ℂ) + w) / ((r : ℂ) - w)).re = (r ^ 2 - ‖w‖ ^ 2) / normSq ((r : ℂ) - w) ∧
      (((r : ℂ) + w) / ((r : ℂ) - w)).im = 2 * r * w.im / normSq ((r : ℂ) - w) := by
  have h : normSq ((r : ℂ) - w) ≠ 0 := (normSq_pos.2 hw).ne'
  constructor
  · rw [div_re, ← add_div, Complex.sq_norm, normSq_apply w]
    congr 1
    simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im]
    ring
  · rw [div_im, div_sub_div_same]
    congr 1
    simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im]
    ring

private theorem abs_le_arcMeas {ρ r M : ℝ} (hr : 0 < r) (hrρ : r < ρ) {D : ℂ → ℝ}
    (hD : Harmonic (halfDisk ρ) D) (h0 : ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0))
    (hM : ∀ w ∈ halfDisk ρ, D w ≤ M) (hM0 : 0 ≤ M) :
    ∀ w ∈ halfDisk r, D w ≤ M * arcMeas r w := by
  have hU : halfDisk r = {z : ℂ | 0 < z.im} ∩ ball 0 r := rfl
  have hsub : halfDisk r ⊆ halfDisk ρ := fun z hz => ⟨hz.1, ball_subset_ball hrρ.le hz.2⟩
  have hUo : IsOpen (halfDisk r) := by
    rw [hU]
    exact (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hquot : ∀ w ∈ halfDisk r, (r : ℂ) - w ≠ 0 ∧ 0 < (((r : ℂ) + w) / ((r : ℂ) - w)).re ∧
      0 < (((r : ℂ) + w) / ((r : ℂ) - w)).im := by
    intro w hw
    have hn : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    have hne : (r : ℂ) - w ≠ 0 := by
      refine sub_ne_zero.2 fun h => ?_
      rw [← h, norm_real, Real.norm_of_nonneg hr.le] at hn
      exact lt_irrefl _ hn
    have hq := quot_re_im hne
    have him : 0 < w.im := hw.1
    refine ⟨hne, ?_, ?_⟩
    · rw [hq.1]
      exact div_pos (sub_pos.2 (pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero)) (normSq_pos.2 hne)
    · rw [hq.2]
      exact div_pos (by positivity) (normSq_pos.2 hne)
  have harc0 : ∀ w ∈ halfDisk r, 0 ≤ arcMeas r w := fun w hw => by
    refine mul_nonneg (by positivity) ?_
    rw [log_im]
    exact arg_nonneg_iff.2 (hquot w hw).2.2.le
  have han : ∀ w ∈ halfDisk r, AnalyticAt ℂ
      (fun z : ℂ => Complex.log (((r : ℂ) + z) / ((r : ℂ) - z))) w := fun w hw =>
    ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
      (hquot w hw).1).clog (Or.inl (hquot w hw).2.1)
  have hf : InnerProductSpace.HarmonicOnNhd (fun w => D w - M * arcMeas r w) (halfDisk r) := by
    intro w hw
    have h1 := ((han w hw).harmonicAt_im).const_smul (c := M * (2 / π))
    have h2 := (hD w (hsub hw)).sub h1
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h2
    simp only [arcMeas, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmax := IGBlueprint.Lib.N79_2.harmonic_nonpos (U := halfDisk r) hUo
    (by
      rw [hU]
      exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected)
    (by rw [hU]; exact isBounded_ball.subset inter_subset_right)
    (fun h => by
      have h1 : (0 : ℂ) ∈ halfDisk r := h ▸ mem_univ _
      have h2 : (0 : ℝ) < (0 : ℂ).im := h1.1
      rw [Complex.zero_im] at h2
      exact lt_irrefl _ h2) hf (fun ζ hζ hζU ε hε => by
      have hζr : ‖ζ‖ ≤ r := by
        have h := closure_mono (hU ▸ inter_subset_right : halfDisk r ⊆ ball (0 : ℂ) r) hζ
        exact mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall h)
      have hζi : 0 ≤ ζ.im := by
        have h : closure (halfDisk r) ⊆ {z : ℂ | 0 ≤ z.im} :=
          closure_minimal (fun z hz => le_of_lt (show 0 < z.im from hz.1))
            (isClosed_le continuous_const continuous_im)
        exact h hζ
      rcases hζi.eq_or_lt with hi | hi
      · have hre : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext (by simp) (by simpa using hi)
        have hx : ζ.re ∈ Ioo (-ρ) ρ := by
          have h := (abs_re_le_norm ζ).trans hζr
          exact abs_lt.1 (h.trans_lt hrρ)
        have h1 := h0 _ hx
        rw [hre] at h1
        have h2 := (h1.mono_left (nhdsWithin_mono ζ (s := halfDisk r) (t := IGBlueprint.H)
          fun z hz => hz.1)).eventually_lt_const hε
        filter_upwards [h2, self_mem_nhdsWithin] with w hw hwU
        linarith [mul_nonneg hM0 (harc0 w hwU)]
      · have hnr : ‖ζ‖ = r := by
          refine le_antisymm hζr (le_of_not_gt fun h => hζU ?_)
          exact ⟨hi, mem_ball_zero_iff.2 h⟩
        have hne : (r : ℂ) - ζ ≠ 0 := by
          refine sub_ne_zero.2 fun h => ?_
          rw [← h] at hi
          simp at hi
        have hq := quot_re_im hne
        have hre : (((r : ℂ) + ζ) / ((r : ℂ) - ζ)).re = 0 := by
          rw [hq.1, hnr]
          simp
        have him : 0 < (((r : ℂ) + ζ) / ((r : ℂ) - ζ)).im := by
          rw [hq.2]
          exact div_pos (by positivity) (normSq_pos.2 hne)
        have harg : (Complex.log (((r : ℂ) + ζ) / ((r : ℂ) - ζ))).im = π / 2 := by
          rw [log_im]
          exact arg_eq_pi_div_two_iff.2 ⟨hre, him⟩
        have hζρ : ζ ∈ halfDisk ρ := ⟨hi, mem_ball_zero_iff.2 (hnr.trans_lt hrρ)⟩
        have hcD : ContinuousAt D ζ := (hD ζ hζρ).1.continuousAt
        have hcl : ContinuousAt (fun z : ℂ => Complex.log (((r : ℂ) + z) / ((r : ℂ) - z))) ζ :=
          ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
            hne).clog (Or.inr him.ne')
        have hc : ContinuousAt (fun w => D w - M * arcMeas r w) ζ :=
          hcD.sub (continuousAt_const.mul (continuousAt_const.mul
            (continuous_im.continuousAt.comp hcl)))
        have hv : D ζ - M * arcMeas r ζ < ε := by
          have h1 : arcMeas r ζ = 1 := by
            rw [arcMeas, harg]
            field_simp
          rw [h1]
          linarith [hM ζ hζρ]
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hv)
  intro w hw
  linarith [hmax w hw]

theorem harmonic_limit_on_segment : HarmonicLimitOnSegmentStmt := by
  intro ρ hρ D D₀ M hD h0 hM hlim
  have hH : ∀ r : ℝ, halfDisk r = {z : ℂ | 0 < z.im} ∩ ball 0 r := fun r => rfl
  have hM0 : 0 ≤ M := by
    have h : ((ρ / 2 : ℝ) : ℂ) * I ∈ halfDisk ρ := by
      refine ⟨show 0 < (((ρ / 2 : ℝ) : ℂ) * I).im by simpa using hρ, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact (abs_nonneg _).trans (hM 0 _ h)
  refine ⟨fun w hw => ?_, fun x hx => ?_⟩
  · have hUo : IsOpen (halfDisk ρ) := by
      rw [hH]
      exact (isOpen_lt continuous_const continuous_im).inter isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo w hw
    set r : ℝ := δ / 4 with hr
    have hr0 : 0 < r := by positivity
    have h4 : ball w (4 * r) ⊆ halfDisk ρ := by
      rw [show 4 * r = δ by rw [hr]; ring]
      exact hball
    have h3 : closedBall w (3 * r) ⊆ halfDisk ρ :=
      (closedBall_subset_ball (by linarith)).trans h4
    obtain ⟨f, hf, hfh⟩ := IGBlueprint.Lib.N29_7.Mean.harmonic_uniform_limit w hr0 D
      (fun n z hz => hD n z (h4 hz)) (C := M ^ 2 * (volume (closedBall w (3 * r))).toReal)
      (fun n => by
        have hfin : volume (closedBall w (3 * r)) ≠ ⊤ :=
          (isCompact_closedBall _ _).measure_lt_top.ne
        calc ∫⁻ z in closedBall w (3 * r), ENNReal.ofReal (D n z ^ 2)
            ≤ ∫⁻ _ in closedBall w (3 * r), ENNReal.ofReal (M ^ 2) := by
              refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
              exact sq_le_sq' (abs_le.1 (hM n z (h3 hz))).1 (abs_le.1 (hM n z (h3 hz))).2
          _ = ENNReal.ofReal (M ^ 2 * (volume (closedBall w (3 * r))).toReal) := by
              rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hfin])
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => ⟨D₀ z, hlim z (h3 hz)⟩)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (hfh w (mem_ball_self hr0))
    filter_upwards [ball_mem_nhds w hr0] with z hz
    exact tendsto_nhds_unique (hf.tendsto_at (ball_subset_closedBall hz))
      (hlim z (h4 (ball_subset_ball (by linarith) hz)))
  · have hxr : |x| < ρ := abs_lt.2 hx
    obtain ⟨r, hr1, hr2⟩ := exists_between hxr
    have hr0 : 0 < r := (abs_nonneg x).trans_lt hr1
    have hb : ∀ w ∈ halfDisk r, |D₀ w| ≤ M * arcMeas r w := by
      intro w hw
      have hwρ : w ∈ halfDisk ρ := ⟨hw.1, ball_subset_ball hr2.le hw.2⟩
      refine le_of_tendsto' (hlim w hwρ).abs fun n => abs_le.2 ⟨?_, ?_⟩
      · have h := abs_le_arcMeas hr0 hr2 (D := fun z => -D n z) (M := M)
          (fun z hz => (hD n z hz).neg)
          (fun t ht => by simpa using (h0 n t ht).neg)
          (fun z hz => (neg_le_abs _).trans (hM n z hz)) hM0 w hw
        linarith
      · exact abs_le_arcMeas hr0 hr2 (hD n) (h0 n) (fun z hz => (le_abs_self _).trans (hM n z hz))
          hM0 w hw
    have hne : (r : ℂ) - x ≠ 0 := by
      rw [← ofReal_sub, ne_eq, ofReal_eq_zero, sub_eq_zero]
      exact fun h => absurd ((le_abs_self x).trans_lt hr1) (h ▸ lt_irrefl _)
    have hx2 := abs_lt.1 hr1
    have hpos : 0 < (r + x) / (r - x) := div_pos (by linarith [hx2.1]) (by linarith [hx2.2])
    have hval : ((r : ℂ) + x) / ((r : ℂ) - x) = (((r + x) / (r - x) : ℝ) : ℂ) := by
      push_cast
      ring
    have h0x : arcMeas r x = 0 := by
      rw [arcMeas, hval, log_im, arg_ofReal_of_nonneg hpos.le, mul_zero]
    have hc : ContinuousAt (arcMeas r) x := by
      have hcl : ContinuousAt (fun z : ℂ => Complex.log (((r : ℂ) + z) / ((r : ℂ) - z))) x :=
        ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          hne).clog
          (Or.inl (show 0 < (((r : ℂ) + x) / ((r : ℂ) - x)).re by rw [hval, ofReal_re]; exact hpos))
      exact continuousAt_const.mul (continuous_im.continuousAt.comp hcl)
    have hlim0 : Tendsto (fun w => M * arcMeas r w) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
      have h := (hc.tendsto.const_mul M).mono_left (nhdsWithin_le_nhds (s := IGBlueprint.H))
      rwa [h0x, mul_zero] at h
    refine squeeze_zero_norm' ?_ hlim0
    have hbx : ball (0 : ℂ) r ∈ 𝓝 (x : ℂ) :=
      isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff, norm_real, Real.norm_eq_abs])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hbx] with w hw hwb
    rw [Real.norm_eq_abs]
    exact hb w ⟨hw, hwb⟩

end IGBlueprint.PrintedP5
