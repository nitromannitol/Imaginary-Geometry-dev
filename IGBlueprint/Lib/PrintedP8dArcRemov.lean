import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.PrintedP8dArcBdry

/-!
A harmonic function on the half disk which is bounded near a point of the diameter and tends to
zero at the neighbouring points of the diameter tends to zero at the point too.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib

/-- The argument of `(r + z) / (r - z)` for `z` in the upper half of the disk of radius `r`. -/
theorem quot_re_pos {r : ℝ} {z : ℂ} (hz : ‖z‖ < r) : 0 < ((r + z) / (r - z)).re := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hne : (r:ℂ) - z ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_real, Real.norm_eq_abs, abs_of_pos hr] at hz
    exact lt_irrefl _ hz
  have h1 : 0 < normSq ((r:ℂ) - z) := normSq_pos.2 hne
  have h2 : normSq z < r ^ 2 := by
    rw [normSq_eq_norm_sq]; exact pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
  rw [normSq_apply] at h2
  rw [div_re, ← add_div]
  refine div_pos ?_ h1
  simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im, zero_add, zero_sub]
  nlinarith [h2]

theorem quot_im_nonneg {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : 0 ≤ z.im) :
    0 ≤ ((r + z) / (r - z)).im := by
  have h1 : ((r + z) / (r - z)).im = 2 * r * z.im / normSq ((r:ℂ) - z) := by
    rw [div_im, ← sub_div]
    congr 1
    simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im, zero_add, zero_sub]
    ring
  rw [h1]
  exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.le) hz) (normSq_nonneg _)

theorem removable_one {h : ℂ → ℝ} (hh : HarmonicOnNhd h (halfDisk 1)) {x0 : ℝ}
    (hx : x0 ∈ Ioo (-1 : ℝ) 1) {M : ℝ}
    (hM : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), |h w| ≤ M)
    (h0 : ∀ᶠ y : ℝ in 𝓝[≠] x0, Tendsto h (𝓝[halfDisk 1] (y : ℂ)) (𝓝 0)) :
    Tendsto h (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have hx1 : |x0| < 1 := abs_lt.2 hx
  obtain ⟨δ1, hδ1, hsub1⟩ := Metric.mem_nhdsWithin_iff.1 hM
  obtain ⟨δ2, hδ2, hsub2⟩ := Metric.mem_nhdsWithin_iff.1 h0
  set r : ℝ := min (min δ1 (δ2 / 2)) ((1 - |x0|) / 2) with hrdef
  have hr : 0 < r := lt_min (lt_min hδ1 (half_pos hδ2)) (by linarith)
  have hr1 : r ≤ δ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r < δ2 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ2)
  have hr3 : r ≤ (1 - |x0|) / 2 := min_le_right _ _
  set O : Set ℂ := ball (x0:ℂ) r ∩ IGBlueprint.H with hO
  have hOsub : O ⊆ halfDisk 1 := by
    rintro w ⟨hw, hwH⟩
    refine ⟨hwH, ball_subset_ball' ?_ hw⟩
    rw [dist_zero_right, norm_real, Real.norm_eq_abs]
    linarith
  have hOo : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hOb : Bornology.IsBounded O := isBounded_ball.subset inter_subset_left
  have hb1 : ∀ w ∈ O, |h w| ≤ M := fun w hw =>
    hsub1 ⟨ball_subset_ball hr1 hw.1, hOsub hw⟩
  have hM0 : 0 ≤ M := by
    have : (x0:ℂ) + (r/2 : ℝ) * I ∈ O := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · show 0 < ((x0:ℂ) + (r/2 : ℝ) * I).im
        simpa using half_pos hr
    exact (abs_nonneg _).trans (hb1 _ this)
  set q : ℂ → ℂ := fun z => (r + (z - x0)) / (r - (z - x0)) with hq
  set v : ℂ → ℝ := fun z => 2 * M / π * (log (q z)).im with hv
  set B : ℂ → ℝ := fun z => Real.log r - Real.log ‖z - x0‖ with hB
  have hin : ∀ z ∈ O, ‖z - (x0:ℂ)‖ < r := fun z hz => by
    have := hz.1; rwa [mem_ball, dist_eq_norm] at this
  have hqs : ∀ z ∈ O, q z ∈ slitPlane := fun z hz => Or.inl (quot_re_pos (hin z hz))
  have hqa : ∀ z : ℂ, (r:ℂ) - (z - x0) ≠ 0 → AnalyticAt ℂ q z := fun z hz => by
    rw [hq]
    exact (analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) hz
  have hvh : HarmonicOnNhd v O := by
    intro z hz
    have hne : (r:ℂ) - (z - x0) ≠ 0 := by
      intro h'
      rw [sub_eq_zero] at h'
      have := hin z hz
      rw [← h', norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
      exact lt_irrefl _ this
    have h1 := ((hqa z hne).clog (hqs z hz)).harmonicAt_im
    exact h1.const_smul (c := 2 * M / π)
  have hBh : HarmonicOnNhd B O := by
    intro z hz
    have hne : z - (x0:ℂ) ≠ 0 := by
      intro h'
      have h1 : z = x0 := sub_eq_zero.1 h'
      have h2 : 0 < z.im := hz.2
      rw [h1, ofReal_im] at h2
      exact lt_irrefl _ h2
    have h1 := (analyticAt_id.sub (analyticAt_const (v := (x0:ℂ)))).harmonicAt_log_norm
      (z := z) (by simpa using hne)
    exact (harmonicAt_const _).sub h1
  have hv0 : ∀ z ∈ O, 0 ≤ v z := by
    intro z hz
    refine mul_nonneg (div_nonneg (by linarith) Real.pi_pos.le) ?_
    rw [log_im]
    exact arg_nonneg_iff.2 (quot_im_nonneg hr (by
      have : 0 < z.im := hz.2
      simpa using this.le))
  have hB0 : ∀ z ∈ O, 0 ≤ B z := by
    intro z hz
    have hne : 0 < ‖z - (x0:ℂ)‖ := by
      refine norm_pos_iff.2 fun h' => ?_
      have h2 : 0 < z.im := hz.2
      rw [sub_eq_zero.1 h', ofReal_im] at h2
      exact lt_irrefl _ h2
    have := Real.log_le_log hne (hin z hz).le
    rw [hB]; dsimp only; linarith
  have main : ∀ g : ℂ → ℝ, HarmonicOnNhd g O → (∀ z ∈ O, g z ≤ M) →
      (∀ y : ℝ, y ≠ x0 → |y - x0| ≤ r → Tendsto g (𝓝[halfDisk 1] (y : ℂ)) (𝓝 0)) →
      ∀ z ∈ O, g z ≤ v z := by
    intro g hg hgM hg0 z hz
    have key : ∀ ε : ℝ, 0 < ε → g z - v z - ε * B z ≤ 0 := by
      intro ε hε
      refine N11_1FinMax.harm_max (w := fun z => g z - v z - ε * B z) hOo hOb
        (fun a ha => ((hg a ha).sub (hvh a ha)).sub ((hBh a ha).const_smul (c := ε)))
        (fun p hp η hη => ?_) z hz
      have hpc : p ∈ closure O := frontier_subset_closure hp
      have hpO : p ∉ O := by
        rw [hOo.frontier_eq] at hp; exact hp.2
      have hpb : ‖p - (x0:ℂ)‖ ≤ r := by
        have := closure_ball_subset_closedBall (closure_mono inter_subset_left hpc)
        rwa [mem_closedBall, dist_eq_norm] at this
      have hpi : 0 ≤ p.im :=
        closure_minimal (show O ⊆ {w : ℂ | 0 ≤ w.im} from fun w hw => (show 0 < w.im from hw.2).le)
          (isClosed_le continuous_const continuous_im) hpc
      by_cases hp0 : p = x0
      · have h1 : Tendsto (fun z : ℂ => ‖z - x0‖) (𝓝[O] p) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 : Continuous fun z : ℂ => ‖z - (x0:ℂ)‖ := by fun_prop
            have h3 := h2.tendsto p
            rw [hp0, sub_self, norm_zero] at h3
            rw [hp0]; exact h3.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w hw
            refine norm_pos_iff.2 fun h' => ?_
            have h2 : 0 < w.im := hw.2
            rw [sub_eq_zero.1 h', ofReal_im] at h2
            exact lt_irrefl _ h2
        have h4 := Real.tendsto_log_nhdsGT_zero.comp h1
        have h5 := h4.eventually (eventually_le_atBot (Real.log r - M / ε))
        filter_upwards [h5, self_mem_nhdsWithin] with w hw hwO
        have h6 : M / ε ≤ B w := by
          simp only [Function.comp] at hw
          rw [hB]; dsimp only; linarith
        have h7 : M ≤ ε * B w := by
          rw [div_le_iff₀ hε] at h6; linarith
        have := hgM w hwO
        have := hv0 w hwO
        linarith
      · rcases hpi.lt_or_eq with hlt | heq
        · have hpr : ‖p - (x0:ℂ)‖ = r := by
            refine le_antisymm hpb (not_lt.1 fun h' => hpO ⟨?_, hlt⟩)
            rwa [mem_ball, dist_eq_norm]
          have hne : (r:ℂ) - (p - x0) ≠ 0 := by
            intro h'
            have h2 := congrArg Complex.im h'
            simp at h2
            linarith
          have hn : normSq (p - (x0:ℂ)) = r ^ 2 := by rw [normSq_eq_norm_sq, hpr]
          have hqre : (q p).re = 0 := by
            have h2 : (p.re - x0) * (p.re - x0) + p.im * p.im = r ^ 2 := by
              rw [normSq_apply] at hn; simpa using hn
            rw [hq]; dsimp only
            rw [div_re, ← add_div]
            refine div_eq_zero_iff.2 (Or.inl ?_)
            simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im, zero_add, zero_sub,
              sub_zero]
            linear_combination -h2
          have hqim : 0 < (q p).im := by
            have h1 : (q p).im = 2 * r * p.im / normSq ((r:ℂ) - (p - x0)) := by
              rw [hq]; dsimp only
              rw [div_im, ← sub_div]
              congr 1
              simp only [add_re, sub_re, add_im, sub_im, ofReal_re, ofReal_im, zero_add, zero_sub,
                sub_zero]
              ring
            rw [h1]
            exact div_pos (mul_pos (mul_pos two_pos hr) hlt) (normSq_pos.2 hne)
          have hqsl : q p ∈ slitPlane := Or.inr hqim.ne'
          have harg : (log (q p)).im = π / 2 := by
            rw [log_im]
            exact arg_eq_pi_div_two_iff.2 ⟨hqre, hqim⟩
          have hvp : v p = M := by
            rw [hv]; dsimp only; rw [harg]
            field_simp
          have hvc : ContinuousAt v p :=
            continuousAt_const.mul (continuous_im.continuousAt.comp
              ((hqa p hne).continuousAt.clog hqsl))
          have h1 : ∀ᶠ w in 𝓝[O] p, M - η < v w :=
            (hvc.eventually (Ioi_mem_nhds (by rw [hvp]; linarith))).filter_mono
              nhdsWithin_le_nhds
          filter_upwards [h1, self_mem_nhdsWithin] with w hw hwO
          have := hgM w hwO
          have := mul_nonneg hε.le (hB0 w hwO)
          linarith
        · have hpre : ((p.re : ℝ) : ℂ) = p := Complex.ext (by simp) (by simpa using heq)
          have hy0 : p.re ≠ x0 := fun h' => hp0 (by rw [← hpre, h'])
          have hyr : |p.re - x0| ≤ r := by
            have := hpb
            rwa [← hpre, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
          have h1 := hg0 p.re hy0 hyr
          rw [hpre] at h1
          have h2 := (h1.mono_left (nhdsWithin_mono p hOsub)).eventually (Iio_mem_nhds hη)
          filter_upwards [h2, self_mem_nhdsWithin] with w hw hwO
          have := hv0 w hwO
          have := mul_nonneg hε.le (hB0 w hwO)
          have hw' : g w < η := hw
          linarith
    by_contra hcon
    have hd : 0 < g z - v z := by linarith [not_le.1 hcon]
    have hBz := hB0 z hz
    have h1 := key ((g z - v z) / (B z + 1)) (div_pos hd (by linarith))
    have h2 : (g z - v z) / (B z + 1) * B z < g z - v z := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hzero : ∀ y : ℝ, y ≠ x0 → |y - x0| ≤ r → Tendsto h (𝓝[halfDisk 1] (y : ℂ)) (𝓝 0) := by
    intro y hy hyr
    refine hsub2 ⟨?_, hy⟩
    rw [mem_ball, Real.dist_eq]
    exact hyr.trans_lt hr2
  have h1 := main h (fun w hw => hh w (hOsub hw)) (fun w hw => (le_abs_self _).trans (hb1 w hw))
    hzero
  have h2 := main (fun w => -h w) (fun w hw => (hh w (hOsub hw)).neg)
    (fun w hw => (neg_le_abs _).trans (hb1 w hw))
    (fun y hy hyr => by simpa using (hzero y hy hyr).neg)
  have hvlim : Tendsto v (𝓝 (x0:ℂ)) (𝓝 0) := by
    have hne : (r:ℂ) - ((x0:ℂ) - x0) ≠ 0 := by
      rw [sub_self, sub_zero]; exact ofReal_ne_zero.2 hr.ne'
    have hq1 : q x0 = 1 := by
      rw [hq]; dsimp only
      rw [sub_self, sub_zero, add_zero, div_self (ofReal_ne_zero.2 hr.ne')]
    have hvc : ContinuousAt v x0 :=
      continuousAt_const.mul (continuous_im.continuousAt.comp
        ((hqa _ hne).continuousAt.clog (hq1 ▸ one_mem_slitPlane)))
    have h3 : v x0 = 0 := by rw [hv]; dsimp only; rw [hq1, log_one, zero_im, mul_zero]
    have := hvc.tendsto
    rwa [h3] at this
  have heq : 𝓝[O] (x0:ℂ) = 𝓝[halfDisk 1] (x0:ℂ) := by
    have h3 : halfDisk 1 ∩ ball (x0:ℂ) r = O :=
      Subset.antisymm (fun w hw => ⟨hw.2, hw.1.1⟩) fun w hw => ⟨hOsub hw, hw.1⟩
    rw [← h3]
    exact (nhdsWithin_restrict _ (mem_ball_self hr) isOpen_ball).symm
  rw [← heq]
  refine squeeze_zero_norm' ?_ (hvlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.norm_eq_abs, abs_le']
  exact ⟨h1 w hw, h2 w hw⟩

end IGBlueprint.PrintedIV.P8d
