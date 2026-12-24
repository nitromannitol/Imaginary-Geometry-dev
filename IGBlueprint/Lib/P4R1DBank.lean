import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.N66_1FinLim
import IGBlueprint.Lib.N59_2FinTest
import IGBlueprint.Lib.N79_1RulRsdArg
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N62_8FinDetRdg
import IGBlueprint.Lib.N79_1RingUnique

/-!
# The mean in a side chart tends to the flow line height

`lim_of_bv_cap`: a harmonic function of logarithmic growth in a half disk which has, as a field, the
boundary value `b` tends to `b` at the real points. `lim_side_chart`: hence the harmonic function of
a mean which is banked in `V`, read through a side chart and corrected by the turn of the chart,
tends to the bank height at every point of the base.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin

/-- **A boundary value of a harmonic function of logarithmic growth in a half disk is a limit.** -/
theorem lim_of_bv_cap {D : ℂ → ℝ} {r0 : ℝ} (hD : Harmonic (halfDisk r0) D) {T : Fld (hCap r0)}
    (hT : ∀ φ : Test (hCap r0), T φ = ∫ z, D z * φ z) {x b : ℝ} (hx : x ∈ Ioo (-r0) r0)
    (hb : ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r)
    (h : boundaryValue T (Ioo (-r0) r0) b) : Tendsto D (𝓝[H] (x : ℂ)) (𝓝 b) := by
  obtain ⟨r, hr, hb⟩ := hb
  have hxr : |x| < r0 := abs_lt.2 hx
  set s := min r (r0 - |x|) with hsdef
  have hs : 0 < s := lt_min hr (sub_pos.2 hxr)
  have hsr : s ≤ r := min_le_left _ _
  have hsx : s ≤ r0 - |x| := min_le_right _ _
  set f : ℂ → ℝ := fun w => D (w + x) - b with hf
  have hmem : MapsTo (fun w : ℂ => w + x) (halfDisk s) (halfDisk r0) := fun w hw => by
    refine ⟨show 0 < (w + (x : ℂ)).im by simpa using (show 0 < w.im from hw.1),
      mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
    have h2 : ‖w‖ < s := mem_ball_zero_iff.1 hw.2
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hfh : Harmonic (halfDisk s) f := by
    have h1 : Harmonic (halfDisk s) fun w => D (w + x) :=
      fun w hw => N4_1.harmonicAt_comp (hD _ (hmem hw))
        ((differentiableOn_id.add_const _).analyticAt ((N26_2.isOpen_halfDisk s).mem_nhds hw))
    exact fun w hw => (h1 w hw).sub (InnerProductSpace.harmonicAt_const b)
  have hfb : chartBound f s := fun u hu => by
    obtain ⟨C, hC, h1⟩ := hb u ⟨hu.1, hu.2.trans_le hsr⟩
    refine ⟨C + |b|, by positivity, fun z hz => ?_⟩
    have h2 := h1 z hz
    have h3 : (0 : ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
    calc |f z| ≤ |D (z + x)| + |b| := abs_sub _ _
      _ ≤ (C + |b|) * (1 + max 0 (-Real.log z.im)) := by
        nlinarith [mul_nonneg (abs_nonneg b) h3]
  have hw : weakZero s f := fun ψ p1 p2 p3 => by
    obtain ⟨Φ, K, k1, k2, k3, k4, k5⟩ := N66_1Fin.exists_bank_test p1 p2 p3 x
    have hKJ : Complex.re '' K ⊆ Ioo (-r0) r0 := k3.trans (by
      rintro _ ⟨t, ht, rfl⟩
      have h1 := abs_lt.2 (show -s < t ∧ t < s from ht)
      refine abs_lt.1 ((abs_add_le t x).trans_lt ?_)
      linarith)
    have h1 := (h K k1 k2 hKJ (fun _ => Φ) (fun _ => k4) ⟨_, fun _ => le_rfl⟩)
    obtain ⟨b1, b2, b3, b4, b5⟩ := N26_6.bumpIn_spec
    obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ < s, ∀ t ∈ tsupport ψ, |t| ≤ ρ := by
      rcases (tsupport ψ).eq_empty_or_nonempty with e | hne
      · exact ⟨0, hs, by simp [e]⟩
      · obtain ⟨t0, ht0, hm⟩ := p2.isCompact.exists_isMaxOn hne continuous_abs.continuousOn
        exact ⟨|t0|, abs_lt.2 (p3 ht0), fun t ht => hm ht⟩
    have hev : ∀ᶠ n : ℕ in atTop, ρ + ((2 : ℝ) ^ n)⁻¹ < s := by
      have : Tendsto (fun n : ℕ => ρ + ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (ρ + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
      rw [add_zero] at this
      exact this.eventually_lt_const hρ
    refine h1.2.congr' ?_
    filter_upwards [hev, h1.1] with n hn hsub
    set d := (2 : ℝ) ^ n
    have hd : 0 < d := by positivity
    let g : ℂ → ℝ := fun z => ψ z.re * d * bumpIn (Ioo (1/2) 1) (d * z.im)
    have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      ((p1.comp Complex.reCLM.contDiff).mul contDiff_const).mul
        (b1.comp (contDiff_const.mul Complex.imCLM.contDiff))
    let L : Set ℂ := closedBall 0 (ρ + d⁻¹) ∩ {z : ℂ | (2 * d)⁻¹ ≤ z.im}
    have hL : IsCompact L :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hgL : tsupport g ⊆ L := closure_minimal (fun z hz => by
      have e1 : ψ z.re ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
      have e2 : bumpIn (Ioo (1/2) 1) (d * z.im) ≠ 0 := right_ne_zero_of_mul hz
      have e3 := b3 (subset_tsupport _ e2)
      have e4 := hρs _ (subset_tsupport _ e1)
      have e5 : (2 * d)⁻¹ ≤ z.im := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [e3.1]
      have e6 : z.im ≤ d⁻¹ := by
        rw [← one_div, le_div_iff₀ hd]; nlinarith [e3.2]
      refine ⟨mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans ?_), e5⟩
      rw [abs_of_nonneg (le_trans (by positivity) e5)]
      linarith) hL.isClosed
    have hLs : L ⊆ halfDisk s := fun z hz =>
      ⟨lt_of_lt_of_le (show (0:ℝ) < (2 * d)⁻¹ by positivity) hz.2,
        mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).trans_lt hn)⟩
    have hgU : tsupport g ⊆ (hCap s : Set ℂ) := by
      show _ ⊆ interior (halfDisk s)
      rw [(N26_2.isOpen_halfDisk s).interior_eq]
      exact hgL.trans hLs
    have hspec : ∀ z, (asTest (hCap s) g : ℂ → ℝ) z = g z :=
      Classical.epsilon_spec (p := fun φ : Test (hCap s) => ∀ z, φ z = g z)
        ⟨⟨g, hgs, hL.of_isClosed_subset (isClosed_tsupport _) hgL, hgU⟩, fun _ => rfl⟩
    have e2 : ∀ z, thinTest Φ n (z + x) = g z := fun z => by
      show d * Φ _ = _
      rw [k5]
      have q1 : ((((z + (x : ℂ)).re : ℝ) : ℂ) + ((d * (z + (x : ℂ)).im : ℝ) : ℂ) * Complex.I).re - x
          = z.re := by simp
      have q2 : ((((z + (x : ℂ)).re : ℝ) : ℂ) + ((d * (z + (x : ℂ)).im : ℝ) : ℂ) * Complex.I).im
          = d * z.im := by simp
      rw [q1, q2]
      simp only [g]
      ring
    have hspec' := N59_2Fin.asTest_thin hsub
    have hsup : tsupport (thinTest Φ n) ⊆ halfDisk r0 := by
      rwa [N62_8Fin.cap_pts] at hsub
    have hDc : ContinuousOn D (halfDisk r0) := fun z hz =>
      (hD z hz).1.continuousAt.continuousWithinAt
    have i1 : Integrable fun z => D z * thinTest Φ n z := by
      have hc : HasCompactSupport fun z => D z * thinTest Φ n z := N59_2Fin.thin_compact.mul_left
      have h1 : ContinuousOn (fun z => D z * thinTest Φ n z) (halfDisk r0) :=
        hDc.mul (N59_2Fin.thin_contDiff Φ n).continuous.continuousOn
      refine (integrableOn_iff_integrable_of_support_subset
        (s := tsupport (thinTest Φ n)) fun z hz =>
          subset_tsupport _ (right_ne_zero_of_mul hz)).1 ?_
      exact (h1.mono hsup).integrableOn_compact N59_2Fin.thin_compact
    have i2 : Integrable (thinTest Φ n) :=
      (N59_2Fin.thin_contDiff Φ n).continuous.integrable_of_hasCompactSupport
        N59_2Fin.thin_compact
    have e3 : ∫ z, thinTest Φ n z = ∫ z, Φ z := by
      simpa using N59_2Fin.integral_thin_mul Φ n (fun _ => 1)
    show T (asTest (hCap r0) (thinTest Φ n)) - b * ∫ z, Φ z
      = ∫ z, f z * (asTest (hCap s) g : ℂ → ℝ) z
    rw [hT, ← e3]
    have e4 : ∫ z, D z * (asTest (hCap r0) (thinTest Φ n) : ℂ → ℝ) z
        = ∫ z, D z * thinTest Φ n z := by simp_rw [hspec']
    rw [e4, ← integral_const_mul, ← integral_sub i1 (i2.const_mul b)]
    rw [← integral_add_right_eq_self (fun z => D z * thinTest Φ n z - b * thinTest Φ n z) (x : ℂ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show D (z + x) * thinTest Φ n (z + x) - b * thinTest Φ n (z + x) = _
    simp only [e2, hspec, hf, sub_mul]
  obtain ⟨v, v1, v2, v3⟩ := n26_6 f s hs hfh hfb hw
  have h0 : v 0 = 0 := by
    have := v3 0 (mem_ball_self hs)
    simp only [star_zero] at this
    linarith
  have hv : ContinuousAt v 0 :=
    v1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hs))
  have hl : Tendsto f (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    rw [Complex.ofReal_zero]
    have h2 := hv.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rw [h0] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hs)] with w h3 h4
      using v2 ⟨h3, h4⟩
  have h3 := N30_4Fin.tendsto_add_real x (-x)
  rw [show ((-x + x : ℝ) : ℂ) = ((0 : ℝ) : ℂ) by simp] at h3
  have h4 := (hl.comp h3).add_const b
  rw [zero_add] at h4
  refine h4.congr fun w => ?_
  simp [hf, add_assoc]

/-- A bound by the logarithm of the distance to the complement, through a half disk chart. -/
theorem chartBound_comp_of_logDist {V : Set ℂ} (hVH : V ⊆ H) {v : ℂ → ℝ}
    (hlog : ∃ C, ∀ z ∈ V,
      |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z Vᶜ)))
    {Φ : ℂ → ℂ} {r : ℝ} (hc : ContinuousOn Φ (base r)) (hd : DifferentiableOn ℂ Φ (halfDisk r))
    (hi : InjOn Φ (halfDisk r)) (hm : MapsTo Φ (halfDisk r) V) : chartBound (v ∘ Φ) r := by
  intro u hu
  obtain ⟨C, hC⟩ := hlog
  set u' := (u + r) / 2 with hu'
  have huu : u < u' := by rw [hu']; linarith [hu.2]
  have hur : u' < r := by rw [hu']; linarith [hu.2]
  have hsub : halfDisk u' ⊆ halfDisk r := N26_2.halfDisk_mono hur.le
  have hQ : IsCompact (closedBall (0 : ℂ) u' ∩ {z | 0 ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (f := Φ) (hc.mono fun z hz =>
    ⟨hz.2, (mem_closedBall_zero_iff.1 hz.1).trans_lt hur⟩)
  have hK : (Vᶜ : Set ℂ).Nonempty :=
    ⟨0, fun h => lt_irrefl (0 : ℝ) (show (0 : ℝ) < (0 : ℂ).im from hVH h)⟩
  have hL : logBound v (Φ '' halfDisk u') Vᶜ := by
    set A := 2 + Real.log (1 + max B 0) + Real.log 2 with hA
    have hB0 : (0 : ℝ) ≤ Real.log (1 + max B 0) :=
      Real.log_nonneg (by linarith [le_max_right B 0])
    have h2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
    refine ⟨(|C| + 1) * A, mul_pos (by positivity) (by linarith), ?_⟩
    rintro z ⟨⟨w, hw, rfl⟩, hzK⟩
    have hzV : Φ w ∈ V := not_not.1 hzK
    have hdpos : 0 < infDist (Φ w) Vᶜ := by
      refine (infDist_nonneg.lt_of_ne fun h => ?_)
      have hcl : (Φ w) ∈ closure (Vᶜ : Set ℂ) := (mem_closure_iff_infDist_zero hK).2 h.symm
      have hVo : IsOpen (Φ '' halfDisk r) :=
        N79_1Ring.isOpen_image_of_injOn (N26_2.isOpen_halfDisk r) hd hi (N26_2.isOpen_halfDisk r)
        subset_rfl
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hcl _ hVo ⟨w, hsub hw, rfl⟩
      exact hy2 (hm.image_subset hy1)
    set δ := infDist (Φ w) Vᶜ with hδ
    have hz : ‖Φ w‖ ≤ max B 0 := by
      refine (hB w ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hw.2).le, ?_⟩).trans
        (le_max_left _ _)
      exact le_of_lt (show 0 < w.im from hw.1)
    have h3 : Real.log (1 + ‖Φ w‖) ≤ Real.log (1 + max B 0) :=
      Real.log_le_log (by positivity) (by linarith)
    have h4 : Real.log (1 + 1 / δ) ≤ Real.log 2 + max 0 (-Real.log δ) := by
      rcases le_total 1 δ with h | h
      · have h5 : 1 + 1 / δ ≤ 2 := by
          have : 1 / δ ≤ 1 := (div_le_one hdpos).2 h
          linarith
        exact (Real.log_le_log (by positivity) h5).trans (le_add_of_nonneg_right (le_max_left _ _))
      · have h5 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hdpos, add_mul, one_mul, one_div_mul_cancel hdpos.ne']
          linarith
        refine (Real.log_le_log (by positivity) h5).trans ?_
        rw [Real.log_div two_ne_zero hdpos.ne', sub_eq_add_neg]
        exact add_le_add_right (le_max_right _ _) _ |>.trans le_rfl
    have h6 : (0 : ℝ) ≤ max 0 (-Real.log δ) := le_max_left _ _
    have h7 : (0 : ℝ) ≤ Real.log (1 + ‖Φ w‖) := Real.log_nonneg (by linarith [norm_nonneg (Φ w)])
    have h8 : (0 : ℝ) ≤ Real.log (1 + 1 / δ) := Real.log_nonneg (by
      have : 0 ≤ 1 / δ := by positivity
      linarith)
    calc |v (Φ w)| ≤ C * (1 + Real.log (1 + ‖Φ w‖) + Real.log (1 + 1 / δ)) := hC _ hzV
      _ ≤ (|C| + 1) * (1 + Real.log (1 + ‖Φ w‖) + Real.log (1 + 1 / δ)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by linarith)
      _ ≤ (|C| + 1) * (A * (1 + max 0 (-Real.log δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h9 : 0 ≤ (A - 1) * max 0 (-Real.log δ) := mul_nonneg (by linarith) h6
        linarith
      _ = (|C| + 1) * A * (1 + max 0 (-Real.log δ)) := by ring
  have h1 := N26_2.chartBound_of_logBound' (g := Φ) (r := u') hL (hd.mono hsub) (hi.mono hsub)
    fun z hz => ⟨⟨z, hz, rfl⟩, fun h => h (hm (hsub hz))⟩
  exact h1 u ⟨hu.1, huu⟩

/-- **The limit in a side chart.** `v` is the harmonic function of the mean `h` in `V`, of
logarithmic growth. In every side chart with its half disk in `V`, `v ∘ Φ - χ α` tends to the bank
height at every real point near the base point; the bank height does not depend on the two points
used to read it. -/
theorem lim_side_chart {k : ℝ} {h : HField} {c : Passage} {V : Set ℂ} (hVH : V ⊆ H)
    {v : ℂ → ℝ} (hv : Harmonic V v) (hrep : Represents h V v)
    (hlog : ∃ C, ∀ z ∈ V,
      |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z Vᶜ)))
    {σ : Side} {τ r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ}
    (sc : SideChart c σ τ r Φ L α ρ) (hΦ : MapsTo Φ (halfDisk r) V)
    (hbank : BankedIn k h c V τ) :
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y → ∀ x₀ ∈ Ioo (-r') r',
      Tendsto (fun w => v (Φ w) - chi k * α w) (𝓝[H] (x₀ : ℂ))
        (𝓝 (bankHeight k c σ L ρ x y)) := by
  obtain ⟨r', hr', hbv⟩ := hbank σ r Φ L α ρ sc hΦ
  refine ⟨r', hr', fun x hx y hy hxy x₀ hx₀ => ?_⟩
  have hb0 : halfDisk r ⊆ base r := fun z hz =>
    ⟨le_of_lt (show 0 < z.im from hz.1), mem_ball_zero_iff.1 hz.2⟩
  have hi : InjOn Φ (halfDisk r) := sc.inj.mono hb0
  have hsub : halfDisk r' ⊆ halfDisk r := N26_2.halfDisk_mono hr'.2
  -- the turn is a lift of the argument of the derivative
  have hτ : Lift (halfDisk r) Φ α := by
    have hpl : PairLift (halfDisk r) Φ L :=
      ⟨sc.pair.1.mono fun z hz => ⟨hb0 hz.1, hb0 hz.2.1, hz.2.2⟩,
        fun z hz w hw hne => sc.pair.2 z (hb0 hz) w (hb0 hw) hne⟩
    obtain ⟨a, ha, hat⟩ := N27_6Fin.diag_lift (N26_2.isOpen_halfDisk r) sc.diff hi hpl
    have e : EqOn α a (halfDisk r) := fun z hz => tendsto_nhds_unique (sc.diag z hz) (hat z hz)
    exact ⟨ha.1.congr e, fun z hz => by rw [e hz]; exact ha.2 z hz⟩
  have hm' : MapsTo Φ (halfDisk r') V := fun z hz => hΦ (hsub hz)
  have hD : Harmonic (halfDisk r') fun w => v (Φ w) - chi k * α w := by
    have h1 : Harmonic (halfDisk r') fun w => v (Φ w) :=
      fun w hw => N4_1.harmonicAt_comp (hv _ (hm' hw))
        ((sc.diff.mono hsub).analyticAt ((N26_2.isOpen_halfDisk r').mem_nhds hw))
    have h2 := N79_1Rul.Rsd.lift_harm sc.diff hτ
    exact fun w hw => (h1 w hw).sub ((h2 w (hsub hw)).const_smul (c := chi k))
  have hαc : ContinuousOn α (halfDisk r') := hτ.1.mono hsub
  have hvc : ContinuousOn (fun w => v (Φ w)) (halfDisk r') :=
    (show ContinuousOn v V from fun z hz => (hv z hz).1.continuousAt.continuousWithinAt).comp
      (sc.diff.continuousOn.mono hsub) hm'
  have hpts : points (hCap r') = halfDisk r' := N62_8Fin.cap_pts _
  -- the pulled back field is the harmonic function
  have hT : ∀ φ : Test (hCap r'), coordField (hCap r') Φ α (chi k) h φ
      = ∫ z, (v (Φ z) - chi k * α z) * φ z := by
    intro φ
    have hd' : DifferentiableOn ℂ Φ (points (hCap r')) := by rw [hpts]; exact sc.diff.mono hsub
    have hi' : InjOn Φ (points (hCap r')) := by rw [hpts]; exact hi.mono hsub
    have hmH : MapsTo Φ (points (hCap r')) (points hWin) := by
      rw [hpts]
      exact fun z hz => hVH (hm' hz)
    have hg : ContinuousOn (fun z => -chi k * α z) (points (hCap r')) := by
      rw [hpts]; exact hαc.const_smul (-chi k)
    obtain ⟨ψ, hψ, hψs⟩ := N21_2Fin.exists_push hd' hi' hmH φ
    have hφs : tsupport (φ : ℂ → ℝ) ⊆ halfDisk r' := hpts ▸ φ.tsupport_subset
    have hψV : tsupport (ψ : ℂ → ℝ) ⊆ V := hψs.trans fun _ ⟨w, hw, e⟩ => e ▸ hm' (hφs hw)
    show pullAdd (hCap r') Φ (fun z => -chi k * α z) h φ = _
    rw [hψ.apply hd' hi' hmH hg, hrep ψ hψV, hψ.integral hd' hi' hmH v]
    have hint : ∀ u : ℂ → ℝ, ContinuousOn u (halfDisk r') → Integrable fun z => u z * φ z := by
      intro u hu
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport (φ : ℂ → ℝ)) fun z hz =>
        subset_tsupport _ (right_ne_zero_of_mul hz)).1 ?_
      exact ((hu.mono hφs).mul φ.contDiff.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport
    rw [← integral_add (hint _ hvc) (hint (fun z => -chi k * α z) (hαc.const_smul (-chi k)))]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show v (Φ z) * φ z + -chi k * α z * φ z = (v (Φ z) - chi k * α z) * φ z
    ring
  -- logarithmic growth
  have hcb : chartBound (fun w => v (Φ w) - chi k * α w) r' := fun u hu => by
    obtain ⟨C₁, hC₁, h1⟩ := chartBound_comp_of_logDist hVH hlog sc.cont sc.diff hi hΦ u
      ⟨hu.1, hu.2.trans_le hr'.2⟩
    obtain ⟨C₂, hC₂, h2⟩ := N79_1Rul.Rsd.arg_half sc.diff hi hτ u ⟨hu.1, hu.2.trans_le hr'.2⟩
    refine ⟨C₁ + |chi k| * C₂, by positivity, fun z hz => ?_⟩
    calc |v (Φ z) - chi k * α z| ≤ |v (Φ z)| + |chi k| * |α z| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ C₁ * (1 + max 0 (-Real.log z.im)) + |chi k| * (C₂ * (1 + max 0 (-Real.log z.im))) :=
          add_le_add (h1 z hz) (mul_le_mul_of_nonneg_left (h2 z hz) (abs_nonneg _))
      _ = _ := by ring
  refine lim_of_bv_cap hD hT hx₀ ?_ (hbv x hx y hy hxy)
  have hx0 : |x₀| < r' := abs_lt.2 hx₀
  refine ⟨(r' - |x₀|) / 2, by linarith, fun u hu => ?_⟩
  obtain ⟨C, hC, h1⟩ := hcb (|x₀| + u) ⟨by linarith [abs_nonneg x₀, hu.1], by linarith [hu.2]⟩
  refine ⟨C, hC, fun z hz => ?_⟩
  have hz' : z + (x₀ : ℂ) ∈ halfDisk (|x₀| + u) := by
    refine ⟨show 0 < (z + (x₀ : ℂ)).im by simpa using (show 0 < z.im from hz.1),
      mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
    have h2 : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  simpa using h1 _ hz'

end IGBlueprint.Lib.P4R1D
