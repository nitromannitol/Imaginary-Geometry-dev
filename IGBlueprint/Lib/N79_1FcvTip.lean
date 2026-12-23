import IGBlueprint.Lib.N76_10FinLift
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N24_2_Clock

/-!
# `ForeCoverStep` of 79.1: the tip of a radial path whose hulls are generated

`tip_dense`: the tip is inside the disc at a dense set of times. `tip_right`: the tip is right continuous. `flow_of`: so if the tip is given by a
continuous function at the times when it is inside, it is continuous. `cover_cont`: then the lifted tip is continuous, by the constancy of the lift
of 76.10.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N74_1Ray
open IGBlueprint.Lib.N76_10Fin (Flow Arg lg lg_props lg_eq wind wind_const cis_cl cis_ne norm_cis_one near chart zero_mem_hull out mem_cl)
open IGBlueprint.Lib.RadSew (shiftW continuous_shiftW)
open IGBlueprint.Lib.N23_1 (radialCoverLog radialCoverTip)

variable {W : Angle}

theorem tip_ne (hc : Continuous W) (hg : ∀ t, diskGenerated W t) (t : ℝ≥0) : radialTip W t ≠ 0 :=
  N76_10Fin.inv_ne_zero' hc (hg t) (cis_cl _) (cis_ne _)

/-- **The tip is inside at a dense set of times.** -/
theorem tip_dense (hc : Continuous W) (hg : ∀ t, diskGenerated W t) {a b : ℝ≥0} (hab : a < b) : ∃ u ∈ Ioo a b, radialTip W u ∈ D \ {0} := by
  by_contra hn
  push Not at hn
  have hn' : ∀ u ∈ Ioo a b, radialTip W u ∉ D := fun u hu h => hn u hu ⟨h, tip_ne hc hg u⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have key : D \ radialTip W '' Icc 0 c = D \ radialTip W '' Icc 0 d := by
    refine subset_antisymm (fun z hz => ⟨hz.1, ?_⟩) (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hcd.le)))
    rintro ⟨u, hu, rfl⟩
    rcases le_or_gt u c with h1 | h1
    · exact hz.2 ⟨u, ⟨hu.1, h1⟩, rfl⟩
    · exact hn' u ⟨hac.trans h1, hu.2.trans_lt hdb⟩ hz.1
  refine hcd.ne (N24_2.clock hc hc (hg _) (hg _) ?_).1
  rw [(hg c).2.2.2.2.2, (hg d).2.2.2.2.2, key]

/-- **The tip is right continuous.** -/
theorem tip_right (hc : Continuous W) (hg : ∀ t, diskGenerated W t) (s : ℝ≥0) : ContinuousWithinAt (radialTip W) (Ici s) s := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hl⟩ := Metric.continuousWithinAt_iff.1 ((hg s).1 _ (cis_cl (W s))) (ε / 2) (half_pos hε)
  set κ := min (1 / 160) (ρ / 42)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 160 := min_le_left _ _
  have hκ2 : κ ≤ ρ / 42 := min_le_right _ _
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 s, |W u - W s| < κ ∧ (u : ℝ) - s < κ ^ 2 := by
    have c1 : Tendsto (fun u : ℝ≥0 => |W u - W s|) (𝓝 s) (𝓝 |W s - W s|) := (hc.sub continuous_const).abs.tendsto s
    have c3 : Tendsto (fun u : ℝ≥0 => (u : ℝ) - s) (𝓝 s) (𝓝 ((s : ℝ) - s)) := (NNReal.continuous_coe.sub continuous_const).tendsto s
    simp only [sub_self, abs_zero] at c1 c3
    exact (c1.eventually (gt_mem_nhds hκ)).and (c3.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨s + 1, lt_add_one s⟩
  refine ⟨b - s, by have : (s : ℝ) < b := by exact_mod_cast hb
                    linarith, fun {u} hu hd => ?_⟩
  obtain ⟨c, rfl⟩ := exists_add_of_le (show s ≤ u from hu)
  have hcb : s + c < b := by
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg c.coe_nonneg] at hd
    have : (s : ℝ) + c < b := by linarith
    exact_mod_cast this
  have hmem : ∀ r ≤ c, s + r ∈ Ico s b := fun r hr => ⟨le_self_add, (add_le_add_right hr s).trans_lt hcb⟩
  obtain ⟨h1, h3⟩ := hsub (hmem c le_rfl)
  rw [NNReal.coe_add, add_sub_cancel_left] at h3
  have hn := near hc (s := s) (c := c) hκ (by linarith) h3.le fun r hr => (hsub (hmem r hr)).1.le
  -- the point of the closed disc
  set ζ := cis (W (s + c)) with hζ
  obtain ⟨z, hz, hzl⟩ := mem_closure_iff_seq_limit.1 (cis_cl (W (s + c)))
  set g := radialInv (shiftW W s) c
  have hgD : ∀ z ∈ D, g z ∈ D := fun z hz => RadSew.radialInv_mem_D (continuous_shiftW hc s) hz
  have hval : Tendsto (fun n => radialInv W (s + c) (z n)) atTop (𝓝 (radialTip W (s + c))) :=
    ((hg (s + c)).1 _ (cis_cl _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hzl, Eventually.of_forall fun n => subset_closure (hz n)⟩)
  have hfin : dist (radialTip W (s + c)) (radialTip W s) ≤ ε / 2 := by
    refine le_of_tendsto (hval.dist tendsto_const_nhds) ?_
    filter_upwards [hzl.eventually (ball_mem_nhds _ hκ)] with n hn1
    rw [RadSew.radialInv_add hc (hz n)]
    refine (hl (subset_closure (hgD _ (hz n))) ?_).le
    have h5 := dist_triangle4 (g (z n)) (z n) ζ (cis (W s))
    have h6 : dist (g (z n)) (z n) ≤ 20 * κ := by rw [dist_eq_norm]; exact hn _ (hz n)
    have h7 : dist ζ (cis (W s)) ≤ κ := by rw [dist_eq_norm]; exact (norm_cis_sub_cis_le _ _).trans h1.le
    have h8 : dist (z n) ζ < κ := hn1
    linarith
  linarith

/-- **A tip which is a continuous function at the times inside is continuous.** -/
theorem flow_of (hc : Continuous W) (hg : ∀ t, diskGenerated W t) {g : ℝ≥0 → ℂ} (hgc : ContinuousOn g (Ioi 0))
    (h : ∀ t, 0 < t → radialTip W t ∈ D \ {0} → radialTip W t = g t) : Flow W ∧ ∀ t, 0 < t → radialTip W t = g t := by
  have h1 : ∀ t, 0 < t → radialTip W t = g t := fun t ht => by
    by_contra hne
    have a1 : Tendsto (radialTip W) (𝓝[≥] t) (𝓝 (radialTip W t)) := tip_right hc hg t
    have a2 : Tendsto g (𝓝[≥] t) (𝓝 (g t)) := (hgc.continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
    have a3 : ∀ᶠ u in 𝓝[≥] t, radialTip W u ≠ g u := ((a1.sub a2).eventually_ne (sub_ne_zero.2 hne)).mono fun u h h' => h (sub_eq_zero.2 h')
    obtain ⟨b, hb, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 a3
    obtain ⟨u, hu, hD⟩ := tip_dense hc hg hb
    exact hs ⟨hu.1.le, hu.2⟩ (h u (ht.trans hu.1) hD)
  refine ⟨⟨hc, hg, continuous_iff_continuousAt.2 fun t => ?_⟩, h1⟩
  rcases eq_or_ne t 0 with rfl | ht
  · have := tip_right hc hg 0
    rwa [show Ici (0 : ℝ≥0) = univ from Ici_bot, continuousWithinAt_univ] at this
  · have ht := pos_iff_ne_zero.2 ht
    exact (hgc.continuousAt (Ioi_mem_nhds ht)).congr (by filter_upwards [Ioi_mem_nhds ht] with s hs using (h1 s hs).symm)

/-- The two boundary logarithms. -/
theorem lg_cover (hc : Continuous W) (hg : ∀ t, diskGenerated W t) (t : ℝ≥0) {z : ℂ} (hz : z ∈ closure D) (h0 : z ≠ 0) :
    lg W t z = -((t : ℝ) : ℂ) - radialCoverLog W t z := by
  obtain ⟨a1, a2, a3⟩ := N23_1.radialCoverLog_spec hc (hg t)
  obtain ⟨b1, b2, b3⟩ := logAt_diskB (chart hc (hg t)) (zero_mem_hull W t)
  have hin : EqOn (logAt D (diskB t (out W t)) 0 0) (fun z => -((t : ℝ) : ℂ) - radialCoverLog W t z) D := by
    apply eq_of_exp_eq_on_D b1.continuousOn (continuousOn_const.sub (a1.mono subset_closure))
    · intro z hz
      show _ = Complex.exp (-((t : ℝ) : ℂ) - radialCoverLog W t z)
      rw [Complex.exp_sub, a3 z (subset_closure hz)]
      by_cases h : z = 0
      · subst h
        rw [b3 _ hz, if_pos rfl, (radialInv_hasDerivAt_zero (RadSew.contW hc t)).deriv, div_self (Complex.exp_ne_zero _)]
        simp [diskB]
      · rw [if_neg h, ← lg_eq hc (hg t) hz h, (lg_props hc (hg t) (subset_closure hz) h).2.1, Complex.ofReal_exp]
        have := N76_10Fin.inv_ne_zero' hc (hg t) (subset_closure hz) h
        push_cast
        field_simp
    · show _ = -((t : ℝ) : ℂ) - radialCoverLog W t 0
      rw [b2, a2]; ring
  have hN : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  refine tendsto_nhds_unique (lg_props hc (hg t) hz h0).2.2 ?_
  refine ((tendsto_const_nhds.sub ((a1 z hz).tendsto.mono_left (nhdsWithin_mono _ subset_closure)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (hin hy).symm

/-- **The lifted tip is continuous.** -/
theorem cover_cont (hF : Flow W) : Continuous (radialCoverTip W) := by
  have hne := tip_ne hF.cont hF.gen
  obtain ⟨L, hL, hLe⟩ := N23_1.exists_logLift (f := fun x : ℝ => radialTip W x.toNNReal) (hF.tip.comp continuous_real_toNNReal) fun _ => hne _
  have hLe' : ∀ t : ℝ≥0, Complex.exp (L t) = radialTip W t := fun t => by rw [hLe, Real.toNNReal_coe]
  have hA : Arg W fun t => (L t).im := ⟨Complex.continuous_im.comp (hL.comp NNReal.continuous_coe), fun t => ⟨hne t, by
    have hn : ((‖radialTip W t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hne t)
    rw [eq_div_iff hn, ← hLe' t, Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]⟩⟩
  have key : ∀ t : ℝ≥0, radialCoverTip W t = -Complex.I * L t - ((wind W (fun t => (L t).im) 0 : ℝ) : ℂ) := fun t => by
    have h1 : radialCoverTip W t = W t - Complex.I * radialCoverLog W t (cis (W t)) := by
      show (W t : ℂ) - Complex.I * radialCoverLog W t (Complex.exp (Complex.I * W t)) = _
      rw [mul_comm Complex.I (W t : ℂ)]; rfl
    have h2 := wind_const hF hA t
    rw [← h2, wind, lg_cover hF.cont hF.gen t (cis_cl _) (cis_ne _)]
    have h3 := N23_1.radialCoverTip_exp hF.cont (hF.gen t)
    rw [← hLe' t] at h3
    have h4 := congrArg norm h3
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h4
    refine Complex.ext ?_ ?_
    · rw [h1]; simp; ring
    · have : (radialCoverTip W t).im = -(L t).re := by
        have h5 : (Complex.I * radialCoverTip W t).re = -(radialCoverTip W t).im := by simp
        linarith
      rw [this]; simp
  rw [show radialCoverTip W = _ from funext key]
  exact (continuous_const.mul (hL.comp NNReal.continuous_coe)).sub continuous_const

end IGBlueprint.Lib.N79_1Fcv
