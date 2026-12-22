import IGBlueprint.Lib.N24_1FinGreen

/-!
# Node 24.1: the Green potential of the cutoff source, conclusion

`PoleHyp.greenPot_eq`: the Green potential of the density of `F` in the complement of the hull is
`F + poleInt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

variable {W : ℝ → ℝ} {t : ℝ} {η : ℝ → ℂ} {z₀ : ℂ} {α b : ℝ} {F : CMCut} {N : Set ℂ} {Cv R m : ℝ}

/-- The Green potential vanishes at the boundary in the chart near the image of a point of `N`. -/
theorem tendsto_greenPot_chart (hW : Continuous W) (hW0 : W 0 = 0) {v : ℂ → ℝ}
    (hv : IsSrc W v t Cv R m) (hNo : IsOpen N) (hvN : ∀ z, v z ≠ 0 → z ∉ N) {s : ℝ}
    (hs : s ∈ Icc 0 t) {G : ℂ → ℂ} (hFeq : EqOn G (fwdMapInv W s) H) (hFc : ContinuousOn G Hbar)
    {x₀ : ℝ} (hF0 : G x₀ ∈ N) :
    Tendsto (fun ξ => greenPot W v s (G ξ)) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
  have hs0 := hs.1
  have hx₀ : (x₀ : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
  have hev : ∀ᶠ ξ in 𝓝[Hbar] (x₀ : ℂ), G ξ ∈ N := (hFc _ hx₀).tendsto (hNo.mem_nhds hF0)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set d := ε / 2 with hd
  have hd0 : 0 < d := by positivity
  have hfar : ∀ ξ : ℂ, dist ξ (x₀ : ℂ) < d → ∀ z, v z ≠ 0 → d ≤ ‖ξ - fwdMap W s z‖ := by
    intro ξ hξ z hz
    by_contra hlt
    rw [not_le] at hlt
    have hzs : z ∈ H \ fwdHull W s := Ito.mem_diff_fwdHull_of_le (hv.alive z hz) hs.2
    have hfz : fwdMap W s z ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs0 hzs
    have hdist : dist (fwdMap W s z) x₀ < ε := by
      calc dist (fwdMap W s z) x₀ ≤ dist (fwdMap W s z) ξ + dist ξ x₀ := dist_triangle _ _ _
        _ < d + d := by rw [dist_eq_norm, norm_sub_rev]; exact add_lt_add hlt hξ
        _ = ε := by rw [hd]; ring
    have hN : G (fwdMap W s z) ∈ N :=
      hεN ⟨Metric.mem_ball.2 hdist, show (0 : ℝ) ≤ (fwdMap W s z).im from le_of_lt hfz⟩
    rw [hFeq hfz, QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs0 hzs] at hN
    exact hvN z hz hN
  set C := 2 * R * Cv * (volume (closedBall (0 : ℂ) R)).toReal / d ^ 2 with hC
  have hb : ∀ᶠ ξ in 𝓝[H] (x₀ : ℂ), ‖greenPot W v s (G ξ)‖ ≤ C * ξ.im := by
    have hnear : ∀ᶠ ξ : ℂ in 𝓝[H] (x₀ : ℂ), dist ξ (x₀ : ℂ) < d :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hd0)
    filter_upwards [hnear, self_mem_nhdsWithin] with ξ hξd hξH
    have hξH' : 0 < ξ.im := hξH
    rw [greenPot, hFeq hξH, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs0 hξH]
    have hball : Integrable fun z : ℂ => (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ)) z :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ =>
      norm_nonneg _) (hball.const_mul (2 * ξ.im * R / d ^ 2 * Cv)) (ae_of_all _ fun z => ?_)).trans
      (le_of_eq ?_))
    · simp only [Real.norm_eq_abs]
      by_cases hz : v z = 0
      · rw [hz, mul_zero, abs_zero]
        by_cases hzb : z ∈ closedBall (0 : ℂ) R
        · have hR0 : 0 ≤ R := (norm_nonneg z).trans (by rwa [mem_closedBall, dist_zero_right] at hzb)
          rw [Set.indicator_of_mem hzb, mul_one]
          have := hv.Cv_nonneg
          positivity
        · rw [Set.indicator_of_notMem hzb, mul_zero]
      · have hzs : z ∈ H \ fwdHull W s := Ito.mem_diff_fwdHull_of_le (hv.alive z hz) hs.2
        have hfz : 0 < (fwdMap W s z).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs0 hzs
        have hzR := hv.norm_le z hz
        have hfar' := hfar ξ hξd z hz
        have hne : ξ ≠ fwdMap W s z := fun h => by rw [h, sub_self, norm_zero] at hfar'; linarith
        have hg0 : 0 ≤ greenH ξ (fwdMap W s z) := QuantumZipper.greenH_nonneg
          (show ξ ∈ Hbar from hξH'.le) (show fwdMap W s z ∈ Hbar from hfz.le) hne
        have hgle := greenH_le_of_mem_H hξH' hfz hne
        have himz : (fwdMap W s z).im ≤ R := (im_fwdMap_le_im hW hW0 hs0 hzs).trans
          ((le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hzR))
        have hsq : d ^ 2 ≤ ‖ξ - fwdMap W s z‖ ^ 2 := pow_le_pow_left₀ hd0.le hfar' 2
        have hg' : greenH ξ (fwdMap W s z) ≤ 2 * ξ.im * R / d ^ 2 := by
          refine hgle.trans ?_
          have hn0 : 0 < ‖ξ - fwdMap W s z‖ ^ 2 := by
            have : 0 < ‖ξ - fwdMap W s z‖ := hd0.trans_le hfar'
            positivity
          rw [div_le_div_iff₀ hn0 (by positivity)]
          have h1 : 2 * ξ.im * (fwdMap W s z).im ≤ 2 * ξ.im * R :=
            mul_le_mul_of_nonneg_left himz (by positivity)
          have h2 : 0 ≤ 2 * ξ.im * (fwdMap W s z).im := by positivity
          nlinarith
        rw [Set.indicator_of_mem (by rwa [mem_closedBall, dist_zero_right]), mul_one, abs_mul,
          abs_of_nonneg hg0]
        exact mul_le_mul hg' (hv.bound z) (abs_nonneg _) (by
          have := (norm_nonneg z).trans hzR; positivity)
    · rw [integral_const_mul, integral_indicator measurableSet_closedBall, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, hC]
      ring
  refine squeeze_zero_norm' hb ?_
  have hc : Continuous fun ξ : ℂ => C * ξ.im := continuous_const.mul Complex.continuous_im
  have := hc.tendsto (x₀ : ℂ)
  simp only [Complex.ofReal_im, mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The kernel is small far away. -/
theorem abs_integral_kernel_le' {s : ℝ} (hs : 0 ≤ s) {y : ℂ} {e : ℝ → ℝ} {Ce : ℝ}
    (hCe : ∀ u ∈ Icc 0 s, |e u| ≤ Ce) (hfar : ∀ u ∈ Icc 0 s, 1 ≤ ‖fwdMap W u y‖) :
    |∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * e u| ≤ 2 * Ce * s := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
    (f := fun u => (2 / fwdMap W u y).im * e u) (C := 2 * Ce) fun u hu => by
      rw [uIoc_of_le hs] at hu
      have hu' : u ∈ Icc 0 s := ⟨hu.1.le, hu.2⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ?_ (hCe u hu') (abs_nonneg _) (by norm_num)
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_div]
      simp only [Complex.norm_ofNat]
      exact (div_le_iff₀ (zero_lt_one.trans_le (hfar u hu'))).2 (by linarith [hfar u hu'])
  rwa [sub_zero, abs_of_nonneg hs, Real.norm_eq_abs] at h

/-- Far from the driver the flow stays far from the driver. -/
theorem exists_far_bound (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) :
    ∃ L, ∀ y ∈ H \ fwdHull W s, L ≤ y.im → ∀ u ∈ Icc 0 s, 1 ≤ ‖fwdMap W u y‖ := by
  refine ⟨2 * s + 1, fun y hy hL u hu => ?_⟩
  -- as long as the height is at least one, it decreases with speed at most two
  have hanti : ∀ r ∈ Icc 0 s, 0 < (fwdMap W r y).im := fun r hr =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW hr.1 (Ito.mem_diff_fwdHull_of_le hy hr.2)
  have hsq : ∀ r ∈ Icc 0 s, HasDerivWithinAt (fun r => (unc W r y).im) (2 / fwdMap W r y).im
      (Icc 0 s) r := fun r hr =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt r (hasDerivWithinAt_unc hW hs hy hr)).congr_deriv
      (by simp)
  have himu : ∀ r, (unc W r y).im = (fwdMap W r y).im := fun r => by simp [unc]
  -- the square of the height
  have hd : ∀ r ∈ Icc 0 s, HasDerivWithinAt (fun r => (unc W r y).im ^ 2 + 4 * r)
      (2 * (unc W r y).im * (2 / fwdMap W r y).im + 4) (Icc 0 s) r := fun r hr => by
    have h := ((hsq r hr).pow 2).add ((hasDerivWithinAt_id r _).const_mul (4 : ℝ))
    refine h.congr_deriv ?_
    simp
  have hmono : MonotoneOn (fun r => (unc W r y).im ^ 2 + 4 * r) (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr
      exact ((hd r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr' : r ∈ Icc 0 s := ⟨hr.1.le, hr.2.le⟩
      rw [((hd r hr').hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv, himu, Complex.div_im]
      simp only [Complex.im_ofNat, zero_mul, zero_div, Complex.re_ofNat, zero_sub]
      have hp := hanti r hr'
      have hn : (fwdMap W r y).im ^ 2 ≤ Complex.normSq (fwdMap W r y) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (fwdMap W r y).re]
      have hns : 0 < Complex.normSq (fwdMap W r y) := by nlinarith
      have : (fwdMap W r y).im * (2 * (fwdMap W r y).im / Complex.normSq (fwdMap W r y)) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hns]; nlinarith
      nlinarith
  have h := hmono ⟨le_rfl, hs⟩ hu hu.1
  simp only [mul_zero, add_zero] at h
  rw [unc_zero hW hs hy, himu] at h
  have hp := hanti u hu
  have h1 : 1 ≤ (fwdMap W u y).im ^ 2 := by nlinarith [hu.2, hu.1]
  have h2 : 1 ≤ (fwdMap W u y).im := by nlinarith
  exact h2.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

theorem PoleHyp.greenPot_eq (hI : PoleHyp W t η z₀ α b F N) {s : ℝ} (hs : s ∈ Ioc 0 t) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) :
    greenPot W (dens F) s y = F.f y + poleInt W z₀ α b s y := by
  suffices h : gapFun W z₀ α b F s y = 0 by
    rw [gapFun] at h
    linarith
  have hW := hI.cont
  have hW0 := hI.zero
  have hs0 : 0 ≤ s := hs.1.le
  have hsI : s ∈ Icc 0 t := ⟨hs0, hs.2⟩
  have ht : 0 ≤ t := hs0.trans hs.2
  obtain ⟨Cv, R, m, hv, hvN⟩ := exists_src hI.open_N hI.zero_N hI.dens_N hW hW0 hI.t_pos hI.hull_N
  have hzs : z₀ ∈ H \ fwdHull W s := Ito.mem_diff_fwdHull_of_le hI.pole hs.2
  obtain ⟨G, hFeq, hFc, hFR⟩ := exists_extension_of_trace hW hW0 hs0
    (hI.trace_cont.mono (Icc_subset_Icc le_rfl hs.2)) (hI.fill s hs)
  set e := gapSpeed W z₀ α b F with he
  have hec : ContinuousOn e (Icc 0 s) :=
    (continuousOn_gapSpeed hW ht hv hI.pole).mono (Icc_subset_Icc le_rfl hs.2)
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hFΩ : ∀ ξ ∈ H, fwdMapInv W s ξ ∈ H \ fwdHull W s := fun ξ hξ =>
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs0 hξ
  set Rt : ℂ → ℝ := fun ξ => (flowInt W e s (fwdMapInv W s ξ)).im with hRt
  have hRtF : ∀ ξ ∈ H, Rt ξ = gapFun W z₀ α b F s (G ξ) := fun ξ hξ => by
    rw [hFeq hξ]
    show (flowInt W e s (fwdMapInv W s ξ)).im = _
    rw [im_flowInt hW hs0 hec (hFΩ ξ hξ), gapFun_eq_integral hW hv hI.pole hsI (hFΩ ξ hξ)]
  have hharm : InnerProductSpace.HarmonicOnNhd Rt H := by
    intro ξ hξ
    have hd : DifferentiableOn ℂ (fun ξ => flowInt W e s (fwdMapInv W s ξ)) H :=
      (differentiableOn_flowInt hW hs0 hec).comp
        (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hs0) fun ξ hξ => hFΩ ξ hξ
    exact (hd.analyticAt (hHo.mem_nhds hξ)).harmonicAt_im
  have hbdd : Bornology.IsBounded (Rt '' H) := by
    obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn hec
    have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0 ⟨le_rfl, hs0⟩)
    obtain ⟨L, hL⟩ := exists_far_bound hW hs0
    refine isBounded_iff_forall_norm_le.2 ⟨max (Ce * L) (2 * Ce * s), ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [Real.norm_eq_abs, hRtF ξ hξ, hFeq hξ, gapFun_eq_integral hW hv hI.pole hsI (hFΩ ξ hξ)]
    rcases le_total (fwdMapInv W s ξ).im L with h | h
    · exact ((abs_integral_kernel_le hW hs0 (hFΩ ξ hξ) hCe).trans
        (mul_le_mul_of_nonneg_left h hCe0)).trans (le_max_left _ _)
    · exact (abs_integral_kernel_le' hs0 hCe (hL _ (hFΩ ξ hξ) h)).trans
        (le_max_right _ _)
  have hlim : ∀ x : ℝ, x ∉ (∅ : Finset ℝ) → Tendsto (fun ξ => Rt ξ - (fun _ => (0 : ℝ)) ξ)
      (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x _
    simp only [sub_zero]
    have hxH : (x : ℂ) ∈ Hbar := mem_Hbar_of_im_eq_zero (by simp)
    have hFt : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (G x)) :=
      ((hFc _ hxH).mono QuantumZipper.H_subset_Hbar).tendsto
    have hcongr : (fun ξ => gapFun W z₀ α b F s (G ξ)) =ᶠ[𝓝[H] (x : ℂ)] Rt := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ using (hRtF ξ hξ).symm
    refine Tendsto.congr' hcongr ?_
    have hFH : G x ∈ Hbar := by
      have hne : (𝓝[H] (x : ℂ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        show (x : ℂ) ∈ closure QuantumZipper.H
        rw [closure_H]; exact hxH
      refine (isClosed_le continuous_const Complex.continuous_im).mem_of_tendsto hFt ?_
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      rw [hFeq hξ]; exact (hFΩ ξ hξ).1.le
    rcases (show (0 : ℝ) ≤ (G x).im from hFH).lt_or_eq with hpos | hzero
    · -- the image lies in the hull
      have hK : G x ∈ fwdHull W s := by
        by_contra hK; exact hFR x (by simp) ⟨hpos, hK⟩
      have hFN : G x ∈ N := hI.hull_N ((fwdHull_mono' hs.2).trans subset_closure hK)
      have hG := tendsto_greenPot_chart hW hW0 hv hI.open_N hvN hsI hFeq hFc hFN
      have ha : (unc W s z₀).im ≠ 0 := (pole_im_pos hW hs0 hzs).ne'
      have hP : Tendsto (fun ξ : ℂ => poleFun α b (unc W s z₀) (ξ + W s)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
        have h1 := continuousAt_poleFun α b ha (x + W s)
        have h2 : Tendsto (fun ξ : ℂ => ξ + W s) (𝓝 (x : ℂ)) (𝓝 ((x + W s : ℝ) : ℂ)) := by
          have : Continuous fun ξ : ℂ => ξ + W s := by fun_prop
          simpa using this.tendsto (x : ℂ)
        have h3 := h1.tendsto.comp h2
        rw [poleFun_real α b ha] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      have hevN : ∀ᶠ ξ in 𝓝[H] (x : ℂ), G ξ ∈ N := hFt (hI.open_N.mem_nhds hFN)
      have heq : (fun ξ => greenPot W (dens F) s (G ξ) - poleFun α b (unc W s z₀) (ξ + W s))
          =ᶠ[𝓝[H] (x : ℂ)] fun ξ => gapFun W z₀ α b F s (G ξ) := by
        filter_upwards [hevN, self_mem_nhdsWithin] with ξ hξN hξ
        have hFξ : G ξ ∈ H \ fwdHull W s := by rw [hFeq hξ]; exact hFΩ ξ hξ
        have h1 := poleInt_eq (α := α) (b := b) hW hs0 hzs hFξ
          (hI.small s hsI _ hξN hFξ)
        have h2 : unc W s (G ξ) = ξ + W s := by
          rw [unc, hFeq hξ, QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs0 hξ]
        rw [gapFun, h1, h2, hI.f_eq (G ξ) hξN hFξ.1]
        ring
      have := hG.sub hP
      rw [sub_zero] at this
      exact this.congr' heq
    · have hFx : G x = ((G x).re : ℂ) := Complex.ext (by simp) (by simp [hzero.symm])
      have hFt' : Tendsto G (𝓝[H] (x : ℂ)) (𝓝[H \ fwdHull W s] ((G x).re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by rw [← hFx]; exact hFt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ξ hξ
        rw [hFeq hξ]; exact hFΩ ξ hξ
      exact (tendsto_gapFun_of_alive hW hv hI.pole hsI _).comp hFt'
  have hzero : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (0 : ℝ)) H := fun w _ =>
    ⟨contDiffAt_const, Filter.Eventually.of_forall fun _ => by
      simp [InnerProductSpace.laplacian_const]⟩
  have hEq := eqOn_of_tendsto_sub_H ∅ hharm hzero hbdd
    (isBounded_iff_forall_norm_le.2 ⟨0, by rintro _ ⟨w, -, rfl⟩; simp⟩) hlim
  have hfy : fwdMap W s y ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs0 hy
  have h1 := hEq hfy
  rw [hRtF _ hfy, hFeq hfy, QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs0 hy] at h1
  exact h1

end IGBlueprint.Lib.N24_1Fin
