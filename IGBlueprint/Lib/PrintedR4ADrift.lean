import IGBlueprint.Lib.PrintedR4A
import QuantumZipper.Proofs.Thm18.R18RTMaskNeg
import QuantumZipper.Proofs.RS.KoebeLoewnerTime
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# The drift which makes `singularMean` a local martingale

Off the hull the singular terms of `singularMean` have no noise. Their time derivative is
`4 Im(1/f_t w) (α Re(1/f_t z) - β Im(1/f_t z))`, and this is cancelled in `couplingMean` by the drift
`2 √κ (β Im(1/f_t z) - α Re(1/f_t z))` added to the driving function.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric QuantumZipper
open scoped ENNReal NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

variable {W : ℝ → ℝ} {t : ℝ} {z w : ℂ}

theorem mem_compl_fwdHull_mono {s : ℝ} (hs : s ≤ t) (hz : z ∈ H \ fwdHull W t) :
    z ∈ H \ fwdHull W s :=
  ⟨hz.1, fun h => hz.2 ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal hs)⟩⟩

/-- The integral equation of the centered flow, off the hull. -/
theorem fwdMap_integral_eq (hW : Continuous W) (ht : 0 ≤ t) (hz : z ∈ H \ fwdHull W t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    fwdMap W s z ≠ 0 ∧ fwdMap W s z = z - W s + ∫ q in (0 : ℝ)..s, 2 / fwdMap W q z := by
  obtain ⟨hz0, T', hT', u, hu⟩ := (FwdHolo.mem_compl_fwdHull_iff ht).mp hz
  have hsub : ∀ q ∈ Icc (0 : ℝ) s, fwdMap W q z = u q := fun q hq =>
    fwdMap_eq hW hz0 hu ⟨hq.1, hq.2.trans (hs.2.trans hT'.le)⟩
  have hsT : s ∈ Icc (0 : ℝ) T' := ⟨hs.1, hs.2.trans hT'.le⟩
  have hint : (∫ q in (0 : ℝ)..s, 2 / fwdMap W q z) = ∫ q in (0 : ℝ)..s, 2 / u q := by
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le hs.1] at hq
    simp only [hsub q hq]
  rw [hsub s ⟨hs.1, le_rfl⟩, hint]
  exact hu.2 s hsT

theorem fwdMap_zero_of_mem (hW : Continuous W) (hW0 : W 0 = 0) (hz : z ∈ H \ fwdHull W t)
    (ht : 0 ≤ t) : fwdMap W 0 z = z := by
  have h := (fwdMap_integral_eq hW ht hz ⟨le_rfl, ht⟩).2
  rwa [hW0, intervalIntegral.integral_same, add_zero, Complex.ofReal_zero, sub_zero] at h

/-- The imaginary part of the flow of a point off the hull is bounded below. -/
theorem exists_im_fwdMap_lower (hW : Continuous W) (ht : 0 ≤ t) (hz : z ∈ H \ fwdHull W t) :
    ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) t, m ≤ (fwdMap W s z).im := by
  obtain ⟨m, hm, C, -, ε, hε, hloc⟩ := FwdHolo.fwdMap_local hW ht hz
  exact ⟨m, hm, fun s hs => ((hloc z (by simpa using hε)).2 s hs).2.2⟩

theorem intervalIntegrable_quot (hW : Continuous W) (ht : 0 ≤ t) (hz : z ∈ H \ fwdHull W t)
    (hw : w ∈ H \ fwdHull W t) :
    IntervalIntegrable (fun s => 2 / (fwdMap W s w * fwdMap W s z)) volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht]
  refine continuousOn_const.div ((FwdHolo.continuousOn_fwdMap_time hW ht hw).mul
    (FwdHolo.continuousOn_fwdMap_time hW ht hz)) fun s hs => mul_ne_zero ?_ ?_
  · exact (fwdMap_integral_eq hW ht hw hs).1
  · exact (fwdMap_integral_eq hW ht hz hs).1

/-- Far away the flow is uniformly large. -/
theorem norm_fwdMap_ge_far (hW : Continuous W) (ht : 0 ≤ t) (hw : w ∈ H \ fwdHull W t) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) t, |W s| ≤ M) (hbig : M + 2 * t + 1 < ‖w‖) :
    ∀ s ∈ Icc (0 : ℝ) t, ‖w‖ - M - 2 * t ≤ ‖fwdMap W s w‖ := by
  have hcont := FwdHolo.continuousOn_fwdMap_time hW ht hw
  have key : ∀ s ∈ Icc (0 : ℝ) t, (∀ q ∈ Ico (0 : ℝ) s, 1 ≤ ‖fwdMap W q w‖) →
      ‖w‖ - M - 2 * t ≤ ‖fwdMap W s w‖ := by
    intro s hs h1
    have he := (fwdMap_integral_eq hW ht hw hs).2
    have hi : ‖∫ q in (0 : ℝ)..s, 2 / fwdMap W q w‖ ≤ 2 * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume s] with q hqs hq
      rw [uIoc_of_le hs.1] at hq
      have := h1 q ⟨hq.1.le, lt_of_le_of_ne hq.2 hqs⟩
      rw [norm_div, Complex.norm_two, div_le_iff₀ (by linarith)]
      linarith
    rw [sub_zero, abs_of_nonneg hs.1] at hi
    have hWs : ‖(W s : ℂ)‖ ≤ M := by rw [Complex.norm_real]; exact hM s hs
    have h2 : w = fwdMap W s w + (W s : ℂ) - ∫ q in (0 : ℝ)..s, 2 / fwdMap W q w := by
      linear_combination -he
    have h3 : ‖w‖ ≤ ‖fwdMap W s w‖ + ‖(W s : ℂ)‖ + ‖∫ q in (0 : ℝ)..s, 2 / fwdMap W q w‖ := by
      calc ‖w‖ = ‖fwdMap W s w + (W s : ℂ) - ∫ q in (0 : ℝ)..s, 2 / fwdMap W q w‖ := by rw [← h2]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [hs.2]
  have h1 : ∀ s ∈ Icc (0 : ℝ) t, 1 ≤ ‖fwdMap W s w‖ := by
    by_contra hc
    push Not at hc
    obtain ⟨s₁, hs₁, hlt⟩ := hc
    set A : Set ℝ := Icc (0 : ℝ) t ∩ (fun s => ‖fwdMap W s w‖) ⁻¹' Iic 1 with hA
    have hAc : IsClosed A := hcont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hAne : A.Nonempty := ⟨s₁, hs₁, hlt.le⟩
    have hAbd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
    have hm := hAc.csInf_mem hAne hAbd
    have h := key _ hm.1 fun q hq => by
      by_contra hqc
      have hqA : q ∈ A := ⟨⟨hq.1, hq.2.le.trans hm.1.2⟩, (not_le.1 hqc).le⟩
      exact absurd (csInf_le hAbd hqA) (not_le.2 hq.2)
    have h2 : ‖fwdMap W (sInf A) w‖ ≤ 1 := hm.2
    linarith
  exact fun s hs => key s hs fun q hq => h1 q ⟨hq.1, hq.2.le.trans hs.2⟩

theorem isPreconnected_compl_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) :
    IsPreconnected (H \ fwdHull W t) := by
  have himg : fwdMapInv W t '' H = H \ fwdHull W t := by
    refine Subset.antisymm (image_subset_iff.2 fun u hu =>
      RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hu) fun v hv => ?_
    exact ⟨fwdMap W t v, FwdHolo.mapsTo_fwdMap hW ht hv, RS.fwdMapInv_fwdMap hW hW0 ht hv⟩
  rw [← himg]
  exact (convex_halfSpace_im_gt 0).isPreconnected.image _
    (RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn

theorem neBot_cocompact_compl_fwdHull (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) :
    (cocompact ℂ ⊓ 𝓟 (H \ fwdHull W t)).NeBot := by
  obtain ⟨C, hC⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 ht
  rw [inf_principal_neBot_iff]
  intro s hs
  rw [← Metric.cobounded_eq_cocompact] at hs
  obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.1 hs
  · set y : ℝ := |R| + |C| + 1 with hy
    have hy0 : 0 < y := by positivity
    have hu : ((y : ℂ) * Complex.I) ∈ H := by
      show 0 < ((y : ℂ) * Complex.I).im
      simpa using hy0
    refine ⟨fwdMapInv W t ((y : ℂ) * Complex.I), hR ?_,
      RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hu⟩
    have h1 := hC _ hu
    have h2 : ‖(y : ℂ) * Complex.I‖ = y := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    have h3 := norm_sub_norm_le ((y : ℂ) * Complex.I) (fwdMapInv W t ((y : ℂ) * Complex.I))
    rw [norm_sub_rev] at h3
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith [le_abs_self R, le_abs_self C]

/-- The choice in `quotLog` is the logarithm with its three properties, and it is minus the
integral of `2 / (f_s w f_s z)`. -/
theorem quotLog_prop (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hz : z ∈ H \ fwdHull W t) :
    (DifferentiableOn ℂ (quotLog W t z) (H \ fwdHull W t) ∧
      Tendsto (quotLog W t z) (cocompact ℂ ⊓ 𝓟 (H \ fwdHull W t)) (𝓝 0) ∧
      ∀ v ∈ H \ fwdHull W t, v ≠ z →
        Complex.exp (quotLog W t z v) = (fwdMap W t v - fwdMap W t z) / (v - z)) ∧
    ∀ w ∈ H \ fwdHull W t,
      quotLog W t z w = -∫ s in (0 : ℝ)..t, 2 / (fwdMap W s w * fwdMap W s z) := by
  set D := H \ fwdHull W t with hD
  have hDo : IsOpen D := FwdHolo.isOpen_compl_fwdHull hW ht
  set L : ℂ → ℂ := fun v => -∫ s in (0 : ℝ)..t, 2 / (fwdMap W s v * fwdMap W s z) with hL
  obtain ⟨mz, hmz, hlz⟩ := exists_im_fwdMap_lower hW ht hz
  -- `exp L` is the difference quotient
  set g : ℂ → ℂ := dslope (fwdMap W t) z with hg
  have hexp : ∀ v ∈ D, Complex.exp (L v) = g v := by
    intro v hv
    rcases eq_or_ne v z with rfl | hne
    · rw [hg, dslope_same, (FwdHolo.hasDerivAt_fwdMap hW ht hz).deriv]
      simp only [hL, logDerivFwd, sq]
    · rw [hg, dslope_of_ne _ hne, slope_def_field,
        FwdHolo.fwdMap_sub_eq hW ht hz hv ⟨ht, le_rfl⟩,
        mul_div_cancel_left₀ _ (sub_ne_zero.2 hne)]
  have hgd : DifferentiableOn ℂ g D :=
    (Complex.differentiableOn_dslope (hDo.mem_nhds hz)).2 (FwdHolo.differentiableOn_fwdMap hW ht)
  -- `L` is continuous
  have hLc : ∀ v₀ ∈ D, ContinuousAt L v₀ := by
    intro v₀ hv₀
    obtain ⟨m, hm, C, -, ε, hε, hloc⟩ := FwdHolo.fwdMap_local hW ht hv₀
    refine (intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => 2 / (m / 2 * mz)) ?_ ?_ intervalIntegrable_const ?_).neg
    · filter_upwards [Metric.ball_mem_nhds v₀ hε] with v hv
      have hvD := (hloc v (by rwa [mem_ball, Complex.dist_eq] at hv)).1
      exact (intervalIntegrable_quot hW ht hz hvD).def'.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds v₀ hε] with v hv
      refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      have hs' : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hs
      have h1 := ((hloc v (by rwa [mem_ball, Complex.dist_eq] at hv)).2 s hs').2.1
      have h2 := hlz s hs'
      rw [norm_div, norm_mul, Complex.norm_two]
      gcongr
      · exact h1.trans (Complex.im_le_norm _)
      · exact h2.trans (Complex.im_le_norm _)
    · refine ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      have hs' : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hs
      have hv₀s := mem_compl_fwdHull_mono hs'.2 hv₀
      have hc : ContinuousAt (fwdMap W s) v₀ :=
        (FwdHolo.hasDerivAt_fwdMap hW hs'.1 hv₀s).continuousAt
      exact continuousAt_const.div (hc.mul continuousAt_const)
        (mul_ne_zero (fwdMap_integral_eq hW ht hv₀ hs').1 (fwdMap_integral_eq hW ht hz hs').1)
  have hLd : DifferentiableOn ℂ L D := by
    intro v₀ hv₀
    refine DifferentiableAt.differentiableWithinAt ?_
    have hg0 : g v₀ ≠ 0 := by rw [← hexp v₀ hv₀]; exact Complex.exp_ne_zero _
    have hgat : DifferentiableAt ℂ g v₀ := hgd.differentiableAt (hDo.mem_nhds hv₀)
    have hq : DifferentiableAt ℂ (fun v => L v₀ + Complex.log (g v / g v₀)) v₀ := by
      refine (differentiableAt_const _).add ((hgat.div_const _).clog ?_)
      rw [div_self hg0]; exact Complex.one_mem_slitPlane
    refine hq.congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ v in 𝓝 v₀, ‖L v - L v₀‖ < π := by
      have := (hLc v₀ hv₀).tendsto
      rw [tendsto_iff_norm_sub_tendsto_zero] at this
      exact this.eventually_lt_const Real.pi_pos
    filter_upwards [hnear, hDo.mem_nhds hv₀] with v hv hvD
    have him := (Complex.abs_im_le_norm (L v - L v₀)).trans_lt hv
    have he : g v / g v₀ = Complex.exp (L v - L v₀) := by
      rw [Complex.exp_sub, hexp v hvD, hexp v₀ hv₀]
    rw [he, Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le]
    ring
  have hLt : Tendsto L (cocompact ℂ ⊓ 𝓟 D) (𝓝 0) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      hW.continuousOn
    have hbound : ∀ᶠ v in cocompact ℂ ⊓ 𝓟 D,
        ‖L v‖ ≤ 2 / ((‖v‖ - M - 2 * t) * mz) * t := by
      have h1 : ∀ᶠ v in cocompact ℂ, M + 2 * t + 1 < ‖v‖ :=
        (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop _
      filter_upwards [h1.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self D)]
        with v hv hvD
      have hfar := norm_fwdMap_ge_far hW ht hvD (M := M) (fun s hs => hM s hs) hv
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := t) (C := 2 / ((‖v‖ - M - 2 * t) * mz))
        (f := fun s => 2 / (fwdMap W s v * fwdMap W s z)) fun s hs => by
          rw [uIoc_of_le ht] at hs
          have hs' : s ∈ Icc (0 : ℝ) t := Ioc_subset_Icc_self hs
          rw [norm_div, norm_mul, Complex.norm_two]
          have hpos : 0 < ‖v‖ - M - 2 * t := by linarith
          gcongr
          · exact hfar s hs'
          · exact (hlz s hs').trans (Complex.im_le_norm _)
      rw [sub_zero, abs_of_nonneg ht] at h
      simpa only [hL, norm_neg] using h
    refine squeeze_zero_norm' hbound ?_
    have h1 : Tendsto (fun v : ℂ => (‖v‖ - M - 2 * t) * mz) (cocompact ℂ ⊓ 𝓟 D) atTop := by
      refine Tendsto.atTop_mul_const hmz ?_
      have := (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left (inf_le_left (b := 𝓟 D))
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-(2 * t)) (tendsto_atTop_add_const_right _ (-M) this)
    simpa using (h1.const_div_atTop 2).mul_const t
  -- the choice in `quotLog` satisfies the same, and there is only one such function
  have hP : DifferentiableOn ℂ L D ∧ Tendsto L (cocompact ℂ ⊓ 𝓟 D) (𝓝 0) ∧
      ∀ v ∈ D, v ≠ z → Complex.exp (L v) = (fwdMap W t v - fwdMap W t z) / (v - z) :=
    ⟨hLd, hLt, fun v hv hne => by rw [hexp v hv, hg, dslope_of_ne _ hne, slope_def_field]⟩
  have hQ : DifferentiableOn ℂ (quotLog W t z) D ∧
      Tendsto (quotLog W t z) (cocompact ℂ ⊓ 𝓟 D) (𝓝 0) ∧
      ∀ v ∈ D, v ≠ z →
        Complex.exp (quotLog W t z v) = (fwdMap W t v - fwdMap W t z) / (v - z) :=
    Classical.epsilon_spec (p := fun L : ℂ → ℂ => DifferentiableOn ℂ L D ∧
      Tendsto L (cocompact ℂ ⊓ 𝓟 D) (𝓝 0) ∧
      ∀ v ∈ D, v ≠ z → Complex.exp (L v) = (fwdMap W t v - fwdMap W t z) / (v - z)) ⟨L, hP⟩
  set d : ℂ → ℂ := fun v => quotLog W t z v - L v with hd
  have hdc : ContinuousOn d D := hQ.1.continuousOn.sub hLd.continuousOn
  have h1 : ∀ v ∈ D, Complex.exp (d v) = 1 := by
    have h0 : ∀ v ∈ D, v ≠ z → Complex.exp (d v) = 1 := by
      intro v hv hne
      rw [hd]
      simp only
      rw [Complex.exp_sub, hQ.2.2 v hv hne, ← hP.2.2 v hv hne, div_self (Complex.exp_ne_zero _)]
    intro v hv
    rcases eq_or_ne v z with rfl | hne
    · have hc : ContinuousAt (fun x => Complex.exp (d x)) v :=
        Complex.continuous_exp.continuousAt.comp (hdc.continuousAt (hDo.mem_nhds hv))
      refine tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {v}ᶜ))) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hDo.mem_nhds hv), self_mem_nhdsWithin] with x hx hxne
      exact (h0 x hx hxne).symm
    · exact h0 v hv hne
  have hconst : ∀ v ∈ D, ∀ v' ∈ D, d v = d v' := by
    intro v hv v' hv'
    have hdis : IsDiscrete (AddSubgroup.zmultiples (2 * (π : ℂ) * Complex.I) : Set ℂ) :=
      isDiscrete_iff_discreteTopology.2
        (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * (π : ℂ) * Complex.I))))
    refine (isPreconnected_compl_fwdHull hW hW0 ht).constant_of_mapsTo hdis hdc
      (fun x hx => ?_) hv hv'
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h1 x hx)
    exact ⟨n, by simp [hn]⟩
  have hlim : Tendsto d (cocompact ℂ ⊓ 𝓟 D) (𝓝 0) := by
    simpa using hQ.2.1.sub hLt
  have hne := neBot_cocompact_compl_fwdHull hW hW0 ht
  refine ⟨hQ, fun w hw => ?_⟩
  have h0 : d w = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [mem_inf_of_right (mem_principal_self D)] with v hv
    exact hconst w hw v hv
  exact sub_eq_zero.1 h0

/-- `quotLog` is minus the integral of `2 / (f_s w f_s z)`. -/
theorem quotLog_eq (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hz : z ∈ H \ fwdHull W t)
    (hw : w ∈ H \ fwdHull W t) :
    quotLog W t z w = -∫ s in (0 : ℝ)..t, 2 / (fwdMap W s w * fwdMap W s z) :=
  (quotLog_prop hW hW0 ht hz).2 w hw

/-- The drift which the singularity adds to the driving function. -/
def singularDrift (κ α β : ℝ) (W : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℝ :=
  2 * Real.sqrt κ * (β * ((fwdMap W s z)⁻¹).im - α * ((fwdMap W s z)⁻¹).re)

theorem singularMean_zero (κ α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (u : ℂ → ℝ)
    (hz : 0 < z.im) (hw : 0 < w.im) :
    singularMean κ α β W 0 u z w = u w + mirrorPart α β z w := by
  have h0 : ∀ v : ℂ, 0 < v.im → v ∈ H \ fwdHull W 0 := fun v hv =>
    ⟨hv, fun h => absurd h.2 (by
      rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero]
      exact (FwdHolo.mem_compl_fwdHull_iff le_rfl |>.2 ⟨hv, by
        obtain ⟨T, hT, y, hy⟩ := exists_isForwardSol_small hW hv
        exact ⟨T, hT, y, hy⟩⟩).elim fun _ hn h' => hn ⟨hv, by rw [h', ENNReal.ofReal_zero]⟩)⟩
  have hfw := fwdMap_zero_of_mem hW hW0 (h0 w hw) le_rfl
  have hfz := fwdMap_zero_of_mem hW hW0 (h0 z hz) le_rfl
  have hq : quotLog W 0 z w = 0 := by
    rw [quotLog_eq hW hW0 le_rfl (h0 z hz) (h0 w hw), intervalIntegral.integral_same, neg_zero]
  simp only [singularMean, InteractingSLE.couplingMean, logDerivFwd, mirrorPart, hq, hfw, hfz,
    intervalIntegral.integral_same, neg_zero, Complex.zero_im, Complex.zero_re, mul_zero, sub_zero]
  ring

/-- **The time derivative of the singular terms.** -/
theorem hasDerivWithinAt_singular (κ α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (u : ℂ → ℝ) (hz : z ∈ H \ fwdHull W t) (hw : w ∈ H \ fwdHull W t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) :
    HasDerivWithinAt
      (fun r => singularMean κ α β W r u z w - InteractingSLE.couplingMean κ W r u w)
      (4 * ((fwdMap W s w)⁻¹).im *
        (α * ((fwdMap W s z)⁻¹).re - β * ((fwdMap W s z)⁻¹).im)) (Icc 0 t) s := by
  have : Fact (s ∈ Icc (0 : ℝ) t) := ⟨hs⟩
  set a : ℝ → ℂ := fun q => 2 / (fwdMap W q w * fwdMap W q z) with ha
  set c : ℝ → ℂ := fun q => 2 / fwdMap W q w - conj (2 / fwdMap W q z) with hc
  have hfw := FwdHolo.continuousOn_fwdMap_time hW ht hw
  have hfz := FwdHolo.continuousOn_fwdMap_time hW ht hz
  have hw0 : ∀ q ∈ Icc (0 : ℝ) t, fwdMap W q w ≠ 0 := fun q hq =>
    (fwdMap_integral_eq hW ht hw hq).1
  have hz0 : ∀ q ∈ Icc (0 : ℝ) t, fwdMap W q z ≠ 0 := fun q hq =>
    (fwdMap_integral_eq hW ht hz hq).1
  have h2w : ContinuousOn (fun q => 2 / fwdMap W q w) (Icc 0 t) := continuousOn_const.div hfw hw0
  have h2z : ContinuousOn (fun q => 2 / fwdMap W q z) (Icc 0 t) := continuousOn_const.div hfz hz0
  have hac : ContinuousOn a (Icc 0 t) :=
    continuousOn_const.div (hfw.mul hfz) fun q hq => mul_ne_zero (hw0 q hq) (hz0 q hq)
  have hcc : ContinuousOn c (Icc 0 t) :=
    h2w.sub (Complex.continuous_conj.comp_continuousOn h2z)
  have hderiv : ∀ f : ℝ → ℂ, ContinuousOn f (Icc 0 t) →
      HasDerivWithinAt (fun r => ∫ q in (0 : ℝ)..r, f q) (f s) (Icc 0 t) s := by
    intro f hf
    have hint : IntervalIntegrable f volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1]
      exact hf.mono (Icc_subset_Icc_right hs.2)
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hf s hs)
  set X : ℝ → ℂ := fun r => (w - conj z) + ∫ q in (0 : ℝ)..r, c q with hX
  have hXf : ∀ r ∈ Icc (0 : ℝ) t, fwdMap W r w - conj (fwdMap W r z) = X r := by
    intro r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_right hr.2
    have i1 : IntervalIntegrable (fun q => 2 / fwdMap W q w) volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]; exact h2w.mono hsub
    have i2 : IntervalIntegrable (fun q => conj (2 / fwdMap W q z)) volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1]
      exact (Complex.continuous_conj.comp_continuousOn h2z).mono hsub
    have hconj : (∫ q in (0 : ℝ)..r, conj (2 / fwdMap W q z)) =
        conj (∫ q in (0 : ℝ)..r, 2 / fwdMap W q z) := by
      simp only [intervalIntegral.integral_of_le hr.1]
      exact integral_conj
    simp only [hX, hc]
    rw [intervalIntegral.integral_sub i1 i2, hconj]
    conv_lhs => rw [(fwdMap_integral_eq hW ht hw hr).2, (fwdMap_integral_eq hW ht hz hr).2]
    rw [map_add, map_sub, Complex.conj_ofReal]
    ring
  have hXim : 0 < (X s).im := by
    rw [← hXf s hs]
    have h1 : 0 < (fwdMap W s w).im :=
      FwdHolo.mapsTo_fwdMap hW hs.1 (mem_compl_fwdHull_mono hs.2 hw)
    have h2 : 0 < (fwdMap W s z).im :=
      FwdHolo.mapsTo_fwdMap hW hs.1 (mem_compl_fwdHull_mono hs.2 hz)
    simp only [Complex.sub_im, Complex.conj_im]
    linarith
  set L : ℝ → ℂ := fun r => -∫ q in (0 : ℝ)..r, a q with hL
  have hLd : HasDerivWithinAt L (-(a s)) (Icc 0 t) s := (hderiv a hac).neg
  have hXd : HasDerivWithinAt X (c s) (Icc 0 t) s := (hderiv c hcc).const_add _
  have hlog := hXd.clog_real (Complex.mem_slitPlane_iff.2 (Or.inr hXim.ne'))
  have hT := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
    ((hLd.const_mul (-(β : ℂ) + α * Complex.I)).add (hlog.const_mul ((β : ℂ) + α * Complex.I)))
  have hfun : ∀ r ∈ Icc (0 : ℝ) t,
      singularMean κ α β W r u z w - InteractingSLE.couplingMean κ W r u w =
        ((-(β : ℂ) + α * Complex.I) * L r + ((β : ℂ) + α * Complex.I) * Complex.log (X r)).re := by
    intro r hr
    have hq : quotLog W r z w = L r :=
      quotLog_eq hW hW0 hr.1 (mem_compl_fwdHull_mono hr.2 hz) (mem_compl_fwdHull_mono hr.2 hw)
    simp only [singularMean, hq, hXf r hr, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.log_re, Complex.log_im]
    ring
  refine (hT.congr (fun r hr => hfun r hr) (hfun s hs)).congr_deriv ?_
  have hXs : X s = fwdMap W s w - conj (fwdMap W s z) := (hXf s hs).symm
  have hne : fwdMap W s w - conj (fwdMap W s z) ≠ 0 := by
    rw [← hXs]; intro h; rw [h] at hXim; simp at hXim
  have hcz : conj (fwdMap W s z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (hz0 s hs)
  have hdl : c s / X s = -(2 * ((fwdMap W s w)⁻¹ * conj ((fwdMap W s z)⁻¹))) := by
    rw [hXs, hc]
    simp only [map_div₀, map_inv₀, map_ofNat]
    rw [div_eq_iff hne]
    have := hw0 s hs
    field_simp
    ring
  have hal : a s = 2 * ((fwdMap W s w)⁻¹ * (fwdMap W s z)⁻¹) := by
    simp only [ha, div_eq_mul_inv, mul_inv]
  rw [hdl, hal]
  generalize (fwdMap W s w)⁻¹ = p
  generalize (fwdMap W s z)⁻¹ = q
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **The drift cancels the singular terms.** `2 / √κ · Im(1/f_s w)` is the factor with which a drift
of the driving function enters `couplingMean`. -/
theorem singularDrift_cancels {κ : ℝ} (hκ : 0 < κ) (α β : ℝ) (s : ℝ) :
    2 / Real.sqrt κ * ((fwdMap W s w)⁻¹).im * singularDrift κ α β W s z +
      4 * ((fwdMap W s w)⁻¹).im *
        (α * ((fwdMap W s z)⁻¹).re - β * ((fwdMap W s z)⁻¹).im) = 0 := by
  have h : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
  unfold singularDrift
  field_simp
  ring

/-- The drift is bounded while `f_s z` stays away from the real line. -/
theorem abs_singularDrift_le (κ α β : ℝ) {s m : ℝ} (hm : 0 < m) (h : m ≤ (fwdMap W s z).im) :
    |singularDrift κ α β W s z| ≤ 2 * Real.sqrt κ * (|α| + |β|) / m := by
  have hn : ‖(fwdMap W s z)⁻¹‖ ≤ m⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hm (h.trans (Complex.im_le_norm _))
  have hr := (Complex.abs_re_le_norm ((fwdMap W s z)⁻¹)).trans hn
  have hi := (Complex.abs_im_le_norm ((fwdMap W s z)⁻¹)).trans hn
  unfold singularDrift
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt κ), div_eq_mul_inv,
    mul_assoc (2 * Real.sqrt κ) (|α| + |β|)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, add_comm (|α| * m⁻¹)]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

end IGBlueprint.PrintedIV
