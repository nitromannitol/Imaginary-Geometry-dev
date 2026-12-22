import IGBlueprint.Lib.N24_1FinSrc

/-!
# Node 24.1: the Green potential of the cutoff source

`greenPot_eq`: let the cutoff `F` be equal to the profile `poleFun α b z₀` on an open set `N` which
contains the closure of the hull. Then in the complement of the hull at time `s` the Green
potential of the density of `F` is `F + poleInt s`.

The difference is, in the chart, the imaginary part of a holomorphic function, bounded, and has
limit `0` at every real point: at a living real point by the integral form, at the others because
both the Green potential and the profile of the pole vanish there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE InteractingSLE.Restart
open InteractingSLE.GB7a InteractingSLE.Restart.FlowStopIdentCMI
open QuantumZipper (H Hbar fwdMap fwdHull IsForwardSol greenH fwdMapInv)
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N24_1Fin

/-- The density of the cutoff on `ℍ`. -/
def dens (F : CMCut) : ℂ → ℝ := H.indicator (QuantumZipper.K3.greenDensity F.f)

/-- The hypotheses of the source identity on `[0, t]`. -/
structure PoleHyp (W : ℝ → ℝ) (t : ℝ) (η : ℝ → ℂ) (z₀ : ℂ) (α b : ℝ) (F : CMCut) (N : Set ℂ) :
    Prop where
  cont : Continuous W
  zero : W 0 = 0
  t_pos : 0 < t
  trace_cont : ContinuousOn η (Icc 0 t)
  fill : ∀ s ∈ Ioc (0 : ℝ) t, fwdHull W s = fillH (η '' Icc 0 s)
  pole : z₀ ∈ H \ fwdHull W t
  open_N : IsOpen N
  zero_N : (0 : ℂ) ∈ N
  hull_N : closure (fwdHull W t) ⊆ N
  f_eq : ∀ z ∈ N, z ∈ H → F.f z = poleFun α b z₀ z
  dens_N : ∀ z ∈ N, QuantumZipper.K3.greenDensity F.f z = 0
  small : ∀ s ∈ Icc 0 t, ∀ y ∈ N, y ∈ H \ fwdHull W s → ∀ u ∈ Icc 0 s,
    ‖unc W u y‖ < ‖unc W u z₀‖

section

variable {W : ℝ → ℝ} {t : ℝ} {η : ℝ → ℂ} {z₀ : ℂ} {α b : ℝ} {F : CMCut} {N : Set ℂ}

theorem exists_src (hNo : IsOpen N) (h0N : (0 : ℂ) ∈ N)
    (hΔN : ∀ z ∈ N, QuantumZipper.K3.greenDensity F.f z = 0)
    (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 < t) (hKN : closure (fwdHull W t) ⊆ N) :
    ∃ Cv R m, IsSrc W (dens F) t Cv R m ∧ ∀ z, dens F z ≠ 0 → z ∉ N := by
  classical
  set v : ℂ → ℝ := dens F with hv
  have hv' : v = H.indicator (QuantumZipper.K3.greenDensity F.f) := rfl
  have hvc : Continuous (QuantumZipper.K3.greenDensity F.f) := F.continuous_greenDensity
  have hvs : HasCompactSupport (QuantumZipper.K3.greenDensity F.f) := F.hasCompactSupport_greenDensity
  obtain ⟨Cv₀, hCv₀⟩ := hvs.exists_bound_of_continuous hvc
  have hHm : MeasurableSet H := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hvb : ∀ z, |v z| ≤ max Cv₀ 0 := fun z => by
    by_cases hz : z ∈ H
    · rw [hv', Set.indicator_of_mem hz, ← Real.norm_eq_abs]; exact (hCv₀ z).trans (le_max_left _ _)
    · rw [hv', Set.indicator_of_notMem hz, abs_zero]; exact le_max_right _ _
  have hvN : ∀ z, v z ≠ 0 → z ∉ N := fun z hz hzN => by
    apply hz
    by_cases hzH : z ∈ H
    · rw [hv', Set.indicator_of_mem hzH, hΔN z hzN]
    · rw [hv', Set.indicator_of_notMem hzH]
  have htsupN : Disjoint (tsupport (QuantumZipper.K3.greenDensity F.f)) N := by
    rw [Set.disjoint_right]
    intro z hzN hzt
    have hev : QuantumZipper.K3.greenDensity F.f =ᶠ[𝓝 z] 0 := by
      filter_upwards [hNo.mem_nhds hzN] with w hw
      rw [hΔN w hw, Pi.zero_apply]
    exact (notMem_tsupport_iff_eventuallyEq.2 hev) hzt
  have hvH : ∀ z, v z ≠ 0 → z ∈ H := fun z hz => by
    by_contra hzH; exact hz (by rw [hv', Set.indicator_of_notMem hzH])
  have hvt : ∀ z, v z ≠ 0 → z ∈ tsupport (QuantumZipper.K3.greenDensity F.f) ∩ Hbar := fun z hz =>
    ⟨subset_tsupport _ fun h0 => hz (by rw [hv', Set.indicator_of_mem (hvH z hz), h0]),
      show (0 : ℝ) ≤ z.im from le_of_lt (hvH z hz)⟩
  obtain ⟨R, hR⟩ := (hvs.isCompact.isBounded).subset_closedBall 0
  have hsupR : ∀ z, v z ≠ 0 → ‖z‖ ≤ R := fun z hz => by
    have := hR (hvt z hz).1
    rwa [mem_closedBall, dist_zero_right] at this
  have halive : ∀ z ∈ tsupport (QuantumZipper.K3.greenDensity F.f) ∩ Hbar,
      ∃ u, IsForwardSol W z t u := by
    rintro z ⟨hzt, hzH⟩
    have hzN : z ∉ N := Set.disjoint_left.1 htsupN hzt
    rcases (show (0 : ℝ) ≤ z.im from hzH).lt_or_eq with hpos | hzero
    · exact Ito.exists_isForwardSol_of_mem ht.le ⟨hpos, fun hK => hzN (hKN (subset_closure hK))⟩
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hzero])
      have hz0 : z.re ≠ 0 := fun h => hzN (by rw [hzr, h, Complex.ofReal_zero]; exact h0N)
      have hzcl : z ∉ closure (fwdHull W t) := fun h => hzN (hKN h)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hzcl
      have hd : Disjoint (ball ((z.re : ℝ) : ℂ) r) (fwdHull W t) := by
        rw [← hzr]
        exact Set.disjoint_left.2 fun w hw hwK => hball hw (subset_closure hwK)
      obtain ⟨u, hu⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW hW0 hz0 ht.le hr hd
      exact ⟨u, by rw [hzr]; exact hu⟩
  obtain ⟨m, hm, hmfar⟩ := exists_far hW ht.le ((hvs.isCompact).inter_right
    (isClosed_le continuous_const Complex.continuous_im)) halive
  exact ⟨max Cv₀ 0, R, m,
    { meas := hvc.measurable.indicator hHm
      bound := hvb
      m_pos := hm
      alive := fun z hz => ⟨hvH z hz, fun hK => hvN z hz (hKN (subset_closure hK))⟩
      norm_le := hsupR
      far := fun z hz u hu => hmfar z (hvt z hz) u hu }, hvN⟩

theorem greenPot0_dens (F : CMCut) (y : ℂ) : greenPot0 (dens F) y = F.f y :=
  integral_greenH_mul_indicator_greenDensity (F.smooth.of_le (by simp)) F.compact F.odd y

/-- The comparison function. -/
def gapFun (W : ℝ → ℝ) (z₀ : ℂ) (α b : ℝ) (F : CMCut) (s : ℝ) (y : ℂ) : ℝ :=
  greenPot W (dens F) s y - F.f y - poleInt W z₀ α b s y

/-- Its speed. -/
def gapSpeed (W : ℝ → ℝ) (z₀ : ℂ) (α b : ℝ) (F : CMCut) (u : ℝ) : ℝ :=
  -srcDrift W (dens F) u - poleSpeed W z₀ α b u

variable {Cv R m : ℝ}

theorem continuousOn_gapSpeed (hW : Continuous W) (ht : 0 ≤ t) (hv : IsSrc W (dens F) t Cv R m)
    (hz : z₀ ∈ H \ fwdHull W t) : ContinuousOn (gapSpeed W z₀ α b F) (Icc 0 t) :=
  (hv.continuousOn_srcDrift hW ht).neg.sub (continuousOn_poleSpeed hW ht hz)

theorem continuousOn_im_two_div (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) : ContinuousOn (fun u => (2 / fwdMap W u y).im) (Icc 0 s) :=
  Complex.continuous_im.comp_continuousOn (continuousOn_const.div
    (Ito.continuousOn_fwdMap_time' hW hs hy) fun _ hu => Ito.fwdMap_ne_zero hW hs hy hu)

theorem gapFun_eq_integral (hW : Continuous W) (hv : IsSrc W (dens F) t Cv R m)
    (hz : z₀ ∈ H \ fwdHull W t) {s : ℝ} (hs : s ∈ Icc 0 t) {y : ℂ} (hy : y ∈ H \ fwdHull W s) :
    gapFun W z₀ α b F s y = ∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * gapSpeed W z₀ α b F u := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  have h1 := hv.greenPot_eq hW hs hy
  have hk := continuousOn_im_two_div hW hs.1 hy
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
  have i1 : IntervalIntegrable (fun u => (2 / fwdMap W u y).im * srcDrift W (dens F) u) volume 0 s :=
    (hk.mul ((hv.continuousOn_srcDrift hW ht).mono hsub)).intervalIntegrable_of_Icc hs.1
  have i2 : IntervalIntegrable (fun u => (2 / fwdMap W u y).im * poleSpeed W z₀ α b u) volume 0 s :=
    (hk.mul ((continuousOn_poleSpeed hW ht hz).mono hsub)).intervalIntegrable_of_Icc hs.1
  have hsplit : ∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * gapSpeed W z₀ α b F u =
      -(∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * srcDrift W (dens F) u) -
        ∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * poleSpeed W z₀ α b u := by
    have h := intervalIntegral.integral_sub i1.neg i2
    simp only [Pi.neg_apply] at h
    rw [← intervalIntegral.integral_neg, ← h]
    congr 1; funext u; simp only [gapSpeed]; ring
  rw [hsplit, gapFun, h1, greenPot0_dens, poleInt]
  ring

/-- The kernel has total mass at most the height. -/
theorem abs_integral_kernel_le (hW : Continuous W) {s : ℝ} (hs : 0 ≤ s) {y : ℂ}
    (hy : y ∈ H \ fwdHull W s) {e : ℝ → ℝ} {Ce : ℝ}
    (hCe : ∀ u ∈ Icc 0 s, |e u| ≤ Ce) :
    |∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * e u| ≤ Ce * y.im := by
  have hk := continuousOn_im_two_div hW hs hy
  have hneg : ∀ u ∈ Icc 0 s, (2 / fwdMap W u y).im ≤ 0 := fun u hu => by
    have hp : 0 < (fwdMap W u y).im :=
      QuantumZipper.FwdHolo.mapsTo_fwdMap hW hu.1 (Ito.mem_diff_fwdHull_of_le hy hu.2)
    rw [Complex.div_im]
    simp only [Complex.im_ofNat, zero_mul, zero_div, Complex.re_ofNat, zero_sub]
    have : 0 ≤ 2 * (fwdMap W u y).im / Complex.normSq (fwdMap W u y) := by
      have := Complex.normSq_nonneg (fwdMap W u y)
      positivity
    linarith
  have htot : ∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im = (fwdMap W s y).im - y.im := by
    have hc : ContinuousOn (fun u => 2 / fwdMap W u y) (Icc 0 s) :=
      continuousOn_const.div (Ito.continuousOn_fwdMap_time' hW hs hy) fun u hu =>
        Ito.fwdMap_ne_zero hW hs hy hu
    have h := congrArg Complex.im (Ito.fwdMap_eq_sub_add_integral hW hs hy ⟨hs, le_rfl⟩)
    have h2 := Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc hs (μ := volume))
    simp only [Complex.imCLM_apply] at h2
    rw [h2, h]
    simp
  have hCe0 : 0 ≤ Ce := (abs_nonneg _).trans (hCe 0 ⟨le_rfl, hs⟩)
  have h1 : |∫ u in (0 : ℝ)..s, (2 / fwdMap W u y).im * e u| ≤
      ∫ u in (0 : ℝ)..s, -(2 / fwdMap W u y).im * Ce := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hs (ae_of_all _ fun u hu => ?_)
      ((hk.neg.mul continuousOn_const).intervalIntegrable_of_Icc hs)
    have hu' : u ∈ Icc 0 s := ⟨hu.1.le, hu.2⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hneg u hu')]
    exact mul_le_mul_of_nonneg_left (hCe u hu') (neg_nonneg.2 (hneg u hu'))
  refine h1.trans ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, htot]
  have hp : 0 < (fwdMap W s y).im := QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs hy
  nlinarith

/-- The gap function is small near a living real point. -/
theorem tendsto_gapFun_of_alive (hW : Continuous W) (hv : IsSrc W (dens F) t Cv R m)
    (hz : z₀ ∈ H \ fwdHull W t) {s : ℝ} (hs : s ∈ Icc 0 t) (a : ℝ) :
    Tendsto (gapFun W z₀ α b F s) (𝓝[H \ fwdHull W s] (a : ℂ)) (𝓝 0) := by
  have ht : 0 ≤ t := hs.1.trans hs.2
  obtain ⟨Ce, hCe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_gapSpeed (α := α) (b := b) hW ht hv hz).mono (Icc_subset_Icc le_rfl hs.2))
  have hlim : Tendsto (fun y : ℂ => Ce * y.im) (𝓝[H \ fwdHull W s] (a : ℂ)) (𝓝 0) := by
    have hc : Continuous fun y : ℂ => Ce * y.im := by fun_prop
    have := hc.tendsto (a : ℂ)
    simp only [Complex.ofReal_im, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [gapFun_eq_integral hW hv hz hs hy, Real.norm_eq_abs]
  exact abs_integral_kernel_le hW hs.1 hy hCe

end

end IGBlueprint.Lib.N24_1Fin
