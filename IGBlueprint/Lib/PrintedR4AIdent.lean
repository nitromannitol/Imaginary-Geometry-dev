import IGBlueprint.Lib.PrintedR4APot
import IGBlueprint.Lib.PrintedR4ADrift
import QuantumZipper.Proofs.GFF.CoordRegHarm
import QuantumZipper.Proofs.GFF.K3.HarmonicPart
import InteractingSLE.Foundations.Loewner.CapacityEstimates

/-!
# The potential of the cutoff after the flow

Let `K` be a smooth odd compactly supported function which equals the branch `lineK` near the hull,
and let `ψ = testOf K`. Off the hull, the Green potential of `ψ` after the flow is `K` plus the
singular terms of `singularMean` (`flowPot_testOf`). The difference of the two sides is harmonic,
bounded, and tends to zero at the boundary.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex QuantumZipper InteractingSLE
  InteractingSLE.GB7a InnerProductSpace
open scoped ENNReal NNReal Real ComplexConjugate Laplacian ContDiff

namespace IGBlueprint.PrintedIV

variable {W : ℝ → ℝ} {t α β : ℝ} {z w : ℂ} {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ}

/-- What the flow adds to the singular mean. -/
def flowShift (α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (z w : ℂ) : ℝ :=
  -α * (quotLog W t z w).im - β * (quotLog W t z w).re
    - α * arg (fwdMap W t w - conj (fwdMap W t z))
    + β * Real.log ‖fwdMap W t w - conj (fwdMap W t z)‖
    + α * arg (w - conj z) - β * Real.log ‖w - conj z‖

theorem singularMean_eq_flowShift (κ : ℝ) (u : ℂ → ℝ) :
    singularMean κ α β W t u z w
      = couplingMean κ W t u w + mirrorPart α β z w + flowShift α β W t z w := by
  unfold singularMean mirrorPart flowShift
  ring

/-! ### Mean values over circles -/

theorem ae_circleUnif_mem_sphere (c : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ w ∂circleUnif c s, w ∈ sphere c s := by
  refine Measure.ae_smul_measure ?_ _
  exact (ae_map_iff (measurable_circleMap c s).aemeasurable isClosed_sphere.measurableSet).2
    (ae_of_all _ fun θ => circleMap_mem_sphere c hs θ)

theorem ae_circleUnif_ne (c y : ℂ) {s : ℝ} (hs : 0 < s) : ∀ᵐ w ∂circleUnif c s, w ≠ y := by
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (measurable_circleMap c s).aemeasurable
    (measurableSet_singleton y).compl).2 (ae_restrict_of_ae ?_)
  exact ((countable_singleton y).preimage_circleMap c hs.ne').ae_notMem volume

/-- The mean of a harmonic function over a circle. -/
theorem integral_circleUnif_harmonic {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : HarmonicOnNhd f U) {c : ℂ} {s : ℝ} (hs : 0 < s) (h : closedBall c s ⊆ U) :
    ∫ w, f w ∂circleUnif c s = f c := by
  classical
  have hfc : ContinuousOn f U := fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  have hg : Measurable (U.piecewise f fun _ => 0) :=
    ContinuousOn.measurable_piecewise hfc continuousOn_const hU.measurableSet
  have hsU : sphere c s ⊆ U := sphere_subset_closedBall.trans h
  have e : ∫ w, f w ∂circleUnif c s = ∫ w, U.piecewise f (fun _ => 0) w ∂circleUnif c s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_circleUnif_mem_sphere c hs.le] with x hx
    exact (piecewise_eq_of_mem _ _ _ (hsU hx)).symm
  rw [e, QuantumZipper.CoordReg.integral_circleUnif_eq_circleAverage hg]
  rw [Real.circleAverage_congr_sphere (f₂ := f)
    (fun x hx => piecewise_eq_of_mem _ _ _ (hsU (by rwa [abs_of_pos hs] at hx)))]
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hf.mono (by rwa [abs_of_pos hs]))

/-- A continuous function with the mean value property is harmonic. -/
theorem harmonicOnNhd_of_circleMean {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U)
    (hmv : ∀ c s, 0 < s → closedBall c s ⊆ U → ∫ w, f w ∂circleUnif c s = f c) :
    HarmonicOnNhd f U := by
  intro c₀ hc₀
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hc₀)
  set π₀ : ℂ → ℂ := fun w => c₀ + (r / max r ‖w - c₀‖) • (w - c₀) with hπ
  have hmax : ∀ w : ℂ, 0 < max r ‖w - c₀‖ := fun w => lt_max_of_lt_left hr
  have hπc : Continuous π₀ :=
    continuous_const.add ((continuous_const.div (by fun_prop) fun w => (hmax w).ne').smul
      (continuous_id.sub continuous_const))
  have hmaps : ∀ w, π₀ w ∈ closedBall c₀ r := fun w => by
    rw [mem_closedBall, dist_eq_norm, hπ]
    simp only [add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (hmax w).le), div_mul_eq_mul_div,
      div_le_iff₀ (hmax w)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hid : ∀ w ∈ closedBall c₀ r, π₀ w = w := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    simp only [hπ, max_eq_left hw, div_self hr.ne', one_smul]
    ring
  have huc : Continuous (f ∘ π₀) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    exact (hf.mono hrU).comp_continuous hπc hmaps |>.continuousAt
  have hmvu : QuantumZipper.K3.MeanValueOn (f ∘ π₀) (ball c₀ r) := by
    intro c hc s hs hsub
    have hsub' : closedBall c s ⊆ closedBall c₀ r := hsub.trans ball_subset_closedBall
    have e : ∫ w, (f ∘ π₀) w ∂circleUnif c s = ∫ w, f w ∂circleUnif c s := by
      refine integral_congr_ae ?_
      filter_upwards [ae_circleUnif_mem_sphere c hs.le] with x hx
      rw [Function.comp_apply, hid x (hsub' (sphere_subset_closedBall hx))]
    rw [e, hmv c s hs (hsub'.trans hrU), Function.comp_apply, hid c (ball_subset_closedBall hc)]
  have h := QuantumZipper.K3.harmonicOnNhd_of_meanValue huc isOpen_ball hmvu c₀ (mem_ball_self hr)
  refine (harmonicAt_congr_nhds ?_).1 h
  filter_upwards [closedBall_mem_nhds c₀ hr] with x hx
  rw [Function.comp_apply, hid x hx]

/-! ### Harmonicity off the hull -/

theorem harmonicOnNhd_arg_sub_conj {c : ℂ} (hW : Continuous W) (ht : 0 ≤ t) (hc : 0 < c.im) :
    HarmonicOnNhd (fun w => arg (fwdMap W t w - conj c)) (H \ fwdHull W t) := by
  intro x hx
  have hf : AnalyticAt ℂ (fwdMap W t) x :=
    (FwdHolo.differentiableOn_fwdMap hW ht).analyticAt
      ((FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hx)
  have hs : fwdMap W t x - conj c ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inr ?_)
    have h1 : 0 < (fwdMap W t x).im := FwdHolo.mapsTo_fwdMap hW ht hx
    rw [sub_im, conj_im]; intro h; linarith
  have ha : AnalyticAt ℂ (fun w => log (fwdMap W t w - conj c)) x :=
    (hf.sub analyticAt_const).clog hs
  simpa only [log_im] using ha.harmonicAt_im

theorem harmonicOnNhd_log_sub_conj {c : ℂ} (hW : Continuous W) (ht : 0 ≤ t) (hc : 0 < c.im) :
    HarmonicOnNhd (fun w => Real.log ‖fwdMap W t w - conj c‖) (H \ fwdHull W t) := by
  intro x hx
  have hf : AnalyticAt ℂ (fwdMap W t) x :=
    (FwdHolo.differentiableOn_fwdMap hW ht).analyticAt
      ((FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hx)
  have hne : fwdMap W t x - conj c ≠ 0 := by
    intro h
    have h1 : 0 < (fwdMap W t x).im := FwdHolo.mapsTo_fwdMap hW ht hx
    have h2 := congrArg Complex.im h
    rw [sub_im, conj_im, zero_im] at h2; linarith
  exact (hf.sub analyticAt_const).harmonicAt_log_norm hne

theorem harmonicAt_plain (hz : 0 < z.im) (hw : 0 < w.im) :
    HarmonicAt (fun w => arg (w - conj z)) w ∧
      HarmonicAt (fun w => Real.log ‖w - conj z‖) w := by
  have hs : w - conj z ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inr ?_)
    rw [sub_im, conj_im]; intro h; linarith
  have ha : AnalyticAt ℂ (fun w : ℂ => w - conj z) w := analyticAt_id.sub analyticAt_const
  refine ⟨?_, ha.harmonicAt_log_norm (slitPlane_ne_zero hs)⟩
  simpa only [log_im] using (ha.clog hs).harmonicAt_im

theorem harmonicAt_quotLog (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ H \ fwdHull W t) (hw : w ∈ H \ fwdHull W t) :
    HarmonicAt (fun w => (quotLog W t z w).re) w ∧
      HarmonicAt (fun w => (quotLog W t z w).im) w := by
  have h : AnalyticAt ℂ (quotLog W t z) w :=
    (quotLog_prop hW hW0 ht hz).1.1.analyticAt
      ((FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hw)
  exact ⟨h.harmonicAt_re, h.harmonicAt_im⟩

theorem harmonicOnNhd_flowShift (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ H \ fwdHull W t) : HarmonicOnNhd (flowShift α β W t z) (H \ fwdHull W t) := by
  intro x hx
  have hfz : 0 < (fwdMap W t z).im := FwdHolo.mapsTo_fwdMap hW ht hz
  obtain ⟨hre, him⟩ := harmonicAt_quotLog hW hW0 ht hz hx
  obtain ⟨ha, hl⟩ := harmonicAt_plain (z := z) (w := x) hz.1 hx.1
  have ha' := harmonicOnNhd_arg_sub_conj (c := fwdMap W t z) hW ht hfz x hx
  have hl' := harmonicOnNhd_log_sub_conj (c := fwdMap W t z) hW ht hfz x hx
  have h := (((((him.const_smul (c := -α)).add (hre.const_smul (c := -β))).add
    (ha'.const_smul (c := -α))).add (hl'.const_smul (c := β))).add
    (ha.const_smul (c := α))).add (hl.const_smul (c := -β))
  refine (harmonicAt_congr_nhds (Eventually.of_forall fun v => ?_)).1 h
  simp only [flowShift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### The kernel -/

/-- The harmonic form of the difference of the two Green kernels. -/
def kernDiff (W : ℝ → ℝ) (t : ℝ) (y w : ℂ) : ℝ :=
  Real.log ‖fwdMap W t w - conj (fwdMap W t y)‖ - Real.log ‖w - conj y‖ - (quotLog W t y w).re

theorem harmonicOnNhd_kernDiff (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {y : ℂ}
    (hy : y ∈ H \ fwdHull W t) : HarmonicOnNhd (kernDiff W t y) (H \ fwdHull W t) := by
  intro x hx
  have hfy : 0 < (fwdMap W t y).im := FwdHolo.mapsTo_fwdMap hW ht hy
  have h := ((harmonicOnNhd_log_sub_conj (c := fwdMap W t y) hW ht hfy x hx).sub
    (harmonicAt_plain (z := y) (w := x) hy.1 hx.1).2).sub
    (harmonicAt_quotLog hW hW0 ht hy hx).1
  exact h

theorem greenH_flow_sub (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {w y : ℂ}
    (hw : w ∈ H \ fwdHull W t) (hy : y ∈ H \ fwdHull W t) (hwy : w ≠ y) :
    greenH (flowExt W t w) (flowExt W t y) - greenH w y = kernDiff W t y w := by
  have hne : fwdMap W t w - fwdMap W t y ≠ 0 := by
    refine sub_ne_zero.2 fun h => hwy ?_
    have := congrArg (fwdMapInv W t) h
    rwa [RS.fwdMapInv_fwdMap hW hW0 ht hw, RS.fwdMapInv_fwdMap hW hW0 ht hy] at this
  have hq := (quotLog_prop hW hW0 ht hy).1.2.2 w hw hwy
  have hre : (quotLog W t y w).re
      = Real.log ‖fwdMap W t w - fwdMap W t y‖ - Real.log ‖w - y‖ := by
    have h := congrArg (fun a : ℂ => Real.log ‖a‖) hq
    simp only [Complex.norm_exp, Real.log_exp, norm_div] at h
    rwa [Real.log_div (norm_ne_zero_iff.2 hne) (norm_ne_zero_iff.2 (sub_ne_zero.2 hwy))] at h
  rw [flowExt_of_mem hw, flowExt_of_mem hy, kernDiff, hre, greenH, greenH]
  ring

theorem measurable_greenH_plain : Measurable fun q : ℂ × ℂ => greenH q.1 q.2 :=
  (Real.measurable_log.comp
    ((measurable_fst.sub (continuous_conj.measurable.comp measurable_snd)).norm)).sub
    (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm)

/-- The bound for the integrands. -/
def kernDom (M R : ℝ) (w y : ℂ) : ℝ :=
  M * ((closedBall (0 : ℂ) R).indicator (fun _ => Real.log (1 + 2 * R)) y + logBump (y - w))

theorem integrable_kernDom (M R : ℝ) (w : ℂ) : Integrable (kernDom M R w) :=
  (((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (hs := measure_closedBall_lt_top.ne))).add
    (integrable_logBump.comp_sub_right w)).const_mul M

theorem integral_kernDom (M R : ℝ) (w : ℂ) : ∫ y, kernDom M R w y = ∫ y, kernDom M R 0 y := by
  have hi : Integrable ((closedBall (0 : ℂ) R).indicator fun _ : ℂ => Real.log (1 + 2 * R)) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  unfold kernDom
  rw [integral_const_mul, integral_const_mul, integral_add hi (integrable_logBump.comp_sub_right w),
    integral_add hi (integrable_logBump.comp_sub_right 0), integral_sub_right_eq_self logBump w,
    integral_sub_right_eq_self logBump 0]

variable {ψ : ℂ → ℝ} {M R : ℝ}

theorem kernDom_nonneg (h : FlowTest W t ψ M R) (w y : ℂ) : 0 ≤ kernDom M R w y :=
  mul_nonneg h.M0 (add_nonneg
    (indicator_nonneg (fun _ _ => Real.log_nonneg (by linarith [h.R0])) _) (logBump_nonneg _))

theorem abs_greenH_mul_le (h : FlowTest W t ψ M R) {w y : ℂ} (hw : 0 < w.im) (hy : 0 < y.im)
    (hwy : w ≠ y) {a : ℝ} (ha : |a| ≤ greenH w y) : |a * ψ y| ≤ kernDom M R w y := by
  rcases eq_or_ne (ψ y) 0 with h0 | h0
  · rw [h0, mul_zero, abs_zero]; exact kernDom_nonneg h w y
  have hyR := h.supp y h0
  have hG := greenH_le_log_add hw hy hyR hwy
  have hmem : y ∈ closedBall (0 : ℂ) R := by simpa using hyR
  rw [abs_mul, kernDom, indicator_of_mem hmem, mul_comm M]
  exact mul_le_mul (ha.trans hG) (h.bound y) (abs_nonneg _) ((abs_nonneg a).trans (ha.trans hG))

theorem abs_flow_sub_le (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {w y : ℂ}
    (hw : w ∈ H \ fwdHull W t) (hy : y ∈ H) (hwy : w ≠ y) :
    |(greenH (flowExt W t w) (flowExt W t y) - greenH w y) * ψ y| ≤ kernDom M R w y := by
  rcases eq_or_ne (ψ y) 0 with h0 | h0
  · rw [h0, mul_zero, abs_zero]; exact kernDom_nonneg h w y
  have hyU : y ∈ H \ fwdHull W t := by
    by_contra hc
    exact h0 (h.hull y hy hc)
  refine abs_greenH_mul_le h hw.1 hy hwy ?_
  rw [flowExt_of_mem hw, flowExt_of_mem hyU]
  have hle := greenH_fwdMap_le hW ht hw hyU hwy
  rw [abs_le]
  constructor <;> linarith [hle.1, hle.2]

theorem ae_ne_restrict_H (c : ℂ) : ∀ᵐ y ∂volume.restrict H, y ∈ H ∧ y ≠ c :=
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  (ae_restrict_mem hHm).and (ae_restrict_of_ae ((countable_singleton c).ae_notMem volume))

theorem integrable_flow_mul (h : FlowTest W t ψ M R) (hW : Continuous W) (ht : 0 ≤ t) {w : ℂ}
    (hw : w ∈ H \ fwdHull W t) :
    IntegrableOn (fun y => greenH (flowExt W t w) (flowExt W t y) * ψ y) H := by
  refine (integrable_kernDom M R w).integrableOn.mono'
    (((measurable_greenH_flow hW ht).comp (measurable_prodMk_left (x := w))).mul
      h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_ne_restrict_H w] with y hy
  rcases eq_or_ne (ψ y) 0 with h0 | h0
  · rw [h0, mul_zero, norm_zero]; exact kernDom_nonneg h w y
  have hyU : y ∈ H \ fwdHull W t := by
    by_contra hc
    exact h0 (h.hull y hy.1 hc)
  rw [Real.norm_eq_abs]
  refine abs_greenH_mul_le h hw.1 hy.1 hy.2.symm ?_
  rw [flowExt_of_mem hw, flowExt_of_mem hyU]
  have hle := greenH_fwdMap_le hW ht hw hyU hy.2.symm
  rw [abs_of_nonneg hle.1]
  exact hle.2

theorem integrable_plain_mul (h : FlowTest W t ψ M R) {w : ℂ} (hw : 0 < w.im) :
    IntegrableOn (fun y => greenH w y * ψ y) H := by
  refine (integrable_kernDom M R w).integrableOn.mono'
    ((measurable_greenH_plain.comp (measurable_prodMk_left (x := w))).mul
      h.cont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_ne_restrict_H w] with y hy
  have h0 : 0 ≤ greenH w y := by
    have h1 : ‖w - y‖ ≤ ‖w - conj y‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, conj_re, conj_im]
      nlinarith [mul_pos hw hy.1]
    exact sub_nonneg.2 (Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hy.2.symm)) h1)
  rw [Real.norm_eq_abs]
  exact abs_greenH_mul_le h hw hy.1 hy.2.symm (abs_of_nonneg h0).le

/-! ### The boundary -/

/-- The points off the hull which the flow keeps at a distance from the real line form a closed
set. -/
theorem isClosed_im_fwdMap_ge (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) : IsClosed {w | w ∈ H \ fwdHull W t ∧ ε ≤ (fwdMap W t w).im} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  obtain ⟨x, hx, hxq⟩ := mem_closure_iff_seq_limit.1 hq
  obtain ⟨C₀, hC₀⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 ht
  obtain ⟨B, hB⟩ := hxq.norm.bddAbove_range
  have hinv : ∀ k, fwdMapInv W t (fwdMap W t (x k)) = x k := fun k =>
    RS.fwdMapInv_fwdMap hW hW0 ht (hx k).1
  have hbd : ∀ k, fwdMap W t (x k) ∈ closedBall (0 : ℂ) (B + C₀) ∩ {u : ℂ | ε ≤ u.im} := by
    intro k
    refine ⟨?_, (hx k).2⟩
    have h1 := hC₀ _ (FwdHolo.mapsTo_fwdMap hW ht (hx k).1)
    rw [hinv k, norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (fwdMap W t (x k)) (x k)
    have h3 : ‖x k‖ ≤ B := hB (mem_range_self k)
    rw [mem_closedBall_zero_iff]; linarith
  have hcpt : IsCompact (closedBall (0 : ℂ) (B + C₀) ∩ {u : ℂ | ε ≤ u.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
  obtain ⟨u, hu, φ, hφ, hlim⟩ := hcpt.tendsto_subseq hbd
  have huH : u ∈ H := lt_of_lt_of_le hε hu.2
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hcont : ContinuousAt (fwdMapInv W t) u :=
    ((RS.differentiableOn_fwdMapInv hW hW0 ht).differentiableAt (hHo.mem_nhds huH)).continuousAt
  have h1 : Tendsto (fun k => x (φ k)) atTop (𝓝 (fwdMapInv W t u)) :=
    (hcont.tendsto.comp hlim).congr fun k => hinv (φ k)
  have hq' : q = fwdMapInv W t u := tendsto_nhds_unique (hxq.comp hφ.tendsto_atTop) h1
  subst hq'
  refine ⟨RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht huH, ?_⟩
  rw [RS.fwdMap_fwdMapInv hW hW0 ht huH]
  exact hu.2

theorem tendsto_im_fwdMap_boundary (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) {q : ℂ}
    (hq : q ∉ H \ fwdHull W t) :
    Tendsto (fun w => (fwdMap W t w).im) (𝓝[H \ fwdHull W t] q) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hc := isClosed_im_fwdMap_ge hW hW0 ht hε
  have hmem := hc.isOpen_compl.mem_nhds (x := q) fun h => hq h.1
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw hwU
  have h1 : 0 < (fwdMap W t w).im := FwdHolo.mapsTo_fwdMap hW ht hwU
  rw [Real.dist_eq, sub_zero, abs_of_pos h1]
  exact not_le.1 fun h => hw ⟨hwU, h⟩

theorem unitOf_exp (a : ℂ) : unitOf (exp a) = exp (a.im * I) := by
  rw [unitOf, Complex.norm_exp, div_eq_iff (ofReal_ne_zero.2 (Real.exp_ne_zero _)),
    ofReal_exp, ← Complex.exp_add, add_comm, re_add_im]

/-- `arg (x + c)` tends to zero as the real number `x` tends to infinity. -/
theorem tendsto_arg_ofReal_add (c : ℂ) :
    Tendsto (fun x : ℝ => arg ((x : ℂ) + c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 + ((x⁻¹ : ℝ) : ℂ) * c) atTop (𝓝 1) := by
    have h := ((continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))).mul_const c
    simpa using h.const_add 1
  have h2 := (continuousAt_arg (x := (1 : ℂ)) (by simp)).tendsto.comp h1
  rw [arg_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have e : (x : ℂ) + c = (x : ℂ) * (1 + ((x⁻¹ : ℝ) : ℂ) * c) := by
    rw [ofReal_inv, mul_add, mul_one, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hx.ne')]
  rw [Function.comp_apply, e, arg_real_mul _ hx]

theorem abs_arg_le_of_re_pos {a : ℂ} (ha : 0 < a.re) : |arg a| ≤ |a.im| / a.re := by
  have h1 : |arg a| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have h2 : |arg a| ≤ Real.tan |arg a| := Real.le_tan (abs_nonneg _) h1
  have h3 : Real.tan |arg a| ≤ |a.im / a.re| := by
    rcases abs_cases (arg a) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, tan_arg]; exact le_abs_self _
    · rw [h, Real.tan_neg, tan_arg]; exact neg_le_abs _
  rw [abs_div, abs_of_pos ha] at h3
  exact h2.trans h3

/-- The elementary estimates for two points of the half plane, one of them near the real line. -/
theorem near_real_estimates {u v : ℂ} (hu : 0 < u.im) (huv : u.im ≤ v.im / 2) :
    0 < ((u - v) * (u - conj v)).re ∧
      |arg ((u - v) * (u - conj v))| ≤ 2 * u.im / v.im ∧
      |Real.log ‖u - conj v‖ - Real.log ‖u - v‖| ≤ 8 * u.im / v.im := by
  set b := v.im with hb
  have hb0 : 0 < b := by linarith
  set x := u.re - v.re with hx
  have hre : ((u - v) * (u - conj v)).re = x ^ 2 - u.im ^ 2 + b ^ 2 := by
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im, hx, hb]; ring
  have him : ((u - v) * (u - conj v)).im = 2 * x * u.im := by
    simp only [mul_im, sub_re, sub_im, conj_re, conj_im, hx]; ring
  have hy2 : u.im ^ 2 ≤ b ^ 2 / 4 := by nlinarith
  have hpos : 0 < ((u - v) * (u - conj v)).re := by rw [hre]; nlinarith [sq_nonneg x]
  refine ⟨hpos, ?_, ?_⟩
  · refine (abs_arg_le_of_re_pos hpos).trans ?_
    rw [div_le_div_iff₀ hpos hb0, him, hre, abs_mul, abs_mul, abs_two, abs_of_pos hu]
    have h1 : |x| * b ≤ x ^ 2 - u.im ^ 2 + b ^ 2 := by
      nlinarith [sq_nonneg (|x| - b / 2), sq_abs x, sq_nonneg b]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hu.le)]
  · have h1 : ‖u - v‖ ^ 2 = x ^ 2 + (u.im - b) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, sub_im, hx, hb]; ring
    have h2 : ‖u - conj v‖ ^ 2 = x ^ 2 + (u.im + b) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, sub_im, conj_re, conj_im, hx, hb]; ring
    have h3 : b ^ 2 / 4 ≤ ‖u - v‖ ^ 2 := by
      rw [h1]; nlinarith [sq_nonneg x]
    have h4 : 0 < ‖u - v‖ ^ 2 := lt_of_lt_of_le (by positivity) h3
    have h5 : ‖u - conj v‖ ^ 2 = ‖u - v‖ ^ 2 + 4 * u.im * b := by rw [h1, h2]; ring
    have h6 : 0 < ‖u - conj v‖ ^ 2 := by rw [h5]; positivity
    have e : Real.log ‖u - conj v‖ - Real.log ‖u - v‖
        = Real.log (‖u - conj v‖ ^ 2 / ‖u - v‖ ^ 2) / 2 := by
      rw [Real.log_div h6.ne' h4.ne', Real.log_pow, Real.log_pow]; push_cast; ring
    have h7 : 1 ≤ ‖u - conj v‖ ^ 2 / ‖u - v‖ ^ 2 := by
      rw [one_le_div h4, h5]; nlinarith [mul_pos hu hb0]
    have h8 : Real.log (‖u - conj v‖ ^ 2 / ‖u - v‖ ^ 2) ≤ 16 * u.im / b := by
      refine (Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h7)).trans ?_
      rw [h5, add_div, div_self h4.ne', add_sub_cancel_left, div_le_div_iff₀ h4 hb0]
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 * u.im by positivity)]
    rw [e, abs_of_nonneg (div_nonneg (Real.log_nonneg h7) zero_le_two)]
    have : 16 * u.im / b = 2 * (8 * u.im / b) := by ring
    linarith

/-- The cut stays at a distance from the real line under the flow. -/
theorem exists_im_fwdMap_cutSet (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hsub : cutSet p n ⊆ H \ fwdHull W t) :
    ∃ m > 0, ∀ w ∈ cutSet p n, m ≤ (fwdMap W t w).im := by
  obtain ⟨C₀, hC₀⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 ht
  have him : ∀ w ∈ cutSet p n, w.im - C₀ ≤ (fwdMap W t w).im := by
    intro w hw
    have h1 := hC₀ _ (FwdHolo.mapsTo_fwdMap hW ht (hsub hw))
    rw [RS.fwdMapInv_fwdMap hW hW0 ht (hsub hw)] at h1
    have h2 := (abs_im_le_norm (w - fwdMap W t w)).trans h1
    rw [sub_im] at h2
    linarith [(abs_le.1 h2).2]
  set S : Set ℂ := cutSet p n ∩ {w | w.im ≤ C₀ + 1} with hS
  have hSc : IsCompact S := by
    have hA : IsCompact (⋃ k ∈ Finset.range n, segment ℝ (p k) (p (k + 1))) :=
      (Finset.range n).isCompact_biUnion fun k _ => by
        rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
    have hB : IsCompact ((fun s : ℝ => p n + s * I) '' Icc 0 (C₀ + 1 - (p n).im)) :=
      isCompact_Icc.image (by fun_prop)
    refine (hA.union hB).of_isClosed_subset
      (isClosed_cutSet.inter (isClosed_le continuous_im continuous_const)) ?_
    rintro w ⟨h | ⟨s, hs, rfl⟩, hw⟩
    · exact Or.inl h
    refine Or.inr ⟨s, ⟨hs, ?_⟩, rfl⟩
    simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero] at hw
    linarith
  have hSU : S ⊆ H \ fwdHull W t := inter_subset_left.trans hsub
  have hcont : ContinuousOn (fun w => (fwdMap W t w).im) S :=
    continuous_im.comp_continuousOn
      ((FwdHolo.differentiableOn_fwdMap hW ht).continuousOn.mono hSU)
  obtain ⟨m, hm, hmS⟩ := hSc.exists_forall_le' hcont (a := 0)
    fun w hw => FwdHolo.mapsTo_fwdMap hW ht (hSU hw)
  refine ⟨min m 1, lt_min hm one_pos, fun w hw => ?_⟩
  rcases le_or_gt w.im (C₀ + 1) with h | h
  · exact (min_le_left _ _).trans (hmS w ⟨hw, h⟩)
  · exact (min_le_right _ _).trans (by linarith [him w hw])

/-- The branch plus the drift term is small where the flow is near the real line. -/
theorem abs_lineK_add_flowShift_lt (α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hsub : cutSet p n ⊆ H \ fwdHull W t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ H \ fwdHull W t, (fwdMap W t w).im < δ →
      |lineK α β p n w + flowShift α β W t (p 0) w| < ε := by
  have hz : p 0 ∈ H \ fwdHull W t := hsub (mem_cutSet_of_le (Nat.zero_le n))
  set z := p 0 with hzp
  set b := (fwdMap W t z).im with hb
  have hb0 : 0 < b := FwdHolo.mapsTo_fwdMap hW ht hz
  obtain ⟨m, hm, hmcut⟩ := exists_im_fwdMap_cutSet hW hW0 ht hsub
  set D := 2 * |α| + 8 * |β| + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ := min m (min (b / 2) (ε * b / D)) with hδ
  have hδ0 : 0 < δ := lt_min hm (lt_min (by positivity) (by positivity))
  have hδm : δ ≤ m := min_le_left _ _
  have hδb : δ ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε * b / D := (min_le_right _ _).trans (min_le_right _ _)
  set V : Set ℂ := fwdMapInv W t '' {u | 0 < u.im ∧ u.im < δ} with hV
  have hVmem : ∀ w, w ∈ V ↔ w ∈ H \ fwdHull W t ∧ (fwdMap W t w).im < δ := by
    intro w
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hu.1, ?_⟩
      rw [RS.fwdMap_fwdMapInv hW hW0 ht hu.1]; exact hu.2
    · rintro ⟨hw, h⟩
      exact ⟨fwdMap W t w, ⟨FwdHolo.mapsTo_fwdMap hW ht hw, h⟩,
        RS.fwdMapInv_fwdMap hW hW0 ht hw⟩
  have hVpc : IsPreconnected V := by
    have hconv : Convex ℝ {u : ℂ | 0 < u.im ∧ u.im < δ} :=
      (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt δ)
    refine hconv.isPreconnected.image _ ?_
    exact (RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn.mono fun u hu => hu.1
  have hVcut : ∀ w ∈ V, w ∉ cutSet p n := fun w hw h => by
    have h1 := ((hVmem w).1 hw).2
    exact absurd (hmcut w h) (not_le.2 (h1.trans_le hδm))
  have hVz : ∀ w ∈ V, w ≠ z := fun w hw h => by
    have h1 := ((hVmem w).1 hw).2
    rw [h, ← hb] at h1
    linarith
  set g : ℂ → ℝ := fun w => lineArg p n w + (quotLog W t z w).im
    + arg (fwdMap W t w - conj (fwdMap W t z)) with hg
  set P : ℂ → ℂ := fun w => (fwdMap W t w - fwdMap W t z)
    * (fwdMap W t w - conj (fwdMap W t z)) with hP
  have hPest : ∀ w ∈ V, 0 < (P w).re ∧ |arg (P w)| ≤ 2 * (fwdMap W t w).im / b ∧
      |Real.log ‖fwdMap W t w - conj (fwdMap W t z)‖
        - Real.log ‖fwdMap W t w - fwdMap W t z‖| ≤ 8 * (fwdMap W t w).im / b := by
    intro w hw
    obtain ⟨hwU, h⟩ := (hVmem w).1 hw
    exact near_real_estimates (v := fwdMap W t z) (FwdHolo.mapsTo_fwdMap hW ht hwU)
      (h.le.trans hδb)
  have hq := (quotLog_prop hW hW0 ht hz).1
  have hUo := FwdHolo.isOpen_compl_fwdHull hW ht
  have hfc : ∀ w ∈ H \ fwdHull W t, ContinuousAt (fwdMap W t) w := fun w hw =>
    (FwdHolo.hasDerivAt_fwdMap hW ht hw).continuousAt
  have hfz : 0 < (fwdMap W t z).im := hb0
  have hgc : ContinuousOn g V := by
    intro w hw
    have hwU := ((hVmem w).1 hw).1
    refine ContinuousAt.continuousWithinAt ?_
    refine (((harmonicAt_lineArg (hVcut w hw)).1.continuousAt).add ?_).add ?_
    · exact continuous_im.continuousAt.comp
        (hq.1.continuousOn.continuousAt (hUo.mem_nhds hwU))
    · exact (harmonicOnNhd_arg_sub_conj (c := fwdMap W t z) hW ht hfz w hwU).1.continuousAt
  have hPc : ContinuousOn (fun w => arg (P w)) V := by
    intro w hw
    have hwU := ((hVmem w).1 hw).1
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt P w :=
      ((hfc w hwU).sub continuousAt_const).mul ((hfc w hwU).sub continuousAt_const)
    exact (continuousAt_arg (Or.inl (hPest w hw).1)).comp h1
  set h : ℂ → ℝ := fun w => g w - arg (P w) with hh
  have hexp : ∀ w ∈ V, exp (h w * I) = 1 := by
    intro w hw
    have hwU := ((hVmem w).1 hw).1
    have hwz := hVz w hw
    have hfw : 0 < (fwdMap W t w).im := FwdHolo.mapsTo_fwdMap hW ht hwU
    have h1 : fwdMap W t w - fwdMap W t z ≠ 0 := by
      refine sub_ne_zero.2 fun e => hwz ?_
      have := congrArg (fwdMapInv W t) e
      rwa [RS.fwdMapInv_fwdMap hW hW0 ht hwU, RS.fwdMapInv_fwdMap hW hW0 ht hz] at this
    have h2 : fwdMap W t w - conj (fwdMap W t z) ≠ 0 := by
      intro e
      have := congrArg Complex.im e
      rw [sub_im, conj_im, zero_im] at this; linarith
    have hP0 : P w ≠ 0 := mul_ne_zero h1 h2
    have hg1 : exp (g w * I) = unitOf (P w) := by
      have e1 : exp (lineArg p n w * I) = unitOf (w - z) :=
        exp_lineArg fun k hk => ne_of_notMem_cutSet (hVcut w hw) hk
      have e2 : exp ((quotLog W t z w).im * I)
          = unitOf ((fwdMap W t w - fwdMap W t z) / (w - z)) := by
        rw [← unitOf_exp, hq.2.2 w hwU hwz]
      have e3 := exp_arg_mul_I' h2
      rw [hg]
      simp only
      rw [ofReal_add, ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add, e1, e2, e3,
        ← unitOf_mul, ← unitOf_mul, mul_div_cancel₀ _ (sub_ne_zero.2 hwz)]
    rw [hh]
    simp only
    rw [ofReal_sub, sub_mul, Complex.exp_sub, hg1, exp_arg_mul_I' hP0,
      div_self (unitOf_ne_zero hP0)]
  have hint : ∀ w ∈ V, ∃ k : ℤ, h w = k * (2 * π) := by
    intro w hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hexp w hw)
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simpa using this
  have hsmall : ∀ w ∈ V, |arg (P w)| ≤ 1 := fun w hw => by
    refine (hPest w hw).2.1.trans ?_
    rw [div_le_one hb0]
    linarith [((hVmem w).1 hw).2]
  -- a point of `V` far away
  have hfar : ∃ w₀ ∈ V, h w₀ = 0 := by
    obtain ⟨C₀, hC₀⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 ht
    set u : ℝ → ℂ := fun x => (x : ℂ) + (δ / 2 : ℝ) * I with hu
    have huim : ∀ x, (u x).im = δ / 2 := fun x => by simp [hu]
    have hure : ∀ x, (u x).re = x := fun x => by simp [hu]
    have huH : ∀ x, u x ∈ H := fun x => by
      show 0 < (u x).im
      rw [huim]; positivity
    set v : ℝ → ℂ := fun x => fwdMapInv W t (u x) with hv
    have hvV : ∀ x, v x ∈ V := fun x =>
      ⟨u x, ⟨huH x, by rw [huim]; linarith⟩, rfl⟩
    have hvre : Tendsto (fun x => (v x).re) atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_atTop_add_const_right _ (-C₀) tendsto_id)
      have h1 := (abs_re_le_norm (v x - u x)).trans (hC₀ _ (huH x))
      rw [sub_re, hure] at h1
      have := (abs_le.1 h1).1
      simp only [id]; linarith
    have hvim : ∀ᶠ x in atTop, |(v x).im| ≤ C₀ + δ / 2 := by
      refine Eventually.of_forall fun x => ?_
      have h1 := (abs_im_le_norm (v x - u x)).trans (hC₀ _ (huH x))
      rw [sub_im, huim] at h1
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2]
    have h1 := tendsto_lineArg hvre hvim p n
    have h2 : Tendsto (fun x => (quotLog W t z (v x)).im) atTop (𝓝 0) := by
      have hvc : Tendsto v atTop (cocompact ℂ ⊓ 𝓟 (H \ fwdHull W t)) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x =>
          ((hVmem _).1 (hvV x)).1)⟩
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun x => re_le_norm (v x)) hvre
      exact (continuous_im.tendsto' 0 0 zero_im).comp (hq.2.1.comp hvc)
    have h3 : Tendsto (fun x => arg (fwdMap W t (v x) - conj (fwdMap W t z))) atTop (𝓝 0) := by
      refine (tendsto_arg_ofReal_add ((δ / 2 : ℝ) * I - conj (fwdMap W t z))).congr fun x => ?_
      rw [hv]
      simp only
      rw [RS.fwdMap_fwdMapInv hW hW0 ht (huH x), hu]
      simp only
      rw [add_sub_assoc]
    have h4 : Tendsto (fun x => g (v x)) atTop (𝓝 0) := by
      have := (h1.add h2).add h3
      simp only [add_zero] at this
      exact this
    obtain ⟨x, hx⟩ := (Metric.tendsto_nhds.1 h4 1 one_pos).exists
    rw [Real.dist_eq, sub_zero] at hx
    refine ⟨v x, hvV x, ?_⟩
    obtain ⟨k, hk⟩ := hint _ (hvV x)
    have hlt : |h (v x)| < 2 * π := by
      have h5 := abs_sub (g (v x)) (arg (P (v x)))
      have h6 := hsmall _ (hvV x)
      have h7 := Real.pi_gt_three
      rw [hh]; simp only
      linarith
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have hk0 : |(k : ℝ)| < 1 := by
      by_contra hc
      exact absurd hlt (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hc)))
    have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk0)
    rw [hk, this]; simp
  have hzero : ∀ w ∈ V, h w = 0 := by
    intro w hw
    by_contra hne
    obtain ⟨w₀, hw₀, h0⟩ := hfar
    have hge : π ≤ |h w| := by
      obtain ⟨k, hk⟩ := hint w hw
      have hk0 : k ≠ 0 := fun e => hne (by rw [hk, e]; simp)
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
    have hhc : ContinuousOn (fun w => |h w|) V := (hgc.sub hPc).abs
    obtain ⟨c, hc, hcπ⟩ := hVpc.intermediate_value hw₀ hw hhc
      (show π ∈ Icc |h w₀| |h w| by rw [h0, abs_zero]; exact ⟨Real.pi_pos.le, hge⟩)
    obtain ⟨k, hk⟩ := hint c hc
    simp only at hcπ
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hcπ
    have h1 : (2 * |k| : ℤ) = 1 := by
      have h2 : (2 * |(k : ℝ)|) * π = 1 * π := by rw [one_mul]; linear_combination hcπ
      exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h2
    omega
  refine ⟨δ, hδ0, fun w hw hlt => ?_⟩
  have hwV : w ∈ V := (hVmem w).2 ⟨hw, hlt⟩
  have hwz := hVz w hwV
  have hre : (quotLog W t z w).re
      = Real.log ‖fwdMap W t w - fwdMap W t z‖ - Real.log ‖w - z‖ := by
    have h1 : fwdMap W t w - fwdMap W t z ≠ 0 := by
      refine sub_ne_zero.2 fun e => hwz ?_
      have := congrArg (fwdMapInv W t) e
      rwa [RS.fwdMapInv_fwdMap hW hW0 ht hw, RS.fwdMapInv_fwdMap hW hW0 ht hz] at this
    have h2 := congrArg (fun a : ℂ => Real.log ‖a‖) (hq.2.2 w hw hwz)
    simp only [Complex.norm_exp, Real.log_exp, norm_div] at h2
    rwa [Real.log_div (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 (sub_ne_zero.2 hwz))] at h2
  have e : lineK α β p n w + flowShift α β W t z w
      = -α * g w + β * (Real.log ‖fwdMap W t w - conj (fwdMap W t z)‖
        - Real.log ‖fwdMap W t w - fwdMap W t z‖) := by
    simp only [lineK, flowShift, hg, ← hzp, hre]
    ring
  have hfw : 0 < (fwdMap W t w).im := FwdHolo.mapsTo_fwdMap hW ht hw
  have hgP : g w = arg (P w) := sub_eq_zero.1 (hzero w hwV)
  have h1 : |g w| ≤ 2 * δ / b := by
    rw [hgP]
    exact (hPest w hwV).2.1.trans (by gcongr)
  have h2 : |Real.log ‖fwdMap W t w - conj (fwdMap W t z)‖
      - Real.log ‖fwdMap W t w - fwdMap W t z‖| ≤ 8 * δ / b :=
    (hPest w hwV).2.2.trans (by gcongr)
  rw [e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_neg]
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg α))
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg β))).trans_lt ?_
  have h3 : |α| * (2 * δ / b) + |β| * (8 * δ / b) = δ * (D - 1) / b := by
    rw [hD]; ring
  rw [h3, div_lt_iff₀ hb0]
  have h4 : δ * D ≤ ε * b := (le_div_iff₀ hD0).1 hδε
  nlinarith

/-! ### The drift term is bounded -/

theorem abs_lineArg_le (p : ℕ → ℂ) (n : ℕ) (w : ℂ) : |lineArg p n w| ≤ n * π + π + π / 2 := by
  have h1 : |∑ k ∈ Finset.range n, arg ((w - p k) / (w - p (k + 1)))| ≤ n * π := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => abs_arg_le_pi _).trans ?_
    simp
  have h2 := abs_arg_le_pi (I * (w - p n))
  have h3 : |π / 2| = π / 2 := abs_of_pos (by positivity)
  unfold lineArg
  refine (abs_sub _ _).trans ?_
  rw [h3]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) le_rfl

theorem exists_abs_flowShift_le (α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hsub : cutSet p n ⊆ H \ fwdHull W t) :
    ∃ B, ∀ w ∈ H \ fwdHull W t, |flowShift α β W t (p 0) w| ≤ B := by
  have hz : p 0 ∈ H \ fwdHull W t := hsub (mem_cutSet_of_le (Nat.zero_le n))
  set z := p 0 with hzp
  set b := (fwdMap W t z).im with hb
  have hb0 : 0 < b := FwdHolo.mapsTo_fwdMap hW ht hz
  have hz0 : 0 < z.im := hz.1
  obtain ⟨δ₀, hδ₀, hsmall⟩ := abs_lineK_add_flowShift_lt α β hW hW0 ht hsub one_pos
  set δ := min δ₀ (b / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (by positivity)
  have hUo := FwdHolo.isOpen_compl_fwdHull hW ht
  have hfzc : ContinuousAt (fwdMap W t) z := (FwdHolo.hasDerivAt_fwdMap hW ht hz).continuousAt
  -- near the real line, away from `z`
  have hnear : ∀ᶠ w in 𝓝 z, b / 2 < (fwdMap W t w).im :=
    (continuous_im.continuousAt.comp hfzc).eventually (lt_mem_nhds (show b / 2 < (fwdMap W t z).im by rw [← hb]; linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set B₁ : ℝ := 1 + (|α| * (π + (n * π + π + π / 2)) + |β| * (2 * z.im / ρ)) with hB₁
  have h1 : ∀ w ∈ H \ fwdHull W t, (fwdMap W t w).im < δ → |flowShift α β W t z w| ≤ B₁ := by
    intro w hw hlt
    have h2 := hsmall w hw (hlt.trans_le (min_le_left _ _))
    have hρw : ρ ≤ ‖w - z‖ := by
      by_contra hc
      have h3 := hball (y := w) (by rw [dist_eq_norm]; exact not_le.1 hc)
      have := hlt.trans_le (min_le_right _ _)
      linarith
    have hwz0 : 0 < ‖w - z‖ := hρ.trans_le hρw
    have hle : ‖w - z‖ ≤ ‖w - conj z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, conj_re, conj_im]
      nlinarith [mul_pos hw.1 hz0]
    have hge : ‖w - conj z‖ ≤ ‖w - z‖ + 2 * z.im := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub w z (conj z)
      have h4 : ‖z - conj z‖ = 2 * z.im := by
        rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hlog : |Real.log ‖w - conj z‖ - Real.log ‖w - z‖| ≤ 2 * z.im / ρ := by
      have h0 : 0 < ‖w - conj z‖ := hwz0.trans_le hle
      rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hwz0 hle)),
        ← Real.log_div h0.ne' hwz0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos h0 hwz0)).trans ?_
      rw [div_sub_one hwz0.ne', div_le_div_iff₀ hwz0 hρ]
      exact mul_le_mul (by linarith) hρw hρ.le (by positivity)
    have hk : |lineK α β p n w| ≤ |α| * (π + (n * π + π + π / 2)) + |β| * (2 * z.im / ρ) := by
      rw [lineK, ← hzp]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (add_le_add (abs_arg_le_pi _) (abs_lineArg_le p n w))) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    have h5 := abs_sub (lineK α β p n w + flowShift α β W t z w) (lineK α β p n w)
    rw [add_sub_cancel_left] at h5
    rw [hB₁]; linarith
  -- at infinity
  obtain ⟨C₀, hC₀⟩ := R18.exists_norm_fwdMapInv_sub_le hW hW0 ht
  set B₂ : ℝ := |α| + |β| + |α| * π + |α| * π + |β| * 1 with hB₂
  have h2 : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 (H \ fwdHull W t), |flowShift α β W t z w| ≤ B₂ := by
    have hq := (quotLog_prop hW hW0 ht hz).1.2.1
    have hq1 : ∀ᶠ w in cocompact ℂ ⊓ 𝓟 (H \ fwdHull W t), ‖quotLog W t z w‖ < 1 := by
      simpa using Metric.tendsto_nhds.1 hq 1 one_pos
    set A := ‖conj z‖ + 2 * (C₀ + ‖conj (fwdMap W t z) - conj z‖) with hA
    have hbig : ∀ᶠ w in cocompact ℂ, A + 1 < ‖w‖ :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop _
    filter_upwards [hq1, hbig.filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self (H \ fwdHull W t))] with w hw hwb hwU
    set a := ‖w - conj z‖ with ha
    set c := ‖fwdMap W t w - conj (fwdMap W t z)‖ with hc
    set d := C₀ + ‖conj (fwdMap W t z) - conj z‖ with hd
    have hd0 : ‖fwdMap W t w - w‖ ≤ C₀ := by
      have h3 := hC₀ _ (FwdHolo.mapsTo_fwdMap hW ht hwU)
      rwa [RS.fwdMapInv_fwdMap hW hW0 ht hwU, norm_sub_rev] at h3
    have hac : |c - a| ≤ d := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : fwdMap W t w - conj (fwdMap W t z) - (w - conj z)
          = (fwdMap W t w - w) - (conj (fwdMap W t z) - conj z) := by ring
      rw [e]
      exact (norm_sub_le _ _).trans (by rw [hd]; linarith)
    have hdn : 0 ≤ d := (abs_nonneg _).trans hac
    have haw : ‖w‖ - ‖conj z‖ ≤ a := norm_sub_norm_le _ _
    have ha2 : 2 * d + 1 ≤ a := by rw [hA] at hwb; linarith
    have ha0 : 0 < a := by linarith
    have hc1 : a - d ≤ c := by linarith [(abs_le.1 hac).1]
    have hc0 : 0 < c := by linarith
    have hlog : |Real.log c - Real.log a| ≤ 1 := by
      have h4 : Real.log c - Real.log a ≤ 1 := by
        rw [← Real.log_div hc0.ne' ha0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hc0 ha0)).trans ?_
        rw [div_sub_one ha0.ne', div_le_one ha0]
        linarith [(abs_le.1 hac).2]
      have h5 : Real.log a - Real.log c ≤ 1 := by
        rw [← Real.log_div ha0.ne' hc0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos ha0 hc0)).trans ?_
        rw [div_sub_one hc0.ne', div_le_one hc0]
        linarith [(abs_le.1 hac).1]
      rw [abs_le]; constructor <;> linarith
    have e : flowShift α β W t z w = -α * (quotLog W t z w).im + -β * (quotLog W t z w).re
        + -α * arg (fwdMap W t w - conj (fwdMap W t z)) + α * arg (w - conj z)
        + β * (Real.log c - Real.log a) := by
      rw [flowShift, ha, hc]; ring
    have key : ∀ (x y M : ℝ), |y| ≤ M → |x * y| ≤ |x| * M := fun x y M h => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have k1 := key (-α) _ 1 ((abs_im_le_norm (quotLog W t z w)).trans hw.le)
    have k2 := key (-β) _ 1 ((abs_re_le_norm (quotLog W t z w)).trans hw.le)
    have k3 := key (-α) _ π (abs_arg_le_pi (fwdMap W t w - conj (fwdMap W t z)))
    have k4 := key α _ π (abs_arg_le_pi (w - conj z))
    have k5 := key β _ 1 hlog
    rw [abs_neg, mul_one] at k1 k2
    rw [abs_neg] at k3
    rw [e, hB₂]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)) k4)) k5)
  obtain ⟨S, hS, hSsub⟩ := mem_cocompact.1 (mem_inf_principal.1 h2)
  -- the compact part
  have hF : IsCompact (S ∩ {w | w ∈ H \ fwdHull W t ∧ δ ≤ (fwdMap W t w).im}) :=
    hS.inter_right (isClosed_im_fwdMap_ge hW hW0 ht hδ0)
  have hcont : ContinuousOn (flowShift α β W t z)
      (S ∩ {w | w ∈ H \ fwdHull W t ∧ δ ≤ (fwdMap W t w).im}) := fun w hw =>
    (harmonicOnNhd_flowShift hW hW0 ht hz w hw.2.1).1.continuousAt.continuousWithinAt
  obtain ⟨B₃, hB₃⟩ := hF.exists_bound_of_continuousOn hcont
  refine ⟨max B₁ (max B₂ B₃), fun w hw => ?_⟩
  rcases lt_or_ge (fwdMap W t w).im δ with h | h
  · exact (h1 w hw h).trans (le_max_left _ _)
  by_cases hwS : w ∈ S
  · exact (hB₃ w ⟨hwS, hw, h⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hSsub hwS hw).trans ((le_max_left _ _).trans (le_max_right _ _))

/-! ### The identity -/

theorem exists_flowTest_testOf (α β : ℝ)
    (hp : ∀ k ≤ n, 0 < (p k).im) {C : Set ℂ} (hCp : Disjoint C (cutSet p n))
    (hull : ∀ w ∈ H, w ∉ H \ fwdHull W t → w ∈ C) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K)
    (hKC : ∀ w ∈ C, ∀ᶠ v in 𝓝 w, 0 ≤ v.im → K v = lineK α β p n v) :
    ∃ M R, FlowTest W t (testOf K) M R := by
  have hψc := continuous_testOf hK
  have hψs := hasCompactSupport_testOf hc
  obtain ⟨M, hM⟩ := hψs.exists_bound_of_continuous hψc
  obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.exists_norm_le
  refine ⟨M, max R 0, hψc, fun w => hM w, fun w hw => (hR w (subset_closure hw)).trans
    (le_max_left _ _), fun w hwH hw => ?_, le_max_right _ _⟩
  have hwC := hull w hwH hw
  have hwp : w ∉ cutSet p n := Set.disjoint_left.1 hCp hwC
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have heq : K =ᶠ[𝓝 w] lineK α β p n := by
    filter_upwards [hKC w hwC, hHo.mem_nhds hwH] with v hv hvH
    exact hv (le_of_lt hvH)
  have him : -(p 0).im < w.im := by
    have h1 := hp 0 (Nat.zero_le n)
    have h2 : 0 < w.im := hwH
    linarith
  have h0 := (harmonicAt_lineK α β hwp him).2.eq_of_nhds
  rw [testOf, (laplacian_congr_nhds heq).eq_of_nhds, h0]
  simp

/-- **The potential after the flow.** Off the hull, the Green potential of `testOf K` pushed by the
flow is `K` plus what the flow adds to the singular mean. -/
theorem flowPot_testOf (α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hp : ∀ k ≤ n, 0 < (p k).im) {C : Set ℂ} (hCp : Disjoint C (cutSet p n))
    (hull : ∀ w ∈ H, w ∉ H \ fwdHull W t → w ∈ C) (hK : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) (hodd : ∀ w, K (conj w) = -K w)
    (hKC : ∀ w ∈ C, ∀ᶠ v in 𝓝 w, 0 ≤ v.im → K v = lineK α β p n v)
    {w : ℂ} (hw : w ∈ H \ fwdHull W t) :
    flowPot W t (testOf K) w = K w + flowShift α β W t (p 0) w := by
  set U := H \ fwdHull W t with hU
  have hUo : IsOpen U := FwdHolo.isOpen_compl_fwdHull hW ht
  have hHm : MeasurableSet H := (isOpen_lt continuous_const continuous_im).measurableSet
  have hsub : cutSet p n ⊆ U := fun v hv => by
    by_contra h
    exact Set.disjoint_left.1 hCp (hull v (cutSet_subset_H hp v hv) h) hv
  have hz : p 0 ∈ U := hsub (mem_cutSet_of_le (Nat.zero_le n))
  obtain ⟨M, R, h⟩ := exists_flowTest_testOf α β hp hCp hull hK hc hKC
  set ψ := testOf K with hψ
  set A : ℂ → ℝ := fun w => ∫ y in H, (greenH (flowExt W t w) (flowExt W t y) - greenH w y) * ψ y
    with hA
  have hAeq : ∀ w ∈ U, A w = flowPot W t ψ w - K w := by
    intro w hw
    have h1 := integral_sub (integrable_flow_mul h hW ht hw) (integrable_plain_mul h hw.1)
    have h2 := setIntegral_greenH_testOf hK hc hodd w
    rw [← hψ] at h2
    rw [hA, flowPot, ← h2, ← h1]
    simp only [sub_mul]
  set F : ℂ → ℝ := fun w => flowPot W t ψ w - K w - flowShift α β W t (p 0) w with hF
  have hshift := harmonicOnNhd_flowShift (α := α) (β := β) hW hW0 ht hz
  have hFc : ContinuousOn F U :=
    ((continuousOn_flowPot h hW ht).sub hK.continuous.continuousOn).sub
      fun v hv => (hshift v hv).1.continuousAt.continuousWithinAt
  -- the mean value property
  have hmv : ∀ c s, 0 < s → closedBall c s ⊆ U → ∫ v, F v ∂circleUnif c s = F c := by
    intro c s hs hcs
    set μ := circleUnif c s with hμ
    have hsph : sphere c s ⊆ U := sphere_subset_closedBall.trans hcs
    have hc' : c ∈ U := hcs (mem_closedBall_self hs.le)
    have hmem : ∀ᵐ v ∂μ, v ∈ U :=
      (ae_circleUnif_mem_sphere c hs.le).mono fun v hv => hsph hv
    set G : ℂ → ℂ → ℝ :=
      fun v y => (greenH (flowExt W t v) (flowExt W t y) - greenH v y) * ψ y with hG
    have hGm : Measurable (Function.uncurry G) :=
      ((measurable_greenH_flow hW ht).sub measurable_greenH_plain).mul
        (h.cont.measurable.comp measurable_snd)
    have hdom : Integrable (fun q : ℂ × ℂ => kernDom M R q.1 q.2) (μ.prod (volume.restrict H)) := by
      have h1 : Integrable ((closedBall (0 : ℂ) R).indicator fun _ : ℂ => Real.log (1 + 2 * R))
          (volume.restrict H) :=
        ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const (hs := measure_closedBall_lt_top.ne))).restrict
      have h2 := h1.comp_snd μ
      have h3 := Integrable.convolution_integrand (ν := μ) (μ := (volume : Measure ℂ))
        (ContinuousLinearMap.mul ℝ ℝ) (integrable_const (1 : ℝ)) integrable_logBump
      have h4 : Integrable (fun q : ℂ × ℂ => logBump (q.2 - q.1)) (μ.prod volume) := by
        have := h3.swap
        simpa [Function.comp_def] using this
      have h5 : μ.prod (volume.restrict H) ≤ μ.prod volume :=
        Measure.prod_mono le_rfl Measure.restrict_le_self
      exact (h2.add (h4.mono_measure h5)).const_mul M
    have hne : ∀ᵐ q ∂μ.prod (volume.restrict H), q.1 ∈ U ∧ q.2 ∈ H ∧ q.1 ≠ q.2 := by
      have hm : MeasurableSet {q : ℂ × ℂ | q.1 ∈ U ∧ q.2 ∈ H ∧ q.1 ≠ q.2} :=
        (measurable_fst hUo.measurableSet).inter ((measurable_snd hHm).inter
          (measurableSet_eq_fun measurable_fst measurable_snd).compl)
      refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
      filter_upwards [hmem] with v hv
      filter_upwards [ae_ne_restrict_H v] with y hy
      exact ⟨hv, hy.1, hy.2.symm⟩
    have hGi : Integrable (Function.uncurry G) (μ.prod (volume.restrict H)) := by
      refine hdom.mono' hGm.aestronglyMeasurable ?_
      filter_upwards [hne] with q hq
      exact abs_flow_sub_le h hW ht hq.1 hq.2.1 hq.2.2
    have hswap := integral_integral_swap hGi
    have hinner : ∀ᵐ y ∂volume.restrict H, ∫ v, G v y ∂μ = G c y := by
      filter_upwards [ae_ne_restrict_H c] with y hy
      rcases eq_or_ne (ψ y) 0 with h0 | h0
      · simp [hG, h0]
      have hyU : y ∈ U := by
        by_contra hc0
        exact h0 (h.hull y hy.1 hc0)
      have e : ∫ v, G v y ∂μ = (∫ v, kernDiff W t y v ∂μ) * ψ y := by
        rw [← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [hmem, ae_circleUnif_ne c y hs] with v hv hvy
        rw [hG]
        simp only
        rw [greenH_flow_sub hW hW0 ht hv hyU hvy]
      rw [e, integral_circleUnif_harmonic hUo (harmonicOnNhd_kernDiff hW hW0 ht hyU) hs hcs, hG]
      simp only
      rw [greenH_flow_sub hW hW0 ht hc' hyU hy.2.symm]
    have hAint : Integrable A μ := hGi.integral_prod_left
    have hAmean : ∫ v, A v ∂μ = A c := hswap.trans (integral_congr_ae hinner)
    have hSint : Integrable (flowShift α β W t (p 0)) μ := by
      have h1 : IntegrableOn (flowShift α β W t (p 0)) (sphere c s) μ :=
        ContinuousOn.integrableOn_compact (isCompact_sphere c s) fun v hv =>
          (hshift v (hsph hv)).1.continuousAt.continuousWithinAt
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_circleUnif_mem_sphere c hs.le)]
        at h1
    have e : ∫ v, F v ∂μ = ∫ v, (A v - flowShift α β W t (p 0) v) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem] with v hv
      rw [hF, hAeq v hv]
    rw [e, integral_sub hAint hSint, hAmean, integral_circleUnif_harmonic hUo hshift hs hcs, hF,
      hAeq c hc']
  have hFh : HarmonicOnNhd F U := harmonicOnNhd_of_circleMean hUo hFc hmv
  -- bounded
  obtain ⟨B, hB⟩ := exists_abs_flowShift_le α β hW hW0 ht hsub
  have hAbd : ∀ v ∈ U, |A v| ≤ ∫ y, kernDom M R 0 y := by
    intro v hv
    have h1 : ‖A v‖ ≤ ∫ y in H, kernDom M R v y := by
      refine norm_integral_le_of_norm_le (integrable_kernDom M R v).integrableOn ?_
      filter_upwards [ae_ne_restrict_H v] with y hy
      exact abs_flow_sub_le h hW ht hv hy.1 hy.2.symm
    refine h1.trans (le_trans ?_ (integral_kernDom M R v).le)
    exact setIntegral_le_integral (integrable_kernDom M R v)
      (ae_of_all _ fun y => kernDom_nonneg h v y)
  have hFbd : ∀ v ∈ U, |F v| ≤ (∫ y, kernDom M R 0 y) + B := by
    intro v hv
    have e : F v = A v - flowShift α β W t (p 0) v := by rw [hF, hAeq v hv]
    rw [e]
    exact (abs_sub _ _).trans (add_le_add (hAbd v hv) (hB v hv))
  -- zero at the boundary
  have hbd : ∀ q ∈ closure U, q ∉ U → Tendsto F (𝓝[U] q) (𝓝 0) := by
    intro q hq hqU
    have him := tendsto_im_fwdMap_boundary hW hW0 ht hqU
    have h1 : Tendsto (flowPot W t ψ) (𝓝[U] q) (𝓝 0) := tendsto_flowPot_boundary h hW ht him
    have h2 : Tendsto (fun v => lineK α β p n v + flowShift α β W t (p 0) v) (𝓝[U] q) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hlt⟩ := abs_lineK_add_flowShift_lt α β hW hW0 ht hsub hε
      filter_upwards [(Metric.tendsto_nhds.1 him δ hδ), self_mem_nhdsWithin] with v hv hvU
      rw [Real.dist_eq, sub_zero] at hv ⊢
      exact hlt v hvU ((le_abs_self _).trans_lt hv)
    have h3 : Tendsto (fun v => K v - lineK α β p n v) (𝓝[U] q) (𝓝 0) := by
      by_cases hqC : q ∈ C
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hKC q hqC), self_mem_nhdsWithin] with v hv hvU
        have h0 : 0 ≤ v.im := le_of_lt hvU.1
        rw [hv h0, sub_self]
      have hq0 : q.im = 0 := by
        have h1 : 0 ≤ q.im :=
          closure_minimal (fun v (hv : v ∈ U) => show 0 ≤ v.im from le_of_lt hv.1)
            (isClosed_le continuous_const continuous_im) hq
        rcases h1.lt_or_eq with h0 | h0
        · exact absurd (hull q h0 hqU) hqC
        · exact h0.symm
      have hqr : q = (q.re : ℂ) := Complex.ext rfl (by simp [hq0])
      have hK0 : K q = 0 := by
        have h1 := hodd q
        rw [conj_eq_iff_im.2 hq0] at h1
        linarith
      have hL0 : lineK α β p n q = 0 := by rw [hqr]; exact lineK_ofReal α β hp _
      have hqp : q ∉ cutSet p n := fun hc0 => by
        have h1 : 0 < q.im := cutSet_subset_H hp q hc0
        linarith
      have him0 : -(p 0).im < q.im := by
        have := hp 0 (Nat.zero_le n)
        linarith
      have hLc := (contDiffAt_lineK α β hqp him0).continuousAt
      have h4 := (hK.continuous.continuousAt.sub hLc).tendsto
      simp only [Pi.sub_apply, hK0, hL0, sub_self] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h4 := (h1.sub h3).sub h2
    simp only [sub_zero] at h4
    refine h4.congr fun v => ?_
    rw [hF]
    simp only
    ring
  have hUH : U ⊆ H := sdiff_subset
  have hle : ∀ G : ℂ → ℝ, HarmonicOnNhd G U → (∀ v ∈ U, |G v| ≤ (∫ y, kernDom M R 0 y) + B) →
      (∀ q ∈ closure U, q ∉ U → Tendsto G (𝓝[U] q) (𝓝 0)) → ∀ v ∈ U, G v ≤ 0 := by
    intro G hG hGb hG0
    refine le_zero_of_harmonicOnNhd_of_subset_H hUo hUH hG ⟨(∫ y, kernDom M R 0 y) + B, ?_⟩
      fun q hq hqU ε hε => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (le_abs_self _).trans (hGb v hv)
    · exact ((hG0 q hq hqU).eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h
  have h1 := hle F hFh hFbd hbd w hw
  have h2 := hle (-F) hFh.neg (fun v hv => by rw [Pi.neg_apply, abs_neg]; exact hFbd v hv)
    (fun q hq hqU => by
      have h := (hbd q hq hqU).neg
      rw [neg_zero] at h
      exact h) w hw
  have h3 : F w = 0 := le_antisymm h1 (by simpa using h2)
  rw [hF] at h3
  simp only at h3
  linarith

end IGBlueprint.PrintedIV
