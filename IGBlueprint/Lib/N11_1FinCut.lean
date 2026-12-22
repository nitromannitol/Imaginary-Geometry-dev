import IGBlueprint.Lib.N11_1FinPt

/-! # Node 11.1: the cutoff of a gated map

A cutoff in the horizontal coordinate of the rectangles, moved by the map, is a cutoff in the sense of
`Cut`. The result is a trace bound for the excess covariance in the rectangles (`gate_trace`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open InteractingSLE.LocalSets (energyC norm_gradFeat_sq_eq_energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-- The horizontal cutoffs: `θ` vanishes off the compact set `A₂ ⊆ A`. -/
structure HCut (A A₂ : Set ℝ) (θ : ℝ → ℝ) (L : ℝ) : Prop where
  compact : IsCompact A₂
  sub : A₂ ⊆ A
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ
  le : ∀ x, |θ x| ≤ 1
  zero : ∀ x ∉ A₂, θ x = 0
  slope : ∀ x, |deriv θ x| ≤ L

variable {A A₂ : Set ℝ} {h : ℝ} {F : ℂ → ℂ} {D V : Set ℂ} {θ : ℝ → ℝ} {L : ℝ}

/-- The image of a relatively closed vertical box is relatively closed. -/
theorem Gated.closed_image (H : Gated A h F D) (hD : IsOpen D) (hA₂ : IsCompact A₂)
    (hs : A₂ ⊆ A) {w : ℂ} (hw : w ∈ D) (hw' : w ∉ F '' box A₂ 0 h) :
    ∀ᶠ v in 𝓝 w, v ∉ F '' box A₂ 0 h := by
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hD.mem_nhds hw)
  have hK : IsCompact (A₂ ×ℂ Icc 0 h) := hA₂.reProdIm isCompact_Icc
  have key : ∀ᶠ v in 𝓝 w, ∀ z ∈ A₂ ×ℂ Icc 0 h, z ∈ box A 0 h → F z ≠ v := by
    refine hK.eventually_forall_of_forall_eventually (P := fun v z => z ∈ box A 0 h → F z ≠ v)
      fun z hz => ?_
    rw [nhds_prod_eq]
    rw [Complex.mem_reProdIm] at hz
    by_cases hb : z ∈ box A 0 h
    · have hne : F z ≠ w := fun e => hw' ⟨z, ⟨hz.1, hb.2⟩, e⟩
      obtain ⟨O₁, O₂, h1, h2, h3, h4, h5⟩ := t2_separation hne
      have hc : ContinuousAt F z := (H.diff.differentiableAt (H.isOpen.mem_nhds hb)).continuousAt
      filter_upwards [prod_mem_prod (h2.mem_nhds h4) (hc.preimage_mem_nhds (h1.mem_nhds h3))]
        with p hp _ e
      exact disjoint_left.1 h5 hp.2 (by rw [e]; exact hp.1)
    · have hr' : z.im = 0 ∨ z.im = h := by
        by_contra hcon
        push Not at hcon
        exact hb ⟨hs hz.1, lt_of_le_of_ne hz.2.1 hcon.1.symm, lt_of_le_of_ne hz.2.2 hcon.2⟩
      have h1 := H.rail z (hs hz.1) hr' _ hrD (isCompact_closedBall w r)
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [prod_mem_prod (Metric.closedBall_mem_nhds w hr) h1] with p hp hpb e
      exact hp.2 hpb (by rw [e]; exact hp.1)
  filter_upwards [key] with v hv
  rintro ⟨z, hz, rfl⟩
  exact hv z (by rw [Complex.mem_reProdIm]; exact ⟨hz.1, Ioo_subset_Icc_self hz.2⟩)
    ⟨hs hz.1, hz.2⟩ rfl

open Classical in
/-- The cutoff moved by the map. -/
def cutF (A : Set ℝ) (h : ℝ) (F : ℂ → ℂ) (θ : ℝ → ℝ) (w : ℂ) : ℝ :=
  if w ∈ F '' box A 0 h then θ (invFunOn F (box A 0 h) w).re else 0

theorem cutF_apply (H : Gated A h F D) {z : ℂ} (hz : z ∈ box A 0 h) :
    cutF A h F θ (F z) = θ z.re := by
  rw [cutF, ite_eq_left (mem_image_of_mem F hz), H.inj.leftInvOn_invFunOn hz]

theorem cutF_abs (hc : HCut A A₂ θ L) (w : ℂ) : |cutF A h F θ w| ≤ 1 := by
  unfold cutF
  split_ifs
  · exact hc.le _
  · simp

theorem cutF_zero (hc : HCut A A₂ θ L) {w : ℂ} (hw : w ∉ F '' box A₂ 0 h) :
    cutF A h F θ w = 0 := by
  unfold cutF
  split_ifs with hb
  · refine hc.zero _ fun hm => hw ?_
    have h1 := invFunOn_mem hb
    exact ⟨_, ⟨hm, h1.2⟩, invFunOn_eq hb⟩
  · rfl

theorem cutF_smooth (H : Gated A h F D) (hD : IsOpen D) (hc : HCut A A₂ θ L) {w : ℂ}
    (hw : w ∈ D) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutF A h F θ) w := by
  by_cases hb : w ∈ F '' box A₂ 0 h
  · have hbA : w ∈ F '' box A 0 h := image_mono (box_mono hc.sub 0 h) hb
    have hconf := H.conf H.isOpen subset_rfl
    set G := (CA.univalentOPH H.isOpen H.diff H.inj).symm with hG
    have hGc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G w :=
      (isConformalOnto_symm hconf).contDiffOn.contDiffAt (hconf.isOpen_target.mem_nhds hbA)
    have hre : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.re := Complex.reCLM.contDiff
    refine ((hc.smooth.comp hre).contDiffAt.comp w hGc).congr_of_eventuallyEq ?_
    filter_upwards [hconf.isOpen_target.mem_nhds hbA] with v hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [cutF_apply H hz]
    simp only [comp_apply]
    rw [hG, CA.univalentOPH_symm_apply_apply H.isOpen H.diff H.inj hz]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [H.closed_image hD hc.compact hc.sub hw hb] with v hv
    exact cutF_zero hc hv

theorem cutF_fderiv_zero (H : Gated A h F D) (hD : IsOpen D) (hc : HCut A A₂ θ L) {w : ℂ}
    (hw : w ∈ D) (hb : w ∉ F '' box A₂ 0 h) : fderiv ℝ (cutF A h F θ) w = 0 := by
  have h1 : cutF A h F θ =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [H.closed_image hD hc.compact hc.sub hw hb] with v hv
    exact cutF_zero hc hv
  rw [h1.fderiv_eq]
  simp

/-- The energy density of the cutoff in the rectangle. -/
theorem cutF_fderiv (H : Gated A h F D) (hD : IsOpen D) (hc : HCut A A₂ θ L) {z : ℂ}
    (hz : z ∈ box A 0 h) :
    ‖deriv F z‖ ^ 2 * ‖fderiv ℝ (cutF A h F θ) (F z)‖ ^ 2 = deriv θ z.re ^ 2 := by
  rw [← norm_fderiv_sq_comp_holo (H.diff.differentiableAt (H.isOpen.mem_nhds hz))
    ((cutF_smooth H hD hc (H.maps hz)).differentiableAt (by simp))]
  have h1 : cutF A h F θ ∘ F =ᶠ[𝓝 z] θ ∘ Complex.re := by
    filter_upwards [H.isOpen.mem_nhds hz] with v hv
    exact cutF_apply H hv
  have h2 : HasFDerivAt (θ ∘ Complex.re) ((deriv θ z.re) • Complex.reCLM) z := by
    have h3 : HasDerivAt θ (deriv θ z.re) z.re :=
      (hc.smooth.differentiable (by simp) _).hasDerivAt
    exact h3.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  rw [h1.fderiv_eq, h2.fderiv, norm_smul, Complex.reCLM_norm, mul_one, Real.norm_eq_abs, sq_abs]

/-- Change of variables for the weight `|∇χ|²`. -/
theorem cutF_lintegral (H : Gated A h F D) (hD : IsOpen D) (hc : HCut A A₂ θ L) (hV : IsOpen V)
    (hVD : V ⊆ D) (hFV : F '' box A₂ 0 h ⊆ V) (u : ℂ → ℝ) :
    ∫⁻ w in V, ENNReal.ofReal (‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * u w) =
      ∫⁻ z in box A₂ 0 h, ENNReal.ofReal (deriv θ z.re ^ 2 * u (F z)) := by
  have hbm : MeasurableSet (box A₂ 0 h) :=
    (hc.compact.measurableSet.preimage Complex.measurable_re).inter
      (measurableSet_Ioo.preimage Complex.measurable_im)
  have hbA := box_mono hc.sub 0 h
  have him : MeasurableSet (F '' box A₂ 0 h) :=
    hbm.image_of_continuousOn_injOn (H.diff.continuousOn.mono hbA) (H.inj.mono hbA)
  have h1 : ∫⁻ w in V, ENNReal.ofReal (‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * u w) =
      ∫⁻ w in F '' box A₂ 0 h, ENNReal.ofReal (‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * u w) := by
    rw [← lintegral_indicator hV.measurableSet, ← lintegral_indicator him]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ F '' box A₂ 0 h
    · rw [indicator_of_mem (hFV hw), indicator_of_mem hw]
    · rw [indicator_of_notMem hw]
      by_cases hwV : w ∈ V
      · rw [indicator_of_mem hwV, cutF_fderiv_zero H hD hc (hVD hwV) hw]
        simp
      · rw [indicator_of_notMem hwV]
  rw [h1, lintegral_comp_holo H.isOpen H.diff H.inj (H.conf H.isOpen subset_rfl).deriv_ne hbm hbA]
  refine setLIntegral_congr_fun hbm fun z hz => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc, cutF_fderiv H hD hc (hbA hz)]

theorem cutF_cut (H : Gated A h F D) (hD : IsOpen D) (hc : HCut A A₂ θ L) (hV : IsOpen V)
    (hVD : V ⊆ D) (hFV : F '' box A₂ 0 h ⊆ V) :
    Cut D V (cutF A h F θ) (L ^ 2 * (h ^ 2 * (2 * Real.pi))) where
  le := cutF_abs hc
  diff := fun z hz => (cutF_smooth H hD hc hz).differentiableAt (by simp)
  mem := fun f hf => by
    have hzero : ∀ w ∉ tsupport f, cutF A h F θ w * f w = 0 := fun w hw => by
      rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
    have hts : tsupport (fun w => cutF A h F θ w * f w) ⊆ tsupport f := by
      refine closure_minimal (fun w hw => ?_) (isClosed_tsupport f)
      by_contra hcon
      exact hw (hzero w hcon)
    refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hf.2.1.mono' (fun w hw => ?_), fun w hw => ?_⟩
    · by_cases hw : w ∈ tsupport f
      · exact (cutF_smooth H hD hc (hf.2.2 hw)).mul hf.1.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hw] with v hv
        exact hzero v hv
    · by_contra hcon
      exact hw (hzero w hcon)
    · by_contra hcon
      have hwD : w ∈ D := hf.2.2 (hts hw)
      have h1 := H.closed_image hD hc.compact hc.sub hwD fun hb => hcon (hFV hb)
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
      filter_upwards [h1] with v hv
      simp only [Pi.zero_apply]
      rw [cutF_zero hc hv, zero_mul]
  off := fun z hz hzV => cutF_fderiv_zero H hD hc hz fun hb => hzV (hFV hb)
  nonneg := by positivity
  bound := fun f hf => by
    rw [cutF_lintegral H hD hc hV hVD hFV fun w => f w ^ 2]
    have hbA := box_mono hc.sub 0 h
    have h1 := H.box_sq hf hc.compact.measurableSet hc.sub H.pos.le (Or.inl rfl)
    rw [sub_zero] at h1
    have hL : ∀ x, deriv θ x ^ 2 ≤ L ^ 2 := fun x => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope x) 2
    have hbm : MeasurableSet (box A₂ 0 h) :=
      (hc.compact.measurableSet.preimage Complex.measurable_re).inter
        (measurableSet_Ioo.preimage Complex.measurable_im)
    calc ∫⁻ z in box A₂ 0 h, ENNReal.ofReal (deriv θ z.re ^ 2 * f (F z) ^ 2)
        ≤ ∫⁻ z in box A₂ 0 h, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (pull A h F f z ^ 2) := by
          refine setLIntegral_mono' hbm fun z hz => ?_
          rw [pull_eq (hbA hz), ← ENNReal.ofReal_mul (sq_nonneg L)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hL _) (sq_nonneg _))
      _ = ENNReal.ofReal (L ^ 2) * ∫⁻ z in box A₂ 0 h, ENNReal.ofReal (pull A h F f z ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (h ^ 2) *
            ENNReal.ofReal (2 * Real.pi * energyC f)) := by
          gcongr
          exact h1.trans (mul_le_mul_right (H.energy_le hf hbA) _)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

theorem measurableSet_box {B : Set ℝ} (hB : MeasurableSet B) (p q : ℝ) :
    MeasurableSet (box B p q) :=
  (hB.preimage Complex.measurable_re).inter (measurableSet_Ioo.preimage Complex.measurable_im)

/-- **The excess covariance in the rectangles.** -/
theorem gate_trace (H : Gated A h F D) (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H)
    (hc : HCut A A₂ θ L) (hV : IsOpen V) (hVD : V ⊆ D) (hFV : F '' box A₂ 0 h ⊆ V)
    {μ : ℂ → ℝ} (hμ0 : ∀ z, 0 ≤ μ z) (hμm : Measurable μ) {B : ℝ} (hμB : ∀ z, μ z ≤ B)
    (hμ : ∀ e ∈ Perp D V, ∀ g, Rep D V e g → ∀ z ∈ box A₂ 0 h, g (F z) ^ 2 ≤ μ z * ‖e‖ ^ 2)
    {A₁ : Set ℝ} (hA₁ : A₁ ⊆ A) (h1 : ∀ x ∈ A₁, θ x = 1) {r : ℕ}
    (Φ : Fin r → TestOn upperHalfPlaneOpens) (hs : ∀ i z, Φ i z ≠ 0 → z ∈ F '' box A₁ 0 h)
    (ho : ∀ i j, zeroGFFTestCov V (Φ i) (Φ j) = if i = j then 1 else 0) :
    ∑ i, (zeroGFFTestCov D (Φ i) (Φ i) - zeroGFFTestCov V (Φ i) (Φ i)) ≤
      (2 * Real.pi)⁻¹ * ∫ z in box A₂ 0 h, deriv θ z.re ^ 2 * μ z := by
  set G := invFunOn F (box A 0 h) with hG
  have hbA := box_mono hc.sub 0 h
  have hbm := measurableSet_box hc.compact.measurableSet 0 h
  have hdm : Measurable fun z : ℂ => deriv θ z.re ^ 2 * μ z :=
    (((measurable_deriv θ).comp Complex.measurable_re).pow_const 2).mul hμm
  have hL : ∀ x, deriv θ x ^ 2 ≤ L ^ 2 := fun x => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc.slope x) 2
  have hfin : volume (box A₂ 0 h) ≠ ⊤ := by
    have hK : IsCompact (A₂ ×ℂ Icc 0 h) := hc.compact.reProdIm isCompact_Icc
    refine ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono fun z hz => ?_)
    rw [Complex.mem_reProdIm]
    exact ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hi2 : IntegrableOn (fun z : ℂ => deriv θ z.re ^ 2 * μ z) (box A₂ 0 h) := by
    refine Measure.integrableOn_of_bounded hfin hdm.aestronglyMeasurable (M := L ^ 2 * B)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hμ0 z))]
    exact mul_le_mul (hL _) (hμB z) (hμ0 z) (sq_nonneg _)
  -- the weight in the image
  have hGF : ∀ z ∈ box A 0 h, G (F z) = z := fun z hz => H.inj.leftInvOn_invFunOn hz
  have hli : ∫⁻ w in V, ENNReal.ofReal (‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * μ (G w)) =
      ∫⁻ z in box A₂ 0 h, ENNReal.ofReal (deriv θ z.re ^ 2 * μ z) := by
    rw [cutF_lintegral H hD hc hV hVD hFV fun w => μ (G w)]
    exact setLIntegral_congr_fun hbm fun z hz => by rw [hGF z (hbA hz)]
  have hnn : ∀ w, 0 ≤ ‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * μ (G w) := fun w =>
    mul_nonneg (sq_nonneg _) (hμ0 _)
  have him : MeasurableSet (F '' box A₂ 0 h) :=
    hbm.image_of_continuousOn_injOn (H.diff.continuousOn.mono hbA) (H.inj.mono hbA)
  -- measurability of the weight on `V`
  have hmeas : AEStronglyMeasurable (fun w => ‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * μ (G w))
      (volume.restrict V) := by
    have hconf := H.conf H.isOpen subset_rfl
    have himA : MeasurableSet (F '' box A 0 h) := hconf.isOpen_target.measurableSet
    set G' := (CA.univalentOPH H.isOpen H.diff H.inj).symm
    have hG'm : Measurable ((F '' box A 0 h).indicator G') := by
      classical
      have hco : ContinuousOn G' (F '' box A 0 h) := (isConformalOnto_symm hconf).diffOn.continuousOn
      have := hco.measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const himA
      exact this
    have hgm : Measurable ((F '' box A 0 h).indicator fun w => μ (G w)) := by
      have he : ((F '' box A 0 h).indicator fun w => μ (G w)) =
          (F '' box A 0 h).indicator fun w => μ ((F '' box A 0 h).indicator G' w) := by
        funext w
        by_cases hw : w ∈ F '' box A 0 h
        · rw [indicator_of_mem hw, indicator_of_mem hw, indicator_of_mem hw]
          obtain ⟨z, hz, rfl⟩ := hw
          rw [hGF z hz, CA.univalentOPH_symm_apply_apply H.isOpen H.diff H.inj hz]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw]
      rw [he]
      exact (hμm.comp hG'm).indicator himA
    have hall : Measurable fun w => ‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 *
        (F '' box A 0 h).indicator (fun w => μ (G w)) w :=
      ((measurable_fderiv ℝ _).norm.pow_const 2).mul hgm
    refine hall.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hV.measurableSet] with w hw
    by_cases hb : w ∈ F '' box A 0 h
    · rw [indicator_of_mem hb]
    · rw [cutF_fderiv_zero H hD hc (hVD hw) fun hb' => hb (image_mono hbA hb')]
      simp
  have hint : IntegrableOn (fun w => ‖fderiv ℝ (cutF A h F θ) w‖ ^ 2 * μ (G w)) V := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hli,
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hμ0 z))]
    exact ENNReal.ofReal_lt_top
  refine (trace_le hD hDH hV hVD (cutF_cut H hD hc hV hVD hFV) (m := fun w => μ (G w))
    (fun w => hμ0 _) hint ?_ Φ ?_ ho).trans_eq ?_
  · intro e he g hg w hw hne
    by_cases hb : w ∈ F '' box A₂ 0 h
    · obtain ⟨z, hz, rfl⟩ := hb
      rw [hGF z (hbA hz)]
      exact hμ e he g hg z hz
    · exact absurd (cutF_fderiv_zero H hD hc (hVD hw) hb) hne
  · intro i w hw
    obtain ⟨z, hz, rfl⟩ := hs i w hw
    rw [cutF_apply H (box_mono hA₁ 0 h hz), h1 _ hz.1]
  · congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas, hli,
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hμ0 z)),
      ENNReal.toReal_ofReal (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hμ0 z))]

end IGBlueprint.Lib.N11_1FinCov
