import IGBlueprint.Lib.PrintedR4ATilt

/-!
# The energy of a window test function under the flow

The energy of a test function off the hull decreases at the rate of the square of its pairing with
`Im (1/f_s)`. For the test function of a window the same energy is the pairing with the shift of the
singular mean, whose derivative is explicit. Comparing the two bounds the loss of energy by the
logarithm of the loss of height of the singular point.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real

namespace IGBlueprint.PrintedIV.R4A

variable {W : ℝ → ℝ} {t : ℝ} {x y z : ℂ} {ψ : ℂ → ℝ}

/-! ### The flow along the time -/

theorem im_fwdMap_pos (hW : Continuous W) (hz : z ∈ QuantumZipper.H \ fwdHull W t) {s : ℝ}
    (hs : s ∈ Icc 0 t) : 0 < (fwdMap W s z).im :=
  FwdHolo.mapsTo_fwdMap hW hs.1 (mem_compl_fwdHull_mono hs.2 hz)

theorem continuousOn_inv_fwdMap (hW : Continuous W) (ht : 0 ≤ t)
    (hz : z ∈ QuantumZipper.H \ fwdHull W t) :
    ContinuousOn (fun s => (fwdMap W s z)⁻¹) (Icc 0 t) :=
  (FwdHolo.continuousOn_fwdMap_time hW ht hz).inv₀ fun _ hs => (fwdMap_integral_eq hW ht hz hs).1

theorem fwdMap_time_zero (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ QuantumZipper.H \ fwdHull W t) : fwdMap W 0 z = z := by
  rw [(fwdMap_integral_eq hW ht hz ⟨le_rfl, ht⟩).2]
  simp [hW0]

/-- The logarithm of `f_s x - conj (f_s y)`. -/
theorem log_sub_conj_eq (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hx : x ∈ QuantumZipper.H \ fwdHull W t) (hy : y ∈ QuantumZipper.H \ fwdHull W t) :
    Complex.log (fwdMap W t x - conj (fwdMap W t y)) - Complex.log (x - conj y)
      = ∫ s in (0 : ℝ)..t, -2 * ((fwdMap W s x)⁻¹ * conj ((fwdMap W s y)⁻¹)) := by
  set a : ℝ → ℂ := fun s => (fwdMap W s x)⁻¹ with ha
  set b : ℝ → ℂ := fun s => (fwdMap W s y)⁻¹ with hb
  have hac : ContinuousOn a (Icc 0 t) := continuousOn_inv_fwdMap hW ht hx
  have hbc : ContinuousOn b (Icc 0 t) := continuousOn_inv_fwdMap hW ht hy
  set G : ℝ → ℂ := fun s => fwdMap W s x - conj (fwdMap W s y) with hG
  have hGc : ContinuousOn G (Icc 0 t) :=
    (FwdHolo.continuousOn_fwdMap_time hW ht hx).sub
      (continuous_conj.comp_continuousOn (FwdHolo.continuousOn_fwdMap_time hW ht hy))
  have hGim : ∀ s ∈ Icc 0 t, 0 < (G s).im := by
    intro s hs
    have h1 := im_fwdMap_pos hW hx hs
    have h2 := im_fwdMap_pos hW hy hs
    simp only [hG, sub_im, conj_im]
    linarith
  set g : ℝ → ℂ := fun s => 2 * a s - 2 * conj (b s) with hg
  have hgc : ContinuousOn g (Icc 0 t) :=
    (continuousOn_const.mul hac).sub
      (continuousOn_const.mul (continuous_conj.comp_continuousOn hbc))
  have hGint : ∀ s ∈ Icc 0 t, G s = x - conj y + ∫ q in (0 : ℝ)..s, g q := by
    intro s hs
    have hsub : uIcc 0 s ⊆ Icc 0 t := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have i1 : IntervalIntegrable (fun q => 2 * a q) volume 0 s :=
      ((continuousOn_const.mul hac).mono hsub).intervalIntegrable
    have i2 : IntervalIntegrable (fun q => 2 * conj (b q)) volume 0 s :=
      ((continuousOn_const.mul (continuous_conj.comp_continuousOn hbc)).mono hsub).intervalIntegrable
    have e1 : ∫ q in (0 : ℝ)..s, 2 * a q = ∫ q in (0 : ℝ)..s, 2 / fwdMap W q x := rfl
    have e2 : ∫ q in (0 : ℝ)..s, 2 * conj (b q)
        = conj (∫ q in (0 : ℝ)..s, 2 / fwdMap W q y) := by
      rw [← intervalIntegral.intervalIntegral_conj]
      refine intervalIntegral.integral_congr fun q _ => ?_
      simp [hb, div_eq_mul_inv, map_ofNat]
    simp only [hg]
    rw [intervalIntegral.integral_sub i1 i2, e1, e2]
    simp only [hG]
    rw [(fwdMap_integral_eq hW ht hx hs).2, (fwdMap_integral_eq hW ht hy hs).2]
    simp only [map_add, map_sub, conj_ofReal]
    ring
  have hG0 : G 0 = x - conj y := by
    rw [hGint 0 ⟨le_rfl, ht⟩, intervalIntegral.integral_same, add_zero]
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun q => Complex.log (G q))
      (-2 * (a s * conj (b s))) s := by
    intro s hs
    have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hg1 : HasDerivAt (fun q => x - conj y + ∫ r in (0 : ℝ)..q, g r) (g s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).const_add _
      · refine (hgc.mono ?_).intervalIntegrable
        rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
      · exact (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      · exact hgc.continuousAt hnhds
    have hG1 : HasDerivAt G (g s) s :=
      hg1.congr_of_eventuallyEq (mem_of_superset hnhds fun q hq => hGint q hq)
    have h := hG1.clog_real (Or.inr (hGim s hsI).ne')
    refine h.congr_deriv ?_
    have hfx : fwdMap W s x ≠ 0 := (fwdMap_integral_eq hW ht hx hsI).1
    have hfy : conj (fwdMap W s y) ≠ 0 :=
      (map_ne_zero _).2 (fwdMap_integral_eq hW ht hy hsI).1
    have hG0' : G s ≠ 0 := fun h0 => (hGim s hsI).ne' (by rw [h0, zero_im])
    have e : g s = -2 * (a s * conj (b s)) * G s := by
      simp only [hg, ha, hb, hG, map_inv₀]
      field_simp
      ring
    rw [e, mul_div_cancel_right₀ _ hG0']
  have hLc : ContinuousOn (fun q => Complex.log (G q)) (Icc 0 t) :=
    hGc.clog fun s hs => Or.inr (hGim s hs).ne'
  have hic : ContinuousOn (fun s => -2 * (a s * conj (b s))) (Icc 0 t) :=
    continuousOn_const.mul (hac.mul (continuous_conj.comp_continuousOn hbc))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hLc hderiv
    (hic.intervalIntegrable_of_Icc ht)
  have hGt : G t = fwdMap W t x - conj (fwdMap W t y) := rfl
  rw [hGt, hG0] at h
  exact h.symm

/-- The change of the Green function along the flow. -/
theorem greenH_fwdMap_sub (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hx : x ∈ QuantumZipper.H \ fwdHull W t) (hy : y ∈ QuantumZipper.H \ fwdHull W t)
    (hne : x ≠ y) :
    greenH (fwdMap W t x) (fwdMap W t y) - greenH x y
      = -4 * ∫ s in (0 : ℝ)..t, (fwdMap W s x)⁻¹.im * (fwdMap W s y)⁻¹.im := by
  set a : ℝ → ℂ := fun s => (fwdMap W s x)⁻¹ with ha
  set b : ℝ → ℂ := fun s => (fwdMap W s y)⁻¹ with hb
  have hac : ContinuousOn a (Icc 0 t) := continuousOn_inv_fwdMap hW ht hx
  have hbc : ContinuousOn b (Icc 0 t) := continuousOn_inv_fwdMap hW ht hy
  have hiA : IntervalIntegrable (fun s => -2 * (a s * conj (b s))) volume 0 t :=
    (continuousOn_const.mul (hac.mul (continuous_conj.comp_continuousOn
      hbc))).intervalIntegrable_of_Icc ht
  have hiB : IntervalIntegrable (fun s => -2 * (a s * b s)) volume 0 t :=
    (continuousOn_const.mul (hac.mul hbc)).intervalIntegrable_of_Icc ht
  -- the plain difference
  have hq := (quotLog_prop (z := y) hW hW0 ht hy).1.2.2 x hx hne
  have hqi := (quotLog_prop (z := y) hW hW0 ht hy).2 x hx
  have hB : quotLog W t y x = ∫ s in (0 : ℝ)..t, -2 * (a s * b s) := by
    rw [hqi, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ha, hb, div_eq_mul_inv, mul_inv]
    ring
  have hfne : fwdMap W t x - fwdMap W t y ≠ 0 := fun h0 => by
    rw [h0, zero_div] at hq; exact Complex.exp_ne_zero _ hq
  have hBre : Real.log ‖fwdMap W t x - fwdMap W t y‖ - Real.log ‖x - y‖
      = (quotLog W t y x).re := by
    have h1 := congrArg (fun c : ℂ => Real.log ‖c‖) hq
    simp only [Complex.norm_exp, Real.log_exp, norm_div] at h1
    rw [h1, Real.log_div (norm_ne_zero_iff.2 hfne) (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))]
  have hAre := congrArg Complex.re (log_sub_conj_eq hW hW0 ht hx hy)
  rw [sub_re, Complex.log_re, Complex.log_re] at hAre
  have hre : ∀ {f : ℝ → ℂ}, IntervalIntegrable f volume 0 t →
      (∫ s in (0 : ℝ)..t, f s).re = ∫ s in (0 : ℝ)..t, (f s).re := fun hf =>
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  unfold greenH
  have e : Real.log ‖fwdMap W t x - conj (fwdMap W t y)‖ - Real.log ‖fwdMap W t x - fwdMap W t y‖
      - (Real.log ‖x - conj y‖ - Real.log ‖x - y‖)
      = (∫ s in (0 : ℝ)..t, -2 * (a s * conj (b s))).re
        - (∫ s in (0 : ℝ)..t, -2 * (a s * b s)).re := by
    rw [← hB, ← hBre, ← hAre]; ring
  rw [e, hre hiA, hre hiB, ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    show (-2 * (a s * conj (b s))).re - (-2 * (a s * b s)).re = -4 * ((a s).im * (b s).im)
    simp only [neg_mul, neg_re, mul_re, mul_im, conj_re, conj_im, re_ofNat, im_ofNat]
    ring
  · exact ⟨hiA.1.re, hiA.2.re⟩
  · exact ⟨hiB.1.re, hiB.2.re⟩

/-! ### Joint continuity -/

/-- The flow is continuous in the time and the point together, over a compact set off the hull. -/
theorem continuousOn_fwdMap_prod_compact (hW : Continuous W) (ht : 0 ≤ t) {S : Set ℂ}
    (hS : IsCompact S) (hSU : S ⊆ QuantumZipper.H \ fwdHull W t) :
    ContinuousOn (fun p : ℝ × ℂ => fwdMap W p.1 p.2) (Icc 0 t ×ˢ S) := by
  -- a lower bound for the imaginary part
  obtain ⟨m, hm, hge⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ S, ∀ s ∈ Icc 0 t, m ≤ ‖fwdMap W s w‖ := by
    have hcont : ContinuousOn (fun w => (fwdMap W t w).im) S :=
      continuous_im.comp_continuousOn
        ((FwdHolo.differentiableOn_fwdMap hW ht).continuousOn.mono hSU)
    obtain ⟨m, hm, hle⟩ := hS.exists_forall_le' (a := (0 : ℝ)) hcont
      fun w hw => im_fwdMap_pos hW (hSU hw) ⟨ht, le_rfl⟩
    refine ⟨m, hm, fun w hw s hs => (hle w hw).trans ?_⟩
    have hc := continuousOn_inv_fwdMap hW ht (hSU hw)
    have hi : ∀ r ∈ Icc 0 t, IntervalIntegrable (fun q => 2 / fwdMap W q w) volume 0 r := by
      intro r hr
      refine ((continuousOn_const (c := (2 : ℂ))).mul (hc.mono ?_)).intervalIntegrable
      rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have him : ∀ r ∈ Icc 0 t,
        (fwdMap W r w).im = w.im + ∫ q in (0 : ℝ)..r, (2 / fwdMap W q w).im := by
      intro r hr
      conv_lhs => rw [(fwdMap_integral_eq hW ht (hSU hw) hr).2]
      have e := Complex.imCLM.intervalIntegral_comp_comm (hi r hr)
      simp only [Complex.imCLM_apply] at e
      rw [add_im, sub_im, ofReal_im, sub_zero, e]
    have hii : ∀ r ∈ Icc 0 t, IntervalIntegrable (fun q => (2 / fwdMap W q w).im) volume 0 r :=
      fun r hr => ⟨(hi r hr).1.im, (hi r hr).2.im⟩
    refine le_trans ?_ (im_le_norm _)
    rw [him t ⟨ht, le_rfl⟩, him s hs, ← sub_nonpos, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hii t ⟨ht, le_rfl⟩) (hii s hs)]
    have h0 : ∫ q in s..t, (2 / fwdMap W q w).im ≤ ∫ _ in s..t, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hs.2 ?_ intervalIntegrable_const fun q hq => ?_
      · exact (hii s hs).symm.trans (hii t ⟨ht, le_rfl⟩)
      · have h1 := im_fwdMap_pos hW (hSU hw) (s := q) ⟨hs.1.trans hq.1, hq.2⟩
        rw [div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
          Complex.inv_im]
        exact mul_nonpos_of_nonneg_of_nonpos zero_le_two
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h1.le) (normSq_nonneg _))
    simpa using h0
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _
    (Real.toNNReal (Real.exp (2 / m ^ 2 * t))) (fun s hs => ?_)
    (fun w hw => FwdHolo.continuousOn_fwdMap_time hW ht (hSU hw))
  refine LipschitzOnWith.of_dist_le_mul fun w hw v hv => ?_
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.dist_eq, Complex.dist_eq,
    FwdHolo.fwdMap_sub_eq hW ht (hSU hv) (hSU hw) hs, norm_mul, mul_comm, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  refine (re_le_norm _).trans ?_
  rw [norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 / m ^ 2) fun q hq => ?_).trans
    ?_
  · rw [uIoc_of_le hs.1] at hq
    have hq' : q ∈ Icc 0 t := ⟨hq.1.le, hq.2.trans hs.2⟩
    rw [norm_div, norm_mul, Complex.norm_two, sq]
    gcongr
    · exact hge w hw q hq'
    · exact hge v hv q hq'
  · rw [sub_zero, abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

/-- The flow is continuous in the time and the point together, off the hull. -/
theorem continuousOn_fwdMap_prod (hW : Continuous W) (ht : 0 ≤ t) :
    ContinuousOn (fun p : ℝ × ℂ => fwdMap W p.1 p.2)
      (Icc 0 t ×ˢ (QuantumZipper.H \ fwdHull W t)) := by
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((FwdHolo.isOpen_compl_fwdHull hW ht).mem_nhds hy)
  have h := continuousOn_fwdMap_prod_compact hW ht (isCompact_closedBall y r) hsub
    (s, y) ⟨hs, mem_closedBall_self hr.le⟩
  refine h.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨univ ×ˢ ball y r, isOpen_univ.prod isOpen_ball,
    ⟨mem_univ _, mem_ball_self hr⟩, ?_⟩
  rintro ⟨s', y'⟩ ⟨⟨-, hy'⟩, hs', -⟩
  exact ⟨hs', ball_subset_closedBall hy'⟩

/-! ### The energy -/

/-- The pairing of a test function with `Im (1/f_s)`. -/
def imPair (W : ℝ → ℝ) (ψ : ℂ → ℝ) (s : ℝ) : ℝ :=
  ∫ y in QuantumZipper.H, (fwdMap W s y)⁻¹.im * ψ y

/-- **The energy decreases at the rate of the square of the pairing with `Im (1/f_s)`.** -/
theorem flowPair_sub (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t) (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ)
    (hd : ∀ y ∈ QuantumZipper.H, ψ y ≠ 0 → y ∈ QuantumZipper.H \ fwdHull W t)
    (hlow : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ QuantumZipper.H, ψ y ≠ 0 → ∀ s ∈ Icc 0 t,
      m ≤ ‖fwdMap W s y‖) :
    flowPair W t ψ ψ - flowPair W 0 ψ ψ = -4 * ∫ s in (0 : ℝ)..t, imPair W ψ s ^ 2 ∧
      IntervalIntegrable (imPair W ψ) volume 0 t ∧
      IntervalIntegrable (fun s => imPair W ψ s ^ 2) volume 0 t ∧
      ∀ c : ℝ → ℝ, ContinuousOn c (Icc 0 t) → ∫ y in QuantumZipper.H,
        ψ y * ∫ s in (0 : ℝ)..t, c s * (fwdMap W s y)⁻¹.im
          = ∫ s in (0 : ℝ)..t, c s * imPair W ψ s := by
  have hHm : MeasurableSet QuantumZipper.H :=
    (isOpen_lt continuous_const continuous_im).measurableSet
  obtain ⟨m, hm, hge⟩ := hlow
  set U := QuantumZipper.H \ fwdHull W t with hU
  have hUm : MeasurableSet U := (FwdHolo.isOpen_compl_fwdHull hW ht).measurableSet
  have hUH : U ⊆ QuantumZipper.H := diff_subset
  -- a measurable version of `Im (1/f_s y) ψ y`
  set K := Icc (0 : ℝ) t ×ˢ U with hK
  classical
  set F : ℝ × ℂ → ℝ := K.piecewise (fun p => (fwdMap W p.1 p.2)⁻¹.im * ψ p.2) (fun _ => 0) with hF
  have hKm : MeasurableSet K := measurableSet_Icc.prod hUm
  have hFm : Measurable F := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hKm
    refine (continuous_im.comp_continuousOn ((continuousOn_fwdMap_prod hW ht).inv₀
      fun p hp => ?_)).mul (hψ.comp continuous_snd).continuousOn
    exact (fwdMap_integral_eq hW ht hp.2 hp.1).1
  have hFe : ∀ s ∈ Icc (0 : ℝ) t, ∀ y ∈ QuantumZipper.H,
      F (s, y) = (fwdMap W s y)⁻¹.im * ψ y := by
    intro s hs y hyH
    by_cases hy : y ∈ U
    · rw [hF, piecewise_eq_of_mem _ _ _ (show (s, y) ∈ K from ⟨hs, hy⟩)]
    · have h0 : ψ y = 0 := by
        by_contra h
        exact hy (hd y hyH h)
      rw [hF, piecewise_eq_of_notMem _ _ _ (show (s, y) ∉ K from fun h => hy h.2), h0, mul_zero]
  have hFb : ∀ s ∈ Icc (0 : ℝ) t, ∀ y, ‖F (s, y)‖ ≤ m⁻¹ * ‖ψ y‖ := by
    intro s hs y
    have h0 : 0 ≤ m⁻¹ * ‖ψ y‖ := mul_nonneg (inv_nonneg.2 hm.le) (norm_nonneg _)
    by_cases hy : y ∈ U
    swap
    · rw [hF, piecewise_eq_of_notMem _ _ _ (show (s, y) ∉ K from fun h => hy h.2), norm_zero]
      exact h0
    rw [hFe s hs y (hUH hy), norm_mul]
    by_cases hψy : ψ y = 0
    · simp [hψy]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (abs_im_le_norm _).trans ?_
    rw [norm_inv]
    exact inv_anti₀ hm (hge y (hUH hy) hψy s hs)
  have hψi : Integrable ψ (volume.restrict QuantumZipper.H) :=
    (hψ.integrable_of_hasCompactSupport hψs).restrict
  set μ := volume.restrict (Ioc (0 : ℝ) t) with hμ
  have hae : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => Ioc_subset_Icc_self hs
  -- integrals of bounded multiples are exchanged
  have hswap : ∀ c : ℝ → ℝ, AEStronglyMeasurable c μ → ∀ C : ℝ, (∀ᵐ s ∂μ, ‖c s‖ ≤ C) →
      Integrable (fun p : ℝ × ℂ => c p.1 * F p) (μ.prod (volume.restrict QuantumZipper.H)) := by
    intro c hc C hC
    have hdom : Integrable (fun p : ℝ × ℂ => (|C| * m⁻¹) * ‖ψ p.2‖)
        (μ.prod (volume.restrict QuantumZipper.H)) :=
      (integrable_const (|C| * m⁻¹)).mul_prod hψi.norm
    refine hdom.mono' (hc.comp_fst.mul hFm.aestronglyMeasurable) ?_
    have h1 : ∀ᵐ p ∂(μ.prod (volume.restrict QuantumZipper.H)),
        p.1 ∈ Icc (0 : ℝ) t ∧ ‖c p.1‖ ≤ C :=
      Measure.quasiMeasurePreserving_fst.ae (hae.and hC)
    filter_upwards [h1] with p hp
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hp.2.trans (le_abs_self C)) (hFb p.1 hp.1 p.2) (norm_nonneg _)
      (abs_nonneg _)
  have himF : ∀ s ∈ Icc (0 : ℝ) t,
      imPair W ψ s = ∫ y in QuantumZipper.H, F (s, y) := fun s hs =>
    setIntegral_congr_fun hHm fun y hy => (hFe s hs y hy).symm
  have hpair : ∀ c : ℝ → ℝ, AEStronglyMeasurable c μ → ∀ C : ℝ, (∀ᵐ s ∂μ, ‖c s‖ ≤ C) →
      ∫ y in QuantumZipper.H, ψ y * ∫ s in (0 : ℝ)..t, c s * (fwdMap W s y)⁻¹.im
        = ∫ s in (0 : ℝ)..t, c s * imPair W ψ s := by
    intro c hc C hC
    rw [intervalIntegral.integral_of_le ht]
    have e1 : ∀ y ∈ QuantumZipper.H, ψ y * ∫ s in (0 : ℝ)..t, c s * (fwdMap W s y)⁻¹.im
        = ∫ s, c s * F (s, y) ∂μ := by
      intro y hy
      rw [intervalIntegral.integral_of_le ht, ← integral_const_mul]
      refine integral_congr_ae (hae.mono fun s hs => ?_)
      show ψ y * (c s * (fwdMap W s y)⁻¹.im) = c s * F (s, y)
      rw [hFe s hs y hy]; ring
    rw [setIntegral_congr_fun hHm e1]
    rw [← integral_integral_swap (hswap c hc C hC)]
    refine integral_congr_ae (hae.mono fun s hs => ?_)
    show ∫ y in QuantumZipper.H, c s * F (s, y) = c s * imPair W ψ s
    rw [integral_const_mul, himF s hs]
  -- the pairing is measurable and bounded
  set J : ℝ → ℝ := fun s => ∫ y in QuantumZipper.H, F (s, y) with hJ
  have hJm : AEStronglyMeasurable J μ :=
    (hFm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict QuantumZipper.H)).aestronglyMeasurable
  set B := ∫ y in QuantumZipper.H, m⁻¹ * ‖ψ y‖ with hB
  have hJb : ∀ᵐ s ∂μ, ‖J s‖ ≤ B := hae.mono fun s hs =>
    norm_integral_le_of_norm_le (hψi.norm.const_mul _) (Eventually.of_forall (hFb s hs))
  have hJe : J =ᵐ[μ] imPair W ψ := hae.mono fun s hs => (himF s hs).symm
  have hJi : Integrable J μ := Integrable.of_bound hJm B hJb
  have hJ2 : Integrable (fun s => J s ^ 2) μ := by
    refine Integrable.of_bound (hJm.pow 2) (B ^ 2) (hJb.mono fun s hs => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hIi : IntervalIntegrable (imPair W ψ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hJi.congr hJe)
  have hI2 : IntervalIntegrable (fun s => imPair W ψ s ^ 2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      (hJ2.congr (hJe.mono fun s hs => by simp only [hs]))
  refine ⟨?_, hIi, hI2, fun c hc => ?_⟩
  swap
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact hpair c ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      (hae.mono hC)
  -- the change of the potential
  have hft : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∃ M R, FlowTest W s ψ M R := by
    intro s hs0 hst
    obtain ⟨M, hM⟩ := hψs.exists_bound_of_continuous hψ
    obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall 0
    refine ⟨M, max R 0, hψ, fun w => hM w, fun w hw => ?_, fun w hwH hw => ?_, le_max_right _ _⟩
    · have := hR (subset_tsupport _ hw)
      rw [mem_closedBall_zero_iff] at this
      exact this.trans (le_max_left _ _)
    · by_contra h
      exact hw (mem_compl_fwdHull_mono hst (hd w hwH h))
  obtain ⟨M, R, ht1⟩ := hft t ht le_rfl
  obtain ⟨M', R', h01⟩ := hft 0 le_rfl ht
  have hpot : ∀ x ∈ U, flowPot W t ψ x - flowPot W 0 ψ x
      = -4 * ∫ s in (0 : ℝ)..t, (fwdMap W s x)⁻¹.im * imPair W ψ s := by
    intro x hxU
    have hx0 : x ∈ QuantumZipper.H \ fwdHull W 0 := mem_compl_fwdHull_mono ht hxU
    have hac : ContinuousOn (fun s => (fwdMap W s x)⁻¹.im) (Icc 0 t) :=
      continuous_im.comp_continuousOn (continuousOn_inv_fwdMap hW ht hxU)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
    rw [← hpair _ ((hac.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      (hae.mono hC), flowPot, flowPot,
      ← integral_sub (integrable_flow_mul ht1 hW ht hxU) (integrable_flow_mul h01 hW le_rfl hx0),
      ← integral_const_mul]
    refine integral_congr_ae ((ae_ne_restrict_H x).mono fun y hy => ?_)
    show greenH (flowExt W t x) (flowExt W t y) * ψ y
        - greenH (flowExt W 0 x) (flowExt W 0 y) * ψ y
      = -4 * (ψ y * ∫ s in (0 : ℝ)..t, (fwdMap W s x)⁻¹.im * (fwdMap W s y)⁻¹.im)
    by_cases hψy : ψ y = 0
    · simp [hψy]
    have hyU := hd y hy.1 hψy
    have hy0 : y ∈ QuantumZipper.H \ fwdHull W 0 := mem_compl_fwdHull_mono ht hyU
    rw [flowExt_of_mem hxU, flowExt_of_mem hyU, flowExt_of_mem hx0, flowExt_of_mem hy0,
      fwdMap_time_zero hW hW0 ht hxU, fwdMap_time_zero hW hW0 ht hyU, ← sub_mul,
      greenH_fwdMap_sub hW hW0 ht hxU hyU (Ne.symm hy.2)]
    ring
  have hcI : AEStronglyMeasurable J μ := hJm
  have h2 := hpair J hcI B hJb
  have h3 : ∫ s in (0 : ℝ)..t, J s * imPair W ψ s = ∫ s in (0 : ℝ)..t, imPair W ψ s ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae (hJe.mono fun s hs => ?_)
    simp only [hs, sq]
  rw [flowPair, flowPair,
    ← integral_sub (integrableOn_pair ht1 ht1 hW ht) (integrableOn_pair h01 h01 hW le_rfl),
    ← h3, ← h2, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_mem hHm).mono fun x hxH => ?_)
  show ψ x * flowPot W t ψ x - ψ x * flowPot W 0 ψ x
    = -4 * (ψ x * ∫ s in (0 : ℝ)..t, J s * (fwdMap W s x)⁻¹.im)
  by_cases hψx : ψ x = 0
  · simp [hψx]
  have e : ∫ s in (0 : ℝ)..t, J s * (fwdMap W s x)⁻¹.im
      = ∫ s in (0 : ℝ)..t, (fwdMap W s x)⁻¹.im * imPair W ψ s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    refine integral_congr_ae (hJe.mono fun s hs => ?_)
    simp only [hs, mul_comm]
  rw [e, ← mul_sub, hpot x (hd x hxH hψx)]
  ring

end IGBlueprint.PrintedIV.R4A
