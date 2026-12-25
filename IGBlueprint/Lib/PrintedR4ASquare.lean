import IGBlueprint.Lib.PrintedR4AEnergy

/-!
# The loss of energy of a window

The shift of the singular mean under the flow has an explicit time derivative. Compared with the
energy identity this bounds the loss of energy of the test function of a window by a constant times
the logarithm of the loss of height of the singular point.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Topology Metric Complex
open QuantumZipper InteractingSLE InteractingSLE.GB7a InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric GFF
open scoped NNReal ENNReal ComplexConjugate Real ContDiff

namespace IGBlueprint.PrintedIV.R4A

variable {W : ℝ → ℝ} {t α β : ℝ} {y z : ℂ}

theorem mem_cutSet_zero (p : ℕ → ℂ) (n : ℕ) : p 0 ∈ cutSet p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inr ⟨0, self_mem_Ici, by simp⟩
  · exact Or.inl (mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hn, left_mem_segment ℝ _ _⟩)

/-- The shift of the singular mean is the integral of its time derivative. -/
theorem flowShift_eq_integral (α β : ℝ) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ QuantumZipper.H \ fwdHull W t) (hy : y ∈ QuantumZipper.H \ fwdHull W t) :
    flowShift α β W t z y
      = ∫ s in (0 : ℝ)..t,
          4 * (α * (fwdMap W s z)⁻¹.re - β * (fwdMap W s z)⁻¹.im) * (fwdMap W s y)⁻¹.im := by
  set a : ℝ → ℂ := fun s => (fwdMap W s z)⁻¹ with ha
  set b : ℝ → ℂ := fun s => (fwdMap W s y)⁻¹ with hb
  have hac : ContinuousOn a (Icc 0 t) := continuousOn_inv_fwdMap hW ht hz
  have hbc : ContinuousOn b (Icc 0 t) := continuousOn_inv_fwdMap hW ht hy
  have hiA : IntervalIntegrable (fun s => -2 * (b s * conj (a s))) volume 0 t :=
    (continuousOn_const.mul (hbc.mul (continuous_conj.comp_continuousOn
      hac))).intervalIntegrable_of_Icc ht
  have hiB : IntervalIntegrable (fun s => -2 * (b s * a s)) volume 0 t :=
    (continuousOn_const.mul (hbc.mul hac)).intervalIntegrable_of_Icc ht
  have hQ : quotLog W t z y = ∫ s in (0 : ℝ)..t, -2 * (b s * a s) := by
    rw [(quotLog_prop (z := z) hW hW0 ht hz).2 y hy, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ha, hb, div_eq_mul_inv, mul_inv]
    ring
  have hL := log_sub_conj_eq hW hW0 ht hy hz
  set QA := ∫ s in (0 : ℝ)..t, -2 * (b s * conj (a s)) with hQA
  set QB := ∫ s in (0 : ℝ)..t, -2 * (b s * a s) with hQB
  have harg : arg (fwdMap W t y - conj (fwdMap W t z)) - arg (y - conj z) = QA.im := by
    have h := congrArg Complex.im hL
    rwa [sub_im, Complex.log_im, Complex.log_im] at h
  have hlog : Real.log ‖fwdMap W t y - conj (fwdMap W t z)‖ - Real.log ‖y - conj z‖ = QA.re := by
    have h := congrArg Complex.re hL
    rwa [sub_re, Complex.log_re, Complex.log_re] at h
  have e : flowShift α β W t z y = -α * QB.im - β * QB.re - α * QA.im + β * QA.re := by
    rw [← harg, ← hlog, ← hQ, flowShift]
    ring
  have hre : ∀ {f : ℝ → ℂ}, IntervalIntegrable f volume 0 t →
      (∫ s in (0 : ℝ)..t, f s).re = ∫ s in (0 : ℝ)..t, (f s).re := fun hf =>
    (Complex.reCLM.intervalIntegral_comp_comm hf).symm
  have him : ∀ {f : ℝ → ℂ}, IntervalIntegrable f volume 0 t →
      (∫ s in (0 : ℝ)..t, f s).im = ∫ s in (0 : ℝ)..t, (f s).im := fun hf =>
    (Complex.imCLM.intervalIntegral_comp_comm hf).symm
  have i1 : IntervalIntegrable (fun s => (-2 * (b s * a s)).im) volume 0 t :=
    ⟨hiB.1.im, hiB.2.im⟩
  have i2 : IntervalIntegrable (fun s => (-2 * (b s * a s)).re) volume 0 t :=
    ⟨hiB.1.re, hiB.2.re⟩
  have i3 : IntervalIntegrable (fun s => (-2 * (b s * conj (a s))).im) volume 0 t :=
    ⟨hiA.1.im, hiA.2.im⟩
  have i4 : IntervalIntegrable (fun s => (-2 * (b s * conj (a s))).re) volume 0 t :=
    ⟨hiA.1.re, hiA.2.re⟩
  rw [e, him hiB, hre hiB, him hiA, hre hiA, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
    ← intervalIntegral.integral_sub ((i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _),
    ← intervalIntegral.integral_add
      (((i1.const_mul _).sub (i2.const_mul _)).sub (i3.const_mul _)) (i4.const_mul _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  show -α * (-2 * (b s * a s)).im - β * (-2 * (b s * a s)).re - α * (-2 * (b s * conj (a s))).im
      + β * (-2 * (b s * conj (a s))).re = 4 * (α * (a s).re - β * (a s).im) * (b s).im
  simp only [neg_mul, neg_re, neg_im, mul_re, mul_im, conj_re, conj_im, re_ofNat, im_ofNat]
  ring

/-- The loss of height of a point is the integral of `‖1/f_s‖²`. -/
theorem integral_normSq_inv_fwdMap (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hz : z ∈ QuantumZipper.H \ fwdHull W t) :
    ∫ s in (0 : ℝ)..t, normSq (fwdMap W s z)⁻¹
      = (Real.log z.im - Real.log (fwdMap W t z).im) / 2 := by
  have hc := continuousOn_inv_fwdMap hW ht hz
  set g : ℝ → ℝ := fun s => (2 / fwdMap W s z).im with hg
  have h2c : ContinuousOn (fun s => 2 / fwdMap W s z) (Icc 0 t) := by
    simp only [div_eq_mul_inv]
    exact continuousOn_const.mul hc
  have hgc : ContinuousOn g (Icc 0 t) := continuous_im.comp_continuousOn h2c
  set h : ℝ → ℝ := fun s => z.im + ∫ q in (0 : ℝ)..s, g q with hh
  have he : ∀ s ∈ Icc 0 t, (fwdMap W s z).im = h s := by
    intro s hs
    have hi : IntervalIntegrable (fun q => 2 / fwdMap W q z) volume 0 s := by
      refine (h2c.mono ?_).intervalIntegrable
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have e := Complex.imCLM.intervalIntegral_comp_comm hi
    simp only [Complex.imCLM_apply] at e
    conv_lhs => rw [(fwdMap_integral_eq hW ht hz hs).2]
    rw [add_im, sub_im, ofReal_im, sub_zero, ← e]
  have hpos : ∀ s ∈ Icc 0 t, 0 < h s := fun s hs => he s hs ▸ im_fwdMap_pos hW hz hs
  have hhc : ContinuousOn h (Icc 0 t) := by
    refine continuousOn_const.add ?_
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := t)
      (f := g) (μ := volume) (by
        rw [uIcc_of_le ht]; exact hgc.integrableOn_Icc)
    rwa [uIcc_of_le ht] at h1
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun q => Real.log (h q))
      (-2 * normSq (fwdMap W s z)⁻¹) s := by
    intro s hs
    have hsI : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h1 : HasDerivAt h (g s) s := by
      refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_).const_add _
      · refine (hgc.mono ?_).intervalIntegrable
        rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le
      · exact (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      · exact hgc.continuousAt hnhds
    refine (h1.log (hpos s hsI).ne').congr_deriv ?_
    have e : g s = -2 * normSq (fwdMap W s z)⁻¹ * h s := by
      rw [← he s hsI]
      simp only [hg]
      rw [div_eq_mul_inv, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
        Complex.inv_im, map_inv₀]
      ring
    rw [e, mul_div_cancel_right₀ _ (hpos s hsI).ne']
  have hic : ContinuousOn (fun s => -2 * normSq (fwdMap W s z)⁻¹) (Icc 0 t) :=
    continuousOn_const.mul (continuous_normSq.comp_continuousOn hc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hhc.log fun s hs => (hpos s hs).ne') hd (hic.intervalIntegrable_of_Icc ht)
  have h0 : h 0 = z.im := by simp [hh]
  rw [intervalIntegral.integral_const_mul, h0, ← he t ⟨ht, le_rfl⟩] at hftc
  linarith

/-- **The loss of energy of the test function of a window.** -/
theorem flowPair_window_loss {p : ℕ → ℂ} {n : ℕ} {K : ℂ → ℝ} {C : Set ℂ}
    (w : CutWindow α β z p n K C) (hW : Continuous W) (hW0 : W 0 = 0) (ht : 0 ≤ t)
    (hull : ∀ v ∈ QuantumZipper.H, v ∉ QuantumZipper.H \ fwdHull W t → v ∈ C)
    (hlow : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ QuantumZipper.H, testOf K y ≠ 0 → ∀ s ∈ Icc 0 t,
      m ≤ ‖fwdMap W s y‖) :
    z ∈ QuantumZipper.H \ fwdHull W t ∧
      flowPair W 0 (testOf K) (testOf K) - flowPair W t (testOf K) (testOf K)
        ≤ 2 * (α ^ 2 + β ^ 2) * (Real.log z.im - Real.log (fwdMap W t z).im) := by
  set ψ := testOf K with hψ
  have hψc : Continuous ψ := continuous_testOf w.smooth
  have hψs : HasCompactSupport ψ := hasCompactSupport_testOf w.supp
  have hHm : MeasurableSet QuantumZipper.H :=
    (isOpen_lt continuous_const continuous_im).measurableSet
  have hz : z ∈ QuantumZipper.H \ fwdHull W t := by
    have hzH : z ∈ QuantumZipper.H := w.start ▸ w.pos 0 (Nat.zero_le _)
    by_contra h
    exact Set.disjoint_left.1 w.disj (hull z hzH h)
      (w.start ▸ mem_cutSet_zero p n)
  have hull0 : ∀ v ∈ QuantumZipper.H, v ∉ QuantumZipper.H \ fwdHull W 0 → v ∈ C :=
    fun v hv h => hull v hv fun h' => h (mem_compl_fwdHull_mono ht h')
  have hd : ∀ y ∈ QuantumZipper.H, ψ y ≠ 0 → y ∈ QuantumZipper.H \ fwdHull W t := by
    intro y hy hne
    by_contra h
    exact hne (w.testOf_eventuallyEq_zero (hull y hy h)).self_of_nhds
  have hsub := flowPair_sub hW hW0 ht hψc hψs hd hlow
  set a : ℝ → ℂ := fun s => (fwdMap W s z)⁻¹ with ha
  have hac : ContinuousOn a (Icc 0 t) := continuousOn_inv_fwdMap hW ht hz
  set J : ℝ → ℝ := fun s => β * (a s).im - α * (a s).re with hJ
  have hJc : ContinuousOn J (Icc 0 t) :=
    (continuousOn_const.mul (continuous_im.comp_continuousOn hac)).sub
      (continuousOn_const.mul (continuous_re.comp_continuousOn hac))
  set I : ℝ → ℝ := imPair W ψ with hI
  obtain ⟨hE, hIi, hI2, hex⟩ := hsub
  have hc : ContinuousOn (fun s => -4 * J s) (Icc 0 t) := continuousOn_const.mul hJc
  -- the same difference from the shift of the singular mean
  have hpot : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ v ∈ QuantumZipper.H \ fwdHull W t,
      flowPot W s ψ v = K v + flowShift α β W s z v := by
    intro s hs0 hst v hv
    have hull' : ∀ u ∈ QuantumZipper.H, u ∉ QuantumZipper.H \ fwdHull W s → u ∈ C :=
      fun u hu h => hull u hu fun h' => h (mem_compl_fwdHull_mono hst h')
    have h := flowPot_testOf α β hW hW0 hs0 w.pos w.disj hull' w.smooth w.supp w.odd w.eq
      (mem_compl_fwdHull_mono hst hv)
    rwa [w.start] at h
  have h2 : flowPair W t ψ ψ - flowPair W 0 ψ ψ
      = ∫ v in QuantumZipper.H, ψ v * ∫ s in (0 : ℝ)..t, -4 * J s * (fwdMap W s v)⁻¹.im := by
    obtain ⟨M, R, hft⟩ := exists_flowTest_testOf α β w.pos w.disj hull w.smooth w.supp w.eq
    obtain ⟨M', R', hf0⟩ := exists_flowTest_testOf α β w.pos w.disj hull0 w.smooth w.supp w.eq
    rw [flowPair, flowPair,
      ← integral_sub (integrableOn_pair hft hft hW ht) (integrableOn_pair hf0 hf0 hW le_rfl)]
    refine integral_congr_ae ((ae_restrict_mem hHm).mono fun v hvH => ?_)
    show ψ v * flowPot W t ψ v - ψ v * flowPot W 0 ψ v
      = ψ v * ∫ s in (0 : ℝ)..t, -4 * J s * (fwdMap W s v)⁻¹.im
    by_cases hψv : ψ v = 0
    · simp [hψv]
    have hv := hd v hvH hψv
    have h0 : flowShift α β W 0 z v = 0 := by
      rw [flowShift_eq_integral α β hW hW0 le_rfl (mem_compl_fwdHull_mono ht hz)
        (mem_compl_fwdHull_mono ht hv), intervalIntegral.integral_same]
    rw [hpot t ht le_rfl v hv, hpot 0 le_rfl ht v hv, h0, add_zero, ← mul_sub,
      add_sub_cancel_left, flowShift_eq_integral α β hW hW0 ht hz hv]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hJ, ha]
    ring
  rw [hex _ hc, hE] at h2
  have hJI : IntervalIntegrable (fun s => J s * I s) volume 0 t := by
    refine hIi.continuousOn_mul ?_
    rwa [uIcc_of_le ht]
  have h3 : ∫ s in (0 : ℝ)..t, I s ^ 2 = ∫ s in (0 : ℝ)..t, J s * I s := by
    have e : ∫ s in (0 : ℝ)..t, -4 * J s * I s = -4 * ∫ s in (0 : ℝ)..t, J s * I s := by
      rw [← intervalIntegral.integral_const_mul]
      simp only [mul_assoc]
    rw [e] at h2
    linarith
  have hJ2 : IntervalIntegrable (fun s => J s ^ 2) volume 0 t :=
    (hJc.pow 2).intervalIntegrable_of_Icc ht
  have h4 : ∫ s in (0 : ℝ)..t, I s ^ 2 ≤ ∫ s in (0 : ℝ)..t, J s ^ 2 := by
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, (I s - J s) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
    have e : ∫ s in (0 : ℝ)..t, (I s - J s) ^ 2
        = (∫ s in (0 : ℝ)..t, I s ^ 2) - 2 * (∫ s in (0 : ℝ)..t, J s * I s)
          + ∫ s in (0 : ℝ)..t, J s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hI2 (hJI.const_mul 2),
        ← intervalIntegral.integral_add (hI2.sub (hJI.const_mul 2)) hJ2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    rw [e, ← h3] at h0
    linarith
  have hna : ContinuousOn (fun s => normSq (a s)) (Icc 0 t) :=
    continuous_normSq.comp_continuousOn hac
  have h5 : ∫ s in (0 : ℝ)..t, J s ^ 2 ≤ (α ^ 2 + β ^ 2) * ∫ s in (0 : ℝ)..t, normSq (a s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hJ2
      ((hna.intervalIntegrable_of_Icc ht).const_mul _) fun s _ => ?_
    simp only [hJ, normSq_apply]
    nlinarith [sq_nonneg (β * (a s).re + α * (a s).im)]
  have h6 := integral_normSq_inv_fwdMap hW hW0 ht hz
  refine ⟨hz, ?_⟩
  have h7 : flowPair W 0 ψ ψ - flowPair W t ψ ψ = 4 * ∫ s in (0 : ℝ)..t, I s ^ 2 := by
    linarith
  rw [h7]
  have h8 := h4.trans h5
  rw [h6] at h8
  linarith

end IGBlueprint.PrintedIV.R4A
