import IGBlueprint.Lib.N78_MzjCel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

/-! The Gaussian identity of one chamber of node 78.1 moved through its chart (`chart_identity`): an identity
"average over a moving closed set of the characteristic function of the field off it, with mean `M`, is that of the
field with mean `m`", known in `H` for compactly supported tests, holds in the bounded domain `U = g⁻¹(H)` for every
plane test restricted to `U` (which need not be compactly supported in `U`). Any integrable function `a` may be
subtracted from both means (the winding of the chart). -/

namespace IGBlueprint.E3Chart

open IGBlueprint IGBlueprint.E3Green IGBlueprint.E3Cells

/-! ### The norm of positive measures -/

theorem val_abs_le (U : Set ℂ) (ν : Measure ℂ) [IsFiniteMeasure ν] {f : ℂ → ℝ} (hf : f ∈ zeroSpace U) :
    ENNReal.ofReal ((∫ x, |f x| ∂ν) ^ 2 / energyAll f) ≤ N U ν := by
  set e : ℕ → ℝ := fun k => 1 / (k + 1) with he
  have he0 : ∀ k, 0 < e k := fun k => by positivity
  set F : ℕ → ℂ → ℝ := fun k z => Real.sqrt (f z ^ 2 + e k ^ 2) - e k with hF
  have hpos : ∀ k z, 0 < f z ^ 2 + e k ^ 2 := fun k z => by have := he0 k; positivity
  have hF0 : ∀ k z, 0 ≤ F k z := fun k z => by
    have h : Real.sqrt (e k ^ 2) ≤ Real.sqrt (f z ^ 2 + e k ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f z)])
    rw [Real.sqrt_sq (he0 k).le] at h
    exact sub_nonneg.2 h
  have hFle : ∀ k z, F k z ≤ |f z| := fun k z => by
    have h : Real.sqrt (f z ^ 2 + e k ^ 2) ≤ |f z| + e k := by
      rw [Real.sqrt_le_left (by have := he0 k; positivity)]
      nlinarith [sq_abs (f z), abs_nonneg (f z), (he0 k).le]
    exact sub_le_iff_le_add.2 h
  have hsupp : ∀ k, Function.support (F k) ⊆ Function.support f := fun k z hz h0 => by
    apply hz
    show Real.sqrt (f z ^ 2 + e k ^ 2) - e k = 0
    rw [h0]
    simp [Real.sqrt_sq (he0 k).le]
  have hsm : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F k) := fun k =>
    (((hf.1.pow 2).add contDiff_const).sqrt fun z => (hpos k z).ne').sub contDiff_const
  have hmem : ∀ k, F k ∈ zeroSpace U := fun k =>
    ⟨hsm k, hf.2.1.mono (hsupp k), (closure_mono (hsupp k)).trans hf.2.2⟩
  have hder : ∀ k z, ‖fderiv ℝ (F k) z‖ ≤ ‖fderiv ℝ f z‖ := fun k z => by
    have hd : HasFDerivAt f (fderiv ℝ f z) z := (hf.1.differentiable (by simp) z).hasFDerivAt
    have h1 : HasFDerivAt (fun y => f y ^ 2 + e k ^ 2) ((2 * f z) • fderiv ℝ f z) z := by
      have := (hd.pow 2).add_const (e k ^ 2)
      simpa using this
    have h2 : HasFDerivAt (F k)
        ((1 / (2 * Real.sqrt (f z ^ 2 + e k ^ 2))) • ((2 * f z) • fderiv ℝ f z)) z :=
      (h1.sqrt (hpos k z).ne').sub_const (e k)
    rw [h2.fderiv, smul_smul, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have hs : 0 < Real.sqrt (f z ^ 2 + e k ^ 2) := Real.sqrt_pos.2 (hpos k z)
    have hfs : |f z| ≤ Real.sqrt (f z ^ 2 + e k ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (e k)])
    have e1 : 1 / (2 * Real.sqrt (f z ^ 2 + e k ^ 2)) * (2 * f z) = f z / Real.sqrt (f z ^ 2 + e k ^ 2) := by
      field_simp
    rw [e1, Real.norm_eq_abs, abs_div, abs_of_pos hs]
    exact div_le_one_of_le₀ hfs hs.le
  have hle : ∀ k, ENNReal.ofReal ((∫ x, F k x ∂ν) ^ 2 / energyAll f) ≤ N U ν := fun k => by
    refine le_iSup₂_of_le (F k) (hmem k) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hE : energyAll (F k) ≤ energyAll f := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
      exact integral_mono (energy_integrable (hmem k)) (energy_integrable hf) fun z =>
        pow_le_pow_left₀ (norm_nonneg _) (hder k z) 2
    rcases (energy_nonneg (F k)).lt_or_eq with h | h
    · exact div_le_div_of_nonneg_left (sq_nonneg _) h hE
    · rw [zero_of_energy (hmem k) h.symm]
      simp
  have hlim : Tendsto (fun k => ∫ x, F k x ∂ν) atTop (𝓝 (∫ x, |f x| ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun k => (hsm k).continuous.aestronglyMeasurable) (integ hf ν).abs
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 k x)]; exact hFle k x)
      (Eventually.of_forall fun x => ?_)
    have h0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h := ((tendsto_const_nhds (x := f x ^ 2)).add (h0.pow 2)).sqrt.sub h0
    simpa [Real.sqrt_sq_eq_abs] using h
  exact le_of_tendsto' (ENNReal.tendsto_ofReal ((hlim.pow 2).div_const _)) hle

theorem N_mono_measure (U : Set ℂ) {μ ν : Measure ℂ} (h : μ ≤ ν) [IsFiniteMeasure ν] : N U μ ≤ N U ν := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν h
  refine iSup₂_le fun f hf => le_trans ?_ (val_abs_le U ν hf)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (energy_nonneg f))
  refine sq_le_sq' ?_ ?_
  · have h1 := abs_integral_le_integral_abs (f := f) (μ := μ)
    have h2 : ∫ x, |f x| ∂μ ≤ ∫ x, |f x| ∂ν :=
      integral_mono_measure h (Eventually.of_forall fun _ => abs_nonneg _) (integ hf ν).abs
    linarith [neg_abs_le (∫ x, f x ∂μ)]
  · have h1 := abs_integral_le_integral_abs (f := f) (μ := μ)
    have h2 : ∫ x, |f x| ∂μ ≤ ∫ x, |f x| ∂ν :=
      integral_mono_measure h (Eventually.of_forall fun _ => abs_nonneg _) (integ hf ν).abs
    linarith [le_abs_self (∫ x, f x ∂μ)]

/-- The variance in three norms of positive measures. -/
theorem cov_eq (U : Set ℂ) (φ : ℂ → ℝ) (hφ : Continuous φ) [IsFiniteMeasure (testMeasPos φ)]
    [IsFiniteMeasure (testMeasNeg φ)] :
    zeroGFFTestCov U φ φ = 2 * (N U (testMeasPos fun z => max (φ z) 0)).toReal
      + 2 * (N U (testMeasPos fun z => max (-φ z) 0)).toReal - (N U (testMeasPos fun z => |φ z|)).toReal := by
  have hp : (testMeasPos fun z => max (φ z) 0) = testMeasPos φ := by
    unfold testMeasPos
    exact congrArg _ (funext fun z => by simp [ENNReal.ofReal_max])
  have hn : (testMeasPos fun z => max (-φ z) 0) = testMeasNeg φ := by
    unfold testMeasPos testMeasNeg
    exact congrArg _ (funext fun z => by simp [ENNReal.ofReal_max])
  have ha : (testMeasPos fun z => |φ z|) = testMeasPos φ + testMeasNeg φ := by
    unfold testMeasPos testMeasNeg
    rw [← withDensity_add_left hφ.measurable.ennreal_ofReal]
    refine congrArg _ (funext fun z => ?_)
    show ENNReal.ofReal |φ z| = ENNReal.ofReal (φ z) + ENNReal.ofReal (-φ z)
    rcases le_total 0 (φ z) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  rw [hp, hn, ha]
  set p := testMeasPos φ
  set n := testMeasNeg φ
  have hcomm : n + p = p + n := add_comm _ _
  unfold zeroGFFTestCov dualCov
  simp only [dualNormSq_eq]
  rw [show testMeasPos φ = p from rfl, show testMeasNeg φ = n from rfl, hcomm, N_two, N_two,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  ring

/-! ### The chart -/

/-- The density in `QuantumZipper.H` of the pull back of `ρ dz` through the inverse `f` of the chart. -/
def push (f : ℂ → ℂ) (ρ : ℂ → ℝ) : ℂ → ℝ := QuantumZipper.H.indicator fun w => ‖deriv f w‖ ^ 2 * ρ (f w)

variable {f g : ℂ → ℂ} {U : Set ℂ}

theorem change (hf : K3.IsConformalOnto f QuantumZipper.H U) (F : ℂ → ℝ) :
    ∫ z in U, F z = ∫ w in QuantumZipper.H, ‖deriv f w‖ ^ 2 * F (f w) := by
  have hd : ∀ w ∈ QuantumZipper.H, HasFDerivWithinAt f (fderiv ℝ f w) QuantumZipper.H w := fun w hw =>
    ((hf.diffOn.differentiableAt (isOpen_H.mem_nhds hw)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← hf.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_H.measurableSet hd hf.injOn]
  refine setIntegral_congr_fun isOpen_H.measurableSet fun w hw => ?_
  rw [smul_eq_mul, abs_det_fderiv_eq_normSq (hf.diffOn.differentiableAt (isOpen_H.mem_nhds hw))]

theorem change_int (hf : K3.IsConformalOnto f QuantumZipper.H U) (F : ℂ → ℝ) :
    IntegrableOn F U ↔ IntegrableOn (fun w => ‖deriv f w‖ ^ 2 * F (f w)) QuantumZipper.H := by
  have hd : ∀ w ∈ QuantumZipper.H, HasFDerivWithinAt f (fderiv ℝ f w) QuantumZipper.H w := fun w hw =>
    ((hf.diffOn.differentiableAt (isOpen_H.mem_nhds hw)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← hf.image_eq, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume isOpen_H.measurableSet hd
    hf.injOn]
  refine integrableOn_congr_fun (fun w hw => ?_) isOpen_H.measurableSet
  rw [smul_eq_mul, abs_det_fderiv_eq_normSq (hf.diffOn.differentiableAt (isOpen_H.mem_nhds hw))]

theorem contDiffOn_dens (hf : K3.IsConformalOnto f QuantumZipper.H U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => ‖deriv f w‖ ^ 2) QuantumZipper.H := by
  have h1 : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) QuantumZipper.H :=
    (hf.diffOn.analyticOnNhd isOpen_H).deriv.contDiffOn isOpen_H.uniqueDiffOn
  exact (h1.restrict_scalars ℝ).norm_sq ℝ

theorem contDiffOn_push (hf : K3.IsConformalOnto f QuantumZipper.H U) {ρ : ℂ → ℝ}
    (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (push f ρ) QuantumZipper.H := by
  have h := (contDiffOn_dens hf).mul
    (hρ.comp_contDiffOn ((hf.diffOn.analyticOnNhd isOpen_H).contDiffOn isOpen_H.uniqueDiffOn
      |>.restrict_scalars ℝ))
  exact h.congr fun w hw => by simp [push, indicator_of_mem hw]

theorem continuousOn_push (hf : K3.IsConformalOnto f QuantumZipper.H U) {ρ : ℂ → ℝ} (hρ : Continuous ρ) :
    ContinuousOn (push f ρ) QuantumZipper.H := by
  have h := (contDiffOn_dens hf).continuousOn.mul (hρ.comp_continuousOn hf.diffOn.continuousOn)
  exact h.congr fun w hw => by simp [push, indicator_of_mem hw]

theorem measurable_push (hf : K3.IsConformalOnto f QuantumZipper.H U) {ρ : ℂ → ℝ} (hρ : Continuous ρ) :
    Measurable (push f ρ) := by
  classical
  have h : (QuantumZipper.H.piecewise (push f ρ) fun _ => 0) = push f ρ := by
    funext w
    by_cases hw : w ∈ QuantumZipper.H
    · simp [piecewise_eq_of_mem _ _ _ hw]
    · simp [piecewise_eq_of_notMem _ _ _ hw, push, indicator_of_notMem hw]
  rw [← h]
  exact (continuousOn_push hf hρ).measurable_piecewise continuousOn_const isOpen_H.measurableSet

theorem push_nonneg {ρ : ℂ → ℝ} (h : ∀ z, 0 ≤ ρ z) (f : ℂ → ℂ) (w : ℂ) : 0 ≤ push f ρ w :=
  indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (h _)) w

theorem integral_dens (μd : ℂ → ℝ) (hm : Measurable μd) (h0 : ∀ z, 0 ≤ μd z) (F : ℂ → ℝ) :
    ∫ x, F x ∂testMeasPos μd = ∫ x, μd x * F x := by
  rw [testMeasPos, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [ENNReal.toReal_ofReal (h0 x)])

theorem finite_dens {d : ℂ → ℝ} (h : Integrable d) : IsFiniteMeasure (testMeasPos d) :=
  ⟨by
    rw [testMeasPos, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z => Real.ofReal_le_enorm (d z)).trans_lt h.2⟩

theorem N_chart (hf : K3.IsConformalOnto f QuantumZipper.H U) (hg : K3.IsConformalOnto g U QuantumZipper.H) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (hfg : ∀ z ∈ U, f (g z) = z) {G : Set ℂ} (hG : IsOpen G) (hGH : G ⊆ QuantumZipper.H) {ρ : ℂ → ℝ} (hρ : Continuous ρ)
    (h0 : ∀ z, 0 ≤ ρ z) (hρs : HasCompactSupport ρ) :
    N (U ∩ g ⁻¹' G) (testMeasPos ρ) = N G (testMeasPos (push f ρ)) := by
  set D : Set ℂ := U ∩ g ⁻¹' G with hD
  have hDo : IsOpen D := hg.diffOn.continuousOn.isOpen_inter_preimage hg.isOpen hG
  have himg : f '' G = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hf.image_eq ▸ mem_image_of_mem f (hGH hw), by
        show g (f w) ∈ G
        rw [hgf w (hGH hw)]; exact hw⟩
    · rintro ⟨hz, hzG⟩
      exact ⟨g z, hzG, hfg z hz⟩
  have hgD : K3.IsConformalOnto g D G :=
    { isOpen := hDo
      diffOn := hg.diffOn.mono inter_subset_left
      injOn := hg.injOn.mono inter_subset_left
      image_eq := by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz.2
        · intro hw
          refine ⟨f w, himg ▸ mem_image_of_mem f hw, hgf w (hGH hw)⟩
      deriv_ne := fun z hz => hg.deriv_ne z hz.1 }
  have := finite_pos ρ hρ hρs
  rw [← dualNormSq_eq, K3.dualNormSq_conformal hgD, dualNormSq_eq]
  unfold N
  refine iSup_congr fun F => iSup_congr fun hF => ?_
  unfold val
  refine congrArg (fun I : ℝ => ENNReal.ofReal (I ^ 2 / energyAll F)) ?_
  have hFc : Continuous F := hF.1.continuous
  rw [integral_map (hgD.diffOn.continuousOn.aemeasurable hDo.measurableSet) hFc.aestronglyMeasurable,
    integral_dens _ (measurable_push hf hρ) (push_nonneg h0 f)]
  have h1 : ∫ z in D, F (g z) ∂testMeasPos ρ = ∫ z in D, ρ z * F (g z) := by
    rw [testMeasPos, setIntegral_withDensity_eq_setIntegral_toReal_smul hρ.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hDo.measurableSet]
    exact setIntegral_congr_fun hDo.measurableSet fun z _ => by simp [ENNReal.toReal_ofReal (h0 z)]
  have hd : ∀ w ∈ G, HasFDerivWithinAt f (fderiv ℝ f w) G w := fun w hw =>
    ((hf.diffOn.differentiableAt (isOpen_H.mem_nhds (hGH hw))).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have h2 : ∫ z in D, ρ z * F (g z) = ∫ w in G, push f ρ w * F w := by
    rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hG.measurableSet hd (hf.injOn.mono hGH)]
    refine setIntegral_congr_fun hG.measurableSet fun w hw => ?_
    rw [smul_eq_mul, abs_det_fderiv_eq_normSq (hf.diffOn.differentiableAt (isOpen_H.mem_nhds (hGH hw))),
      hgf w (hGH hw), push, indicator_of_mem (hGH hw)]
    ring
  rw [h1, h2]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hw (hF.2.2 h), mul_zero]

/-! ### Cut-offs in `QuantumZipper.H` -/

/-- Compactly supported in `QuantumZipper.H`, increasing to `1`. -/
def chi (n : ℕ) (w : ℂ) : ℝ := Real.smoothTransition (n * w.im - 1) * Real.smoothTransition (n - ‖w‖ ^ 2)

theorem chi_nonneg (n : ℕ) (w : ℂ) : 0 ≤ chi n w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem chi_le_one (n : ℕ) (w : ℂ) : chi n w ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem chi_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chi n) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)).mul
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem chi_mono (w : ℂ) : Monotone fun n => chi n w := by
  intro n m h
  have h' : (n : ℝ) ≤ m := Nat.cast_le.2 h
  by_cases hw : 0 < w.im
  · refine mul_le_mul (Real.smoothTransition.monotone ?_) (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have := mul_le_mul_of_nonneg_right h' hw.le
    linarith
  · have h0 : chi n w = 0 := by
      have : (n : ℝ) * w.im - 1 ≤ 0 := by
        have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (not_lt.1 hw)
        linarith
      rw [chi, Real.smoothTransition.zero_of_nonpos this, zero_mul]
    exact h0.le.trans (chi_nonneg m w)

def box (n : ℕ) : Set ℂ := Metric.closedBall 0 (n + 1) ∩ {w | 1 ≤ n * w.im}

theorem box_compact (n : ℕ) : IsCompact (box n) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))

theorem box_H (n : ℕ) : box n ⊆ QuantumZipper.H := fun w hw => by
  have h : 1 ≤ (n : ℝ) * w.im := hw.2
  change 0 < w.im
  by_contra hc
  have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (not_lt.1 hc)
  linarith

theorem chi_box {n : ℕ} {w : ℂ} (h : chi n w ≠ 0) : w ∈ box n := by
  have h1 : 0 < (n : ℝ) * w.im - 1 := by
    by_contra hc
    exact h (by rw [chi, Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), zero_mul])
  have h2 : 0 < (n : ℝ) - ‖w‖ ^ 2 := by
    by_contra hc
    exact h (by rw [chi, Real.smoothTransition.zero_of_nonpos (not_lt.1 hc), mul_zero])
  refine ⟨mem_closedBall_zero_iff.2 ?_, show (1 : ℝ) ≤ n * w.im by linarith⟩
  nlinarith [sq_nonneg (‖w‖ - 1), norm_nonneg w]

theorem chi_one {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ QuantumZipper.H) : ∀ᶠ n in atTop, ∀ w ∈ K, chi n w = 1 := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact Eventually.of_forall fun n w hw => by simp [h] at hw
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h Complex.continuous_im.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hz0 : 0 < z.im := hKH hz
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / z.im) (R ^ 2 + 1))] with n hn w hw
  have h1 : 2 / z.im ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have h2 : R ^ 2 + 1 ≤ (n : ℝ) := (le_max_right _ _).trans hn
  have h3 : z.im ≤ w.im := hmin hw
  have h4 : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hR hw)
  have h5 : 2 ≤ (n : ℝ) * w.im := by
    have := (div_le_iff₀ hz0).1 h1
    exact this.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
  have h6 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [chi, Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith),
    one_mul]

theorem chi_tendsto {w : ℂ} (hw : w ∈ QuantumZipper.H) : ∀ᶠ n in atTop, chi n w = 1 := by
  filter_upwards [chi_one (isCompact_singleton (x := w)) (singleton_subset_iff.2 hw)] with n hn
  exact hn w rfl

theorem N_cut {G : Set ℂ} (hGH : G ⊆ QuantumZipper.H) {d : ℂ → ℝ} (hd : Measurable d) (h0 : ∀ z, 0 ≤ d z)
    (hi : Integrable d) (hfin : N G (testMeasPos d) < ⊤) :
    Tendsto (fun n => (N G (testMeasPos fun w => chi n w * d w)).toReal) atTop (𝓝 (N G (testMeasPos d)).toReal) := by
  refine (ENNReal.tendsto_toReal hfin.ne).comp ?_
  have := finite_dens hi
  have hm : ∀ n, Measurable fun w => chi n w * d w := fun n => (chi_smooth n).continuous.measurable.mul hd
  have h0n : ∀ n w, 0 ≤ chi n w * d w := fun n w => mul_nonneg (chi_nonneg n w) (h0 w)
  have hfinn : ∀ n, IsFiniteMeasure (testMeasPos fun w => chi n w * d w) := fun n =>
    finite_dens (hi.mono' (hm n).aestronglyMeasurable (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0n n w)]
      exact mul_le_of_le_one_left (h0 w) (chi_le_one n w)))
  have hmono : Monotone fun n => N G (testMeasPos fun w => chi n w * d w) := fun n m h => by
    have := hfinn m
    exact N_mono_measure G (withDensity_mono (Eventually.of_forall fun w =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (chi_mono w h) (h0 w))))
  have heq : (⨆ n, N G (testMeasPos fun w => chi n w * d w)) = N G (testMeasPos d) := by
    refine le_antisymm (iSup_le fun n => N_mono_measure G (withDensity_mono (Eventually.of_forall fun w =>
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (h0 w) (chi_le_one n w))))) (iSup₂_le fun F hF => ?_)
    obtain ⟨n, hn⟩ := (chi_one hF.2.1 (hF.2.2.trans hGH)).exists
    refine le_iSup_of_le n (le_iSup₂_of_le F hF (le_of_eq ?_))
    unfold val
    refine congrArg (fun I : ℝ => ENNReal.ofReal (I ^ 2 / energyAll F)) ?_
    rw [integral_dens _ hd h0, integral_dens _ (hm n) (h0n n)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show d x * F x = chi n x * d x * F x
    by_cases hx : x ∈ tsupport F
    · rw [hn x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  exact heq ▸ tendsto_atTop_iSup hmono

/-! ### The identity -/

/-- The covariances of the cut tests in the half plane tend to the covariance of the plane test in `U` (a step of `chart_identity`). -/
theorem chart_cov
    (hf : K3.IsConformalOnto f QuantumZipper.H U) (hg : K3.IsConformalOnto g U QuantumZipper.H) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (hfg : ∀ z ∈ U, f (g z) = z) (hfinU : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ → N U (testMeasPos ρ) < ⊤)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφs : HasCompactSupport φ) :
    ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H →
      Tendsto (fun n => zeroGFFTestCov G (fun w => chi n w * push f φ w) (fun w => chi n w * push f φ w)) atTop
        (𝓝 (zeroGFFTestCov (U ∩ g ⁻¹' G) φ φ)) := by
  set ψ : ℂ → ℝ := push f φ with hψ
  set ψn : ℕ → ℂ → ℝ := fun n w => chi n w * ψ w with hψn
  have hψm : Measurable ψ := measurable_push hf hφ.continuous
  have hzero : ∀ n, ∀ w ∉ box n, ψn n w = 0 := fun n w hw => by
    have : chi n w = 0 := by_contra fun h => hw (chi_box h)
    simp [hψn, this]
  have hmem : ∀ n, ψn n ∈ zeroSpace QuantumZipper.H := by
    intro n
    have hsupp : Function.support (ψn n) ⊆ box n := fun w hw => by_contra fun h => hw (hzero n w h)
    refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (box_compact n) hsupp,
      (closure_minimal hsupp (box_compact n).isClosed).trans (box_H n)⟩
    exact K3.contDiff_of_contDiffOn_of_support_subset isOpen_H (box_compact n) (box_H n)
      ((chi_smooth n).contDiffOn.mul (contDiffOn_push hf hφ)) (hzero n)
  -- the densities of the three parts
  have hparts : ∀ (ρ : ℂ → ℝ), Continuous ρ → HasCompactSupport ρ → (∀ z, 0 ≤ ρ z) → ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H →
      Tendsto (fun n => (N G (testMeasPos fun w => chi n w * push f ρ w)).toReal) atTop
        (𝓝 (N (U ∩ g ⁻¹' G) (testMeasPos ρ)).toReal) := by
    intro ρ hρ hρs h0 G hG hGH
    have hint : Integrable (push f ρ) := by
      unfold push
      rw [integrable_indicator_iff isOpen_H.measurableSet]
      exact (change_int hf ρ).1 (hρ.integrable_of_hasCompactSupport hρs).integrableOn
    rw [N_chart hf hg hgf hfg hG hGH hρ h0 hρs]
    refine N_cut hGH (measurable_push hf hρ) (push_nonneg h0 f) hint ?_
    rw [← N_chart hf hg hgf hfg hG hGH hρ h0 hρs]
    exact (IGBlueprint.E3Cells.N_mono inter_subset_left _).trans_lt (hfinU ρ hρ hρs)
  have hmax : ∀ (σ : ℂ → ℝ) (w : ℂ), max (push f σ w) 0 = push f (fun z => max (σ z) 0) w := by
    intro σ w
    by_cases hw : w ∈ QuantumZipper.H
    · simp only [push, indicator_of_mem hw]
      rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
    · simp [push, indicator_of_notMem hw]
  have hneg : ∀ w, -push f φ w = push f (fun z => -φ z) w := fun w => by
    by_cases hw : w ∈ QuantumZipper.H
    · simp only [push, indicator_of_mem hw, mul_neg]
    · simp [push, indicator_of_notMem hw]
  have habs : ∀ w, |push f φ w| = push f (fun z => |φ z|) w := fun w => by
    by_cases hw : w ∈ QuantumZipper.H
    · simp only [push, indicator_of_mem hw]
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖deriv f w‖)]
    · simp [push, indicator_of_notMem hw]
  have hcp : Continuous fun z => max (φ z) 0 := hφ.continuous.max continuous_const
  have hcn : Continuous fun z => max (-φ z) 0 := hφ.continuous.neg.max continuous_const
  have hca : Continuous fun z => |φ z| := hφ.continuous.abs
  have hsp : HasCompactSupport fun z => max (φ z) 0 := hφs.comp_left (g := fun x => max x 0) (by simp)
  have hsn : HasCompactSupport fun z => max (-φ z) 0 := hφs.comp_left (g := fun x => max (-x) 0) (by simp)
  have hsa : HasCompactSupport fun z => |φ z| := hφs.comp_left (g := fun x => |x|) (by simp)
  have := finite_pos φ hφ.continuous hφs
  have := finite_neg φ hφ.continuous hφs
  have hcov : ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H →
      Tendsto (fun n => zeroGFFTestCov G (ψn n) (ψn n)) atTop (𝓝 (zeroGFFTestCov (U ∩ g ⁻¹' G) φ φ)) := by
    intro G hG hGH
    have hA := hparts _ hcp hsp (fun _ => le_max_right _ _) G hG hGH
    have hB := hparts _ hcn hsn (fun _ => le_max_right _ _) G hG hGH
    have hC := hparts _ hca hsa (fun _ => abs_nonneg _) G hG hGH
    rw [cov_eq _ φ hφ.continuous]
    refine (((hA.const_mul 2).add (hB.const_mul 2)).sub hC).congr fun n => ?_
    have hc : Continuous (ψn n) := (hmem n).1.continuous
    have := finite_pos (ψn n) hc (hmem n).2.1
    have := finite_neg (ψn n) hc (hmem n).2.1
    rw [cov_eq G (ψn n) hc]
    have e1 : (fun z => max (ψn n z) 0) = fun w => chi n w * push f (fun z => max (φ z) 0) w := by
      funext w
      rw [← hmax, hψn, mul_max_of_nonneg _ _ (chi_nonneg n w), mul_zero]
    have e2 : (fun z => max (-ψn n z) 0) = fun w => chi n w * push f (fun z => max (-φ z) 0) w := by
      funext w
      rw [← hmax (fun z => -φ z), ← hneg, mul_max_of_nonneg _ _ (chi_nonneg n w), mul_zero, mul_neg]
    have e3 : (fun z => |ψn n z|) = fun w => chi n w * push f (fun z => |φ z|) w := by
      funext w
      rw [← habs, hψn]
      show |chi n w * push f φ w| = chi n w * |push f φ w|
      rw [abs_mul, abs_of_nonneg (chi_nonneg n w)]
    rw [e1, e2, e3]
  exact hcov

/-- The covariances of the cut tests are not negative (a step of `chart_identity`). -/
theorem chart_nn
    (hf : K3.IsConformalOnto f QuantumZipper.H U) (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H → ∀ n, 0 ≤ zeroGFFTestCov G (fun w => chi n w * push f φ w) (fun w => chi n w * push f φ w) := by
  set ψ : ℂ → ℝ := push f φ with hψ
  set ψn : ℕ → ℂ → ℝ := fun n w => chi n w * ψ w with hψn
  have hψm : Measurable ψ := measurable_push hf hφ.continuous
  have hzero : ∀ n, ∀ w ∉ box n, ψn n w = 0 := fun n w hw => by
    have : chi n w = 0 := by_contra fun h => hw (chi_box h)
    simp [hψn, this]
  have hmem : ∀ n, ψn n ∈ zeroSpace QuantumZipper.H := by
    intro n
    have hsupp : Function.support (ψn n) ⊆ box n := fun w hw => by_contra fun h => hw (hzero n w h)
    refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (box_compact n) hsupp,
      (closure_minimal hsupp (box_compact n).isClosed).trans (box_H n)⟩
    exact K3.contDiff_of_contDiffOn_of_support_subset isOpen_H (box_compact n) (box_H n)
      ((chi_smooth n).contDiffOn.mul (contDiffOn_push hf hφ)) (hzero n)
  have hnn : ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H → ∀ n, 0 ≤ zeroGFFTestCov G (ψn n) (ψn n) := by
    intro G hG hGH n
    have hc : Continuous (ψn n) := (hmem n).1.continuous
    have hs := (hmem n).2.1
    have := finite_pos (ψn n) hc hs
    have := finite_neg (ψn n) hc hs
    have htop : ∀ σ : ℂ → ℝ, Continuous σ → HasCompactSupport σ → tsupport σ ⊆ QuantumZipper.H →
        N G (testMeasPos σ) < ⊤ := fun σ hσ hσs _ => by
      have := finite_pos σ hσ hσs
      refine lt_of_le_of_lt ?_ (N_lt_top_H hG hGH σ hσ hσs)
      exact le_rfl
    refine cov_self_nonneg G (ψn n) (htop _ hc hs (hmem n).2.2) ?_
    rw [testMeasNeg_eq]
    exact N_lt_top_H hG hGH _ hc.neg hs.neg
  exact hnn

/-- The characteristic function of a Gaussian depends continuously on mean and variance (a step of `chart_identity`). -/
theorem chart_cg {x v : ℕ → ℝ} {X V : ℝ} (hx : Tendsto x atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 V)) :
    Tendsto (fun n => charGaussian (x n) (v n)) atTop (𝓝 (charGaussian X V)) := by
  have h1 : Tendsto (fun n => Complex.I * ((x n : ℝ) : ℂ)) atTop (𝓝 (Complex.I * (X : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto X).comp hx).const_mul Complex.I
  have h2 : Tendsto (fun n => ((v n : ℝ) : ℂ) / 2) atTop (𝓝 ((V : ℂ) / 2)) :=
    ((Complex.continuous_ofReal.tendsto V).comp hv).div_const 2
  exact (Complex.continuous_exp.tendsto (Complex.I * (X : ℂ) - (V : ℂ) / 2)).comp (h1.sub h2)

theorem chart_ne (x v : ℝ) : charGaussian x v ≠ 0 := by
  unfold charGaussian
  exact Complex.exp_ne_zero _

/-- The means against the cut tests tend to the mean against the plane test (a step of `chart_identity`). -/
theorem chart_mean
    (hf : K3.IsConformalOnto f QuantumZipper.H U) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ∀ F : ℂ → ℝ, IntegrableOn (fun z => F (g z) * φ z) U →
      Tendsto (fun n => ∫ w, F w * (chi n w * push f φ w)) atTop (𝓝 (∫ z in U, F (g z) * φ z)) := by
  set ψ : ℂ → ℝ := push f φ with hψ
  set ψn : ℕ → ℂ → ℝ := fun n w => chi n w * ψ w with hψn
  have hψm : Measurable ψ := measurable_push hf hφ.continuous
  have hzero : ∀ n, ∀ w ∉ box n, ψn n w = 0 := fun n w hw => by
    have : chi n w = 0 := by_contra fun h => hw (chi_box h)
    simp [hψn, this]
  -- the means
  have hlim : ∀ F : ℂ → ℝ, IntegrableOn (fun z => F (g z) * φ z) U →
      Tendsto (fun n => ∫ w, F w * ψn n w) atTop (𝓝 (∫ z in U, F (g z) * φ z)) := by
    intro F hF
    have hFH : ∀ w ∈ QuantumZipper.H, ‖deriv f w‖ ^ 2 * (F (g (f w)) * φ (f w)) = F w * ψ w := fun w hw => by
      rw [hgf w hw, hψ, push, indicator_of_mem hw]; ring
    have hout : ∀ w ∉ QuantumZipper.H, F w * ψ w = 0 := fun w hw => by simp [hψ, push, indicator_of_notMem hw]
    have hint : Integrable fun w => F w * ψ w := by
      have h1 : IntegrableOn (fun w => F w * ψ w) QuantumZipper.H :=
        ((change_int hf _).1 hF).congr_fun hFH isOpen_H.measurableSet
      exact h1.integrable_of_forall_notMem_eq_zero hout
    have hval : ∫ z in U, F (g z) * φ z = ∫ w, F w * ψ w := by
      rw [change hf, ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      exact setIntegral_congr_fun isOpen_H.measurableSet hFH
    rw [hval]
    have e : ∀ n w, F w * ψn n w = chi n w * (F w * ψ w) := fun n w => by simp only [hψn]; ring
    refine tendsto_integral_of_dominated_convergence (fun w => ‖F w * ψ w‖) (fun n => ?_) hint.norm
      (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · simp only [e]
      exact (chi_smooth n).continuous.aestronglyMeasurable.mul hint.1
    · rw [e, norm_mul, Real.norm_eq_abs, abs_of_nonneg (chi_nonneg n w)]
      exact mul_le_of_le_one_left (norm_nonneg _) (chi_le_one n w)
    · by_cases hw : w ∈ QuantumZipper.H
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [chi_tendsto hw] with n hn
        rw [e, hn, one_mul]
      · simp only [e, hout w hw, mul_zero]
        exact tendsto_const_nhds
  exact hlim

/-- **The identity of a chamber through its chart.** If in `QuantumZipper.H`, for every smooth test `ψ` of compact support, the
average over a closed set `K ω` of the characteristic function of the field off `K ω` with mean `M ω` is that of the
field with mean `m`, then the same holds in `U = f(QuantumZipper.H)` for every plane test `φ` (read through the chart `g`), after
subtracting the same function `a` from both means. -/
theorem chart_identity {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hf : K3.IsConformalOnto f QuantumZipper.H U) (hg : K3.IsConformalOnto g U QuantumZipper.H) (hgf : ∀ w ∈ QuantumZipper.H, g (f w) = w)
    (hfg : ∀ z ∈ U, f (g z) = z) (hfinU : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ → N U (testMeasPos ρ) < ⊤)
    (K : Ω → Set ℂ) (hK : ∀ ω, IsClosed (K ω))
    (M : Ω → ℂ → ℝ) (m a : ℂ → ℝ)
    (hid : ∀ ψ ∈ zeroSpace QuantumZipper.H, ∫ ω, charGaussian (∫ w, M ω w * ψ w) (zeroGFFTestCov (QuantumZipper.H \ K ω) ψ ψ) ∂ν =
      charGaussian (∫ w, m w * ψ w) (zeroGFFTestCov QuantumZipper.H ψ ψ))
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφs : HasCompactSupport φ)
    (hMi : ∀ᵐ ω ∂ν, IntegrableOn (fun z => M ω (g z) * φ z) U) (hmi : IntegrableOn (fun z => m (g z) * φ z) U)
    (hai : IntegrableOn (fun z => a z * φ z) U) :
    ∫ ω, charGaussian (∫ z in U, (M ω (g z) - a z) * φ z) (zeroGFFTestCov (U \ g ⁻¹' K ω) φ φ) ∂ν =
      charGaussian (∫ z in U, (m (g z) - a z) * φ z) (zeroGFFTestCov U φ φ) := by
  set ψ : ℂ → ℝ := push f φ with hψ
  set ψn : ℕ → ℂ → ℝ := fun n w => chi n w * ψ w with hψn
  have hψm : Measurable ψ := measurable_push hf hφ.continuous
  have hzero : ∀ n, ∀ w ∉ box n, ψn n w = 0 := fun n w hw => by
    have : chi n w = 0 := by_contra fun h => hw (chi_box h)
    simp [hψn, this]
  have hmem : ∀ n, ψn n ∈ zeroSpace QuantumZipper.H := by
    intro n
    have hsupp : Function.support (ψn n) ⊆ box n := fun w hw => by_contra fun h => hw (hzero n w h)
    refine ⟨?_, HasCompactSupport.of_support_subset_isCompact (box_compact n) hsupp,
      (closure_minimal hsupp (box_compact n).isClosed).trans (box_H n)⟩
    exact K3.contDiff_of_contDiffOn_of_support_subset isOpen_H (box_compact n) (box_H n)
      ((chi_smooth n).contDiffOn.mul (contDiffOn_push hf hφ)) (hzero n)
  have hcov : ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H →
      Tendsto (fun n => zeroGFFTestCov G (ψn n) (ψn n)) atTop (𝓝 (zeroGFFTestCov (U ∩ g ⁻¹' G) φ φ)) :=
    chart_cov hf hg hgf hfg hfinU φ hφ hφs
  have hnn : ∀ G : Set ℂ, IsOpen G → G ⊆ QuantumZipper.H → ∀ n, 0 ≤ zeroGFFTestCov G (ψn n) (ψn n) :=
    chart_nn hf φ hφ
  -- the means
  have hlim : ∀ F : ℂ → ℝ, IntegrableOn (fun z => F (g z) * φ z) U →
      Tendsto (fun n => ∫ w, F w * ψn n w) atTop (𝓝 (∫ z in U, F (g z) * φ z)) := chart_mean hf hgf φ hφ
  have hcg : ∀ {x v : ℕ → ℝ} {X V : ℝ}, Tendsto x atTop (𝓝 X) → Tendsto v atTop (𝓝 V) →
      Tendsto (fun n => charGaussian (x n) (v n)) atTop (𝓝 (charGaussian X V)) := chart_cg
  have hne : ∀ x v : ℝ, charGaussian x v ≠ 0 := chart_ne
  -- the limit in `n`
  have hmain : ∫ ω, charGaussian (∫ z in U, M ω (g z) * φ z) (zeroGFFTestCov (U \ g ⁻¹' K ω) φ φ) ∂ν =
      charGaussian (∫ z in U, m (g z) * φ z) (zeroGFFTestCov U φ φ) := by
    have hset : ∀ ω, U ∩ g ⁻¹' (QuantumZipper.H \ K ω) = U \ g ⁻¹' K ω := fun ω => by
      ext z
      constructor
      · rintro ⟨hz, _, h⟩
        exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        exact ⟨hz, hg.image_eq ▸ mem_image_of_mem g hz, h⟩
    have hsetH : U ∩ g ⁻¹' QuantumZipper.H = U :=
      inter_eq_left.2 fun z hz => show g z ∈ (QuantumZipper.H : Set ℂ) from hg.image_eq ▸ mem_image_of_mem g hz
    have hR : Tendsto (fun n => charGaussian (∫ w, m w * ψn n w) (zeroGFFTestCov QuantumZipper.H (ψn n) (ψn n))) atTop
        (𝓝 (charGaussian (∫ z in U, m (g z) * φ z) (zeroGFFTestCov U φ φ))) := by
      have h := hcov QuantumZipper.H isOpen_H subset_rfl
      rw [hsetH] at h
      exact hcg (hlim m hmi) h
    refine tendsto_nhds_unique ?_ (hR.congr fun n => (hid _ (hmem n)).symm)
    have hG : ∀ ω, IsOpen (QuantumZipper.H \ K ω) := fun ω => isOpen_H.sdiff (hK ω)
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · refine (Integrable.of_integral_ne_zero ?_).1
      rw [hid _ (hmem n)]
      exact hne _ _
    · exact norm_charGaussian_le (hnn _ (hG ω) sdiff_subset n)
    · filter_upwards [hMi] with ω hω
      have h := hcov _ (hG ω) sdiff_subset
      rw [hset] at h
      exact hcg (hlim _ hω) h
  -- the winding
  have hshift : ∀ (F : ℂ → ℝ), IntegrableOn (fun z => F (g z) * φ z) U → ∀ v,
      charGaussian (∫ z in U, (F (g z) - a z) * φ z) v =
        Complex.exp (-(Complex.I * (∫ z in U, a z * φ z : ℝ))) * charGaussian (∫ z in U, F (g z) * φ z) v := by
    intro F hF v
    have e : ∫ z in U, (F (g z) - a z) * φ z = (∫ z in U, F (g z) * φ z) - ∫ z in U, a z * φ z := by
      rw [← integral_sub hF hai]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [e]
    unfold charGaussian
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift m hmi, ← hmain, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hMi] with ω hω
  exact hshift _ hω _

end IGBlueprint.E3Chart

