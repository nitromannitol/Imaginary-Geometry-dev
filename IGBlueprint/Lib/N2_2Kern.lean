import IGBlueprint.Lib.N2_2Vinf

/-!
# Node 2.2, item 6: the Gaussian kernel along the coupling

For every stopping time `τ` of the usual augmentation of the coupling filtration, the predictable
sums of the time integrand converge (`exists_limit_filt`, `ilimF`) to `I_τ(φ)`. The kernel
`kexp a τ I φ ω = charGaussian (a − I ω) (G_τ(φ, φ)(ω))` with `G_τ = vcov` is the exponential
martingale of the printed proof times the constant `e^{i a − G_ℍ(φ,φ)/2}` (`kexp_eq`), so its integrals
over events known at `τ` do not change when `τ` grows (`setIntegral_kexp_eq`). At time `0` the
integral and the remaining form vanish (`predSum_zero`, `vcov_zero`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The Brownian motion of the coupling, set to `0` off its continuity event. -/
def noiseC (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := WholeField.noiseOn B (contSet P B)

theorem brown_filt (hC : SignedCoupling q w P F X B h) : IsFilteredBrownianReal (filt F P) B P :=
  Ito.isFilteredBrownianReal_usualAugmentation hC.2.1.1.1

theorem hasFreeze_noiseC (hC : SignedCoupling q w P F X B h) :
    HasFreeze (filt F P) P (noiseC P B) := by
  have : IsProbabilityMeasure P := hC.1
  exact hasFreeze_noiseOn (brown_filt hC) (contSet_spec hC).2.1

theorem martingale_noiseC (hC : SignedCoupling q w P F X B h) :
    Martingale (noiseC P B) (filt F P) P := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hBm, hB0, -⟩ := contSet_spec hC
  exact (WholeField.martingale_noiseOn (brown_filt hC)
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hBm hB0).1

theorem continuous_noiseC (hC : SignedCoupling q w P F X B h) (ω : Ω) :
    Continuous (noiseC P B · ω) :=
  WholeField.continuous_noiseOn (contSet_spec hC).2.2 ω

theorem isSqMart_noiseC (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) :
    IsSqMart (filt F P) P (stoppedProcess (noiseC P B) τ) (clockA τ) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hBm, hB0, hBc⟩ := contSet_spec hC
  exact isSqMart_stoppedNoise (brown_filt hC)
    (fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t) hBm hB0 hBc hτ

/-- **The predictable sums converge at every stopping time of the coupling filtration.** -/
theorem exists_limit_filt (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    ∃ I : Ω → ℝ, MemLp I 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (noiseC P B) τ)
        (integrand P X φ) n - I) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop I := by
  have : IsProbabilityMeasure P := hC.1
  exact (isSqMart_noiseC hC hτ).exists_limit_predSum hτ.measurable' (isIntegrand_coupling hC φ)

/-- The chosen limit `I_τ(φ)`. -/
def ilimF (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : HTest) : Ω → ℝ :=
  Classical.choose (exists_limit_filt hC hτ φ)

theorem ilimF_spec (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    MemLp (ilimF hC hτ φ) 2 P ∧
      Tendsto (fun n => eLpNorm (predSum (stoppedProcess (noiseC P B) τ)
        (integrand P X φ) n - ilimF hC hτ φ) 2 P) atTop (𝓝 0) ∧
      TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop
        (ilimF hC hτ φ) :=
  Classical.choose_spec (exists_limit_filt hC hτ φ)

/-- The Gaussian kernel with mean `a − I` and the remaining form as variance. -/
def kexp (P : Measure Ω) (X : Ω → Stage) (a : ℝ) (τ : Ω → ℝ≥0∞) (I : Ω → ℝ) (φ : HTest)
    (ω : Ω) : ℂ :=
  charGaussian (a - I ω) (vcov P X τ φ φ ω)

theorem kexp_eq (a : ℝ) (τ : Ω → ℝ≥0∞) (I : Ω → ℝ) (φ : HTest) (ω : Ω) :
    kexp P X a τ I φ ω = charGaussian a (greenCov (points hWin) φ φ) *
      expLim (integrand P X φ) τ I ω := by
  rw [kexp, vcov_self_eq, charGaussian, charGaussian, expLim, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_kexp_le (hC : SignedCoupling q w P F X B h) (a : ℝ) (τ : Ω → ℝ≥0∞) (I : Ω → ℝ)
    (φ : HTest) (ω : Ω) : ‖kexp P X a τ I φ ω‖ ≤ 1 := by
  rw [kexp, charGaussian, Complex.norm_exp]
  have hv := vcov_self_nonneg hC τ φ ω
  have : (Complex.I * ((a - I ω : ℝ) : ℂ) - ((vcov P X τ φ φ ω : ℝ) : ℂ) / 2).re =
      -(vcov P X τ φ φ ω / 2) := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [this, Real.exp_le_one_iff]
  linarith

/-- **The kernel integrals do not change along stopping times.** -/
theorem setIntegral_kexp_eq (hC : SignedCoupling q w P F X B h) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ ≤ τ')
    (φ : HTest) {I I' : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop I)
    (hI' : TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ') (integrand P X φ)) atTop I')
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) (a : ℝ) :
    ∫ ω in A, kexp P X a τ' I' φ ω ∂P = ∫ ω in A, kexp P X a τ I φ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  simp_rw [kexp_eq]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact setIntegral_expLim_eq (hasFreeze_noiseC hC)
    (fun u => ((martingale_noiseC hC).stronglyAdapted u)) (continuous_noiseC hC)
    (isIntegrand_coupling hC φ) hτ hτ' hle hI hI' hA

/-! ### Time zero -/

/-- The zero time. -/
def zeroT : Ω → ℝ≥0∞ := fun _ => 0

theorem predSum_zero (Y : ℝ≥0 → Ω → ℝ) (g : Ω → ℝ → ℝ) (n : ℕ) :
    predSum (stoppedProcess Y zeroT) g n = 0 := by
  funext ω
  simp only [predSum, elemSum, stoppedProcess, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : ∀ x : WithTop ℝ≥0, min x (zeroT ω) = zeroT ω := fun x =>
    min_eq_right (show ((0 : ℝ≥0∞) : WithTop ℝ≥0) ≤ x from bot_le)
  rw [e, e, sub_self, mul_zero]

theorem vcov_zero (φ ψ : HTest) (ω : Ω) :
    vcov P X zeroT φ ψ ω = greenCov (points hWin) φ ψ := by
  have : below zeroT ω ∩ Ioi 0 = ∅ := by
    ext u
    simp only [below, zeroT, mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_empty_iff_false,
      iff_false, not_and]
    intro h
    exact absurd h (not_lt.2 bot_le)
  rw [vcov, this]
  simp

theorem isStoppingTime_zero : IsStoppingTime (filt F P) zeroT :=
  isStoppingTime_const _ 0

theorem tendstoInMeasure_zero [IsFiniteMeasure P] (φ : HTest) :
    TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) zeroT)
      (integrand P X φ)) atTop (fun _ => 0) := by
  have e : ∀ n, predSum (stoppedProcess (noiseC P B) zeroT) (integrand P X φ) n = 0 :=
    fun n => predSum_zero _ _ n
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (Eventually.of_forall fun ω => ?_)
  · rw [e n]; exact aestronglyMeasurable_const
  · simp only [e, Pi.zero_apply]; exact tendsto_const_nhds

theorem kexp_zero (a : ℝ) (φ : HTest) (ω : Ω) :
    kexp P X a zeroT (fun _ => 0) φ ω = charGaussian a (greenCov (points hWin) φ φ) := by
  rw [kexp, vcov_zero, sub_zero]

/-- **From a stopping time to time `0`.** -/
theorem integral_kexp_eq (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) {I : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ)) atTop I)
    (a : ℝ) :
    ∫ ω, kexp P X a τ I φ ω ∂P = charGaussian a (greenCov (points hWin) φ φ) := by
  have : IsProbabilityMeasure P := hC.1
  have h := setIntegral_kexp_eq hC isStoppingTime_zero hτ (fun _ => zero_le) φ
    (tendstoInMeasure_zero φ) hI (A := univ) MeasurableSet.univ a
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [h]
  simp only [kexp_zero, integral_const, probReal_univ, one_smul]

end IGBlueprint.Lib.N2_2Integrand
