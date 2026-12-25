import MoT.S07CF
import MoT.S07CG
import MoT.S07CL

/-!
# 7.3, part N: the core

* `char_end`, `char_start`: the characteristic functions at the two ends in terms of the exponential;
* `core`: the statement of 7.3 for a driver `Y` of `𝓕` whose restart at `σ` is `γ B' - r ∫ ζ` on `[0, T - σ]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open InteractingSLE InteractingSLE.Ito InteractingSLE.Sec2.Restart
open QuantumZipper
open MoT.S03F1 (kerH pair Model)
open scoped NNReal

namespace MoT.S07C

/-- The mean `(2/γ) log|z| - (r/γ) log|z - Z|`. -/
def mn (γ r Z : ℝ) (z : ℂ) : ℝ := 2 / γ * Real.log ‖z‖ - r / γ * Real.log ‖z - Z‖

/-- The part of the tested mean which comes from the force point. -/
def fc (γ r : ℝ) (φ : ℂ → ℝ) (Z : ℝ) : ℂ := Complex.exp (Complex.I * ((-(r / γ * ∫ z, φ z * Real.log ‖z - Z‖) : ℝ) : ℂ))

variable {γ r δ : ℝ} {φ : Test hWin}

theorem char_end {W ζ Z : ℝ → ℝ} {t : ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hζ : IntervalIntegrable ζ volume 0 t) (hZ : ∀ s ∈ Icc 0 t, Z s = Z 0 - 2 * (∫ x in (0 : ℝ)..s, ζ x) - W s)
    (hZζ : r ≠ 0 → ∀ᵐ s, s ∈ Icc 0 t → Z s ≠ 0 ∧ ζ s = (Z s)⁻¹) (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) :
    charGaussian (∫ z, (mn γ r (Z t) (revMap W t z) + corr γ (revMap W t) z) * φ z)
      (pair (fun z w => kerH (revMap W t z) (revMap W t w)) φ φ) =
      ((Real.exp (-(pair kerH φ φ) / 2) : ℝ) : ℂ) * EE γ r W ζ δ φ t * fc γ r φ (Z 0) := by
  unfold mn
  rw [NN_eq hW hW0 hδ ht hζ hZ hZζ φ.continuous φ.hasCompactSupport hs, AA_eq hW hW0 hδ ht φ hs, charGaussian, EE, fc,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem char_start {W ζ : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) (hδ : 0 < δ) (Z : ℝ)
    (hs : ∀ z ∈ tsupport φ, δ ≤ z.im) :
    ((Real.exp (-(pair kerH φ φ) / 2) : ℝ) : ℂ) * EE γ r W ζ δ φ 0 * fc γ r φ Z =
      charGaussian (∫ z, mn γ r Z z * φ z) (pair kerH φ φ) := by
  have i1 := S03F4.integrable_mul_test (S05M6.locInt_log 0 (points hWin)) φ
  have i2 := S03F4.integrable_mul_test (S05M6.locInt_log (Z : ℂ) (points hWin)) φ
  have e1 : ∫ z, mn γ r Z z * φ z = 2 / γ * (∫ z, Real.log ‖z - 0‖ * φ z) - r / γ * ∫ z : ℂ, Real.log ‖z - Z‖ * φ z := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [mn, sub_zero]; ring
  have e2 : h0 W δ φ 0 = ∫ z, Real.log ‖z - 0‖ * φ z := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [sub_zero]
    by_cases hz : z ∈ tsupport φ
    · rw [fl_eq le_rfl (hs z hz), OnePointExpansion.revMap_eq_sub_drift W hW (hδ.trans_le (hs z hz)) le_rfl, hW0]
      simp [mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e3 : ∫ z, φ z * Real.log ‖z - Z‖ = ∫ z : ℂ, Real.log ‖z - Z‖ * φ z := by simp only [mul_comm]
  rw [e1, charGaussian, EE, fc, NN, AA, intervalIntegral.integral_same, intervalIntegral.integral_same, e2, e3,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem fc_norm (Z : ℝ) : ‖fc γ r φ Z‖ = 1 := by
  rw [fc, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem fc_meas : Measurable (fc γ r φ) := by
  have h1 : Measurable fun p : ℝ × ℂ => φ p.2 * Real.log ‖p.2 - p.1‖ :=
    (φ.continuous.measurable.comp measurable_snd).mul (Real.measurable_log.comp
      (measurable_snd.sub (Complex.measurable_ofReal.comp measurable_fst)).norm)
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (h2.const_mul _).neg).const_mul _)

theorem mn_loc (Z : ℝ) (S : Set ℂ) : LocallyIntegrableOn (mn γ r Z) S := by
  refine (((S05M6.locInt_log 0 S).smul (2 / γ)).sub ((S05M6.locInt_log (Z : ℂ) S).smul (r / γ))).congr
    (Eventually.of_forall fun z => ?_)
  simp [mn]

theorem exists_delta (φ : Test hWin) : ∃ δ > 0, ∀ z ∈ tsupport φ, δ ≤ z.im := by
  rcases (tsupport φ).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨z, hz, hm⟩ := φ.hasCompactSupport.isCompact.exists_isMinOn h Complex.continuous_im.continuousOn
    exact ⟨z.im, φ.tsupport_subset hz, fun w hw => hm hw⟩

section

variable {Ω : Type}

/-- The flow at a random time is known when the driver and the time are known. -/
theorem meas_F {m : MeasurableSpace Ω} {S : Ω → ℝ → ℝ} (hS : ∀ s, Measurable fun ω => S ω s) (hc : ∀ ω, Continuous (S ω))
    {τ : Ω → ℝ} (hτ : Measurable τ) (h0 : ∀ ω, 0 ≤ τ ω) {z : ℂ} (hz : 0 < z.im) :
    Measurable fun ω => revMap (S ω) (τ ω) z := by
  have h := (meas_fl hS hc hz).comp (f := fun ω => (ω, (τ ω, z))) (measurable_id.prodMk (hτ.prodMk measurable_const))
  convert h using 1
  funext ω
  exact (fl_eq (h0 ω) le_rfl).symm

variable [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}

theorem st_meas {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) : Measurable[hT.measurableSpace] T := by
  have h := (WithTop.measurable_untopA (ι := ℝ≥0)).comp hT.measurable
  exact h

/-- `T - σ` is a stopping time of the restarted filtration. -/
theorem st_sub {σ T : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) :
    IsStoppingTime (restartFiltration 𝓕 σ hσ) fun ω => ((T ω - σ ω : ℝ≥0) : WithTop ℝ≥0) := fun u => by
  have h := hT.measurableSet_stopping_time_le (isStoppingTime_add_const hσ u)
  have e : {ω | ((T ω - σ ω : ℝ≥0) : WithTop ℝ≥0) ≤ u} = {ω | (T ω : WithTop ℝ≥0) ≤ ((σ ω + u : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_ofPred_eq, WithTop.coe_le_coe, tsub_le_iff_left]
  rw [e]; exact h

/-- The driver between `σ` and `T`, frozen after `T`, known at time `T`. -/
theorem frozen {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t, Measurable[𝓕 t] (Y t)) (hYc : ∀ ω, Continuous (Y · ω)) {σ T : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0)) (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (s : ℝ≥0) :
    Measurable[hT.measurableSpace] fun ω => Y (min (σ ω + s) (T ω)) ω := by
  have hp : IsStronglyProgressive 𝓕 Y := StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t => (hY t).stronglyMeasurable) hYc
  have hρ := (isStoppingTime_add_const hσ s).min hT
  have h := measurable_stoppedValue hp hρ
  refine Measurable.mono ?_ (hρ.measurableSpace_mono hT fun ω => min_le_right _ _) le_rfl
  convert h using 1
  funext ω
  simp only [stoppedValue]
  rw [← WithTop.coe_min]; rfl

end

end MoT.S07C
