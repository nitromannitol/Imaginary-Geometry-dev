import IGBlueprint.Lib.N43_5FinJoi
import IGBlueprint.Lib.N25_5FinMoment
import InteractingSLE.GFF.LocalSets.SubdomainCov
import InteractingSLE.GFF.LocalSets.GermCutoff

/-!
# Node 43.5, `FillStep`: tests near the removed set

`green_small`: the variance of a bounded test in the open set `W` is at most a constant times the area of the part of `W` where the
test is not zero. `near_mean`: on an event of the first record on which the variance of the test is at most `c ^ 2`, the means given
the first record and given a finer record differ by at most `c` in `L¹`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint

/-- Cauchy--Schwarz on a set of finite area. -/
theorem sq_setIntegral_le {E : Set ℂ} (hE : volume E ≠ ⊤) {f : ℂ → ℝ} (h1 : IntegrableOn f E) (h2 : IntegrableOn (fun z => f z ^ 2) E) :
    (∫ z in E, f z) ^ 2 ≤ volume.real E * ∫ z in E, f z ^ 2 := by
  have hc : IntegrableOn (fun _ : ℂ => (1 : ℝ)) E := integrableOn_const hE
  have key : ∀ t : ℝ, 0 ≤ volume.real E * (t * t) + (-2 * ∫ z in E, f z) * t + ∫ z in E, f z ^ 2 := fun t => by
    have h3 : 0 ≤ ∫ z in E, (f z - t) ^ 2 := integral_nonneg fun z => sq_nonneg _
    have e : (fun z => (f z - t) ^ 2) = fun z => f z ^ 2 - 2 * t * f z + t ^ 2 * 1 := by funext z; ring
    have a1 : ∫ z in E, (f z ^ 2 - 2 * t * f z + t ^ 2 * 1) = (∫ z in E, (f z ^ 2 - 2 * t * f z)) + ∫ z in E, t ^ 2 * 1 :=
      integral_add (h2.sub (h1.const_mul (2 * t))) (hc.const_mul (t ^ 2))
    have a2 : ∫ z in E, (f z ^ 2 - 2 * t * f z) = (∫ z in E, f z ^ 2) - ∫ z in E, 2 * t * f z := integral_sub h2 (h1.const_mul (2 * t))
    rw [e, a1, a2, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at h3
    linarith
  have h4 := discrim_le_zero key
  unfold discrim at h4
  nlinarith

/-- The constant of `green_small`. -/
def cst (R : ℝ) : ℝ := 2 * R * R * (2 * π)

/-- **The variance of a test with a small support in `W`.** -/
theorem green_small {W : Set ℂ} (hW : IsOpen W) (hWH : W ⊆ H) (η : HTest) {B R : ℝ} (hR : 0 < R) (hb : ∀ z, |η z| ≤ B)
    (hs : ∀ z ∉ ball (0 : ℂ) R, η z = 0) :
    greenCov W η η ≤ B ^ 2 * cst R * volume.real (W ∩ {z | η z ≠ 0}) := by
  set E := W ∩ {z | η z ≠ 0} with hE
  have hEb : E ⊆ ball 0 R := fun z hz => by
    by_contra h
    exact hz.2 (hs z h)
  have hEm : MeasurableSet E := hW.measurableSet.inter (isOpen_ne_fun η.continuous continuous_const).measurableSet
  have hEf : volume E ≠ ⊤ := ((measure_mono hEb).trans_lt measure_ball_lt_top).ne
  have hC : 0 ≤ cst R := by unfold cst; positivity
  have hB0 : 0 ≤ B ^ 2 * cst R * volume.real E := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hB0]
  refine (InteractingSLE.LocalSets.ofReal_zeroGFFTestCov_eq_iSup hW hWH η).le.trans (iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hf, hpos⟩ := hf
  rw [div_le_iff₀ hpos]
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have hfc := hf1.continuous
  have hfsq : HasCompactSupport (fun z => f z ^ 2) := hf.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  have i1 : Integrable f := hfc.integrable_of_hasCompactSupport hf.2.1
  have i2 : Integrable (fun z => f z ^ 2) := (hfc.pow 2).integrable_of_hasCompactSupport hfsq
  have hout : ∀ z ∉ W, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
  have e1 : ∫ z, η z * f z = ∫ z in E, η z * f z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      by_cases h : z ∈ W
      · have h0 : η z = 0 := by
          by_contra h0
          exact hz ⟨h, h0⟩
        rw [h0, zero_mul]
      · rw [hout z h, mul_zero]).symm
  have i3 : Integrable fun z => η z * f z := (η.continuous.mul hfc).integrable_of_hasCompactSupport hf.2.1.mul_left
  have h1 : |∫ z in E, η z * f z| ≤ B * ∫ z in E, |f z| := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono i3.abs.integrableOn (i1.abs.const_mul B).integrableOn fun z => ?_)
    show |η z * f z| ≤ B * |f z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
  have h2 := sq_setIntegral_le hEf i1.abs.integrableOn (by simpa only [sq_abs] using i2.integrableOn)
  simp only [sq_abs] at h2
  have h3 : ∫ z in E, f z ^ 2 ≤ ∫ z in ball (0 : ℂ) R, f z ^ 2 :=
    setIntegral_mono_set i2.integrableOn (ae_of_all _ fun z => sq_nonneg _) (Eventually.of_forall hEb)
  have h4 := QuantumZipper.K3.integral_sq_ball_le hf1 hf.2.1 (fun z hz => hout z fun h => by
    have h5 : 0 < z.im := hWH h
    linarith) 0 hR
  rw [Complex.zero_im, abs_zero, zero_add] at h4
  have h5 : ∫ z, ‖fderiv ℝ f z‖ ^ 2 = 2 * π * InteractingSLE.LocalSets.energyC f := by
    unfold InteractingSLE.LocalSets.energyC
    field_simp
  rw [h5] at h4
  have h6 : (∫ z, η z * f z) ^ 2 ≤ B ^ 2 * (∫ z in E, |f z|) ^ 2 := by
    rw [e1, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc (∫ z, η z * f z) ^ 2 ≤ B ^ 2 * (volume.real E * ∫ z in E, f z ^ 2) :=
        h6.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg B))
    _ ≤ B ^ 2 * (volume.real E * (2 * R * R * (2 * π * InteractingSLE.LocalSets.energyC f))) := by
        gcongr
        exact h3.trans h4
    _ = _ := by unfold cst; ring

/-! ### The two means -/

variable {P : Measure HField} {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y'] {F : HField → Y} {S : Y → Set ℂ}
  {T : HField → HField} {F' : HField → Y'} {S' : Y' → Set ℂ} {M : HField → HField}

theorem Kern.condExp_apply (k : Kern P F S T) {m : ℂ → ℝ} (hfd : GFF P id m) (φ : HTest) :
    P[fun h : HField => h φ | readSigma P F] =ᵐ[P] fun h => T h φ := by
  have hP : IsProbabilityMeasure P := hfd.1
  exact N4_5M.condExp_of_greenGiven k.green (k.isOpen.mono fun h hh => ⟨hh, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hfd φ)

theorem Kern.integrable_apply (k : Kern P F S T) {m : ℂ → ℝ} (hfd : GFF P id m) (φ : HTest) : Integrable (fun h => T h φ) P :=
  (integrable_congr (k.condExp_apply hfd φ)).1 integrable_condExp

/-- **The means given two records**, for a test of small variance given the first record. -/
theorem near_mean (k : Kern P F S T) (k' : Kern P F' S' M) {m : ℂ → ℝ} (hfd : GFF P id m) (hle : readSigma P F ≤ readSigma P F')
    (η : HTest) {A : Set HField} (hA : MeasurableSet[readSigma P F] A) {c : ℝ} (hc : 0 < c)
    (hv : ∀ᵐ h ∂P, h ∈ A → greenCov (H \ S (F h)) η η ≤ c ^ 2) :
    ∫ h in A, |M h η - T h η| ∂P ≤ c * P.real A := by
  have hP : IsProbabilityMeasure P := hfd.1
  have hG := N30_2Ker.readSigma_le (P := P) F
  have hG' := N30_2Ker.readSigma_le (P := P) F'
  have hAm : MeasurableSet A := hG _ hA
  have ih : Integrable (fun h : HField => h η) P := N26_1Fin.gff_integrable hfd η
  have iT := k.integrable_apply hfd η
  have iY : Integrable (fun h : HField => h η - T h η) P := ih.sub iT
  -- the mean of the difference given the finer record
  have h1 : P[fun h : HField => h η - T h η | readSigma P F'] =ᵐ[P] fun h => M h η - T h η := by
    have hTm : AEStronglyMeasurable[readSigma P F'] (fun h => T h η) P :=
      ⟨_, stronglyMeasurable_condExp.mono hle, (k.condExp_apply hfd η).symm⟩
    have h2 := condExp_of_aestronglyMeasurable' hG' hTm iT
    filter_upwards [condExp_sub ih iT (readSigma P F'), k'.condExp_apply hfd η, h2] with h a1 a2 a3
    have e : P[fun h : HField => h η - T h η | readSigma P F'] h = P[(fun h : HField => h η) - fun h => T h η | readSigma P F'] h := rfl
    rw [e, a1, Pi.sub_apply, a2, a3]
  have h2 : ∫ h in A, |M h η - T h η| ∂P ≤ ∫ h in A, |h η - T h η| ∂P := by
    refine le_trans (le_of_eq ?_) (setIntegral_abs_condExp_le (m := readSigma P F') (hle _ hA) fun h : HField => h η - T h η)
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h1] with h hh
    rw [hh]
  -- the second moment
  have hsp := (k.split m).2.2.2.2
  have h3 := N25_5Fin.lintegral_sq_le hG hsp η hA (C := c ^ 2) (sq_nonneg c) (by
    filter_upwards [hv, k.isOpen, k.points_dom] with h a1 a2 a3 hh t
    show greenCov (points (k.dom h)) _ _ ≤ _
    rw [a3]
    have e := InteractingSLE.LocalSets.zeroGFFTestCov_smul_self a2 sdiff_subset t η
    exact (le_of_eq e).trans (mul_le_mul_of_nonneg_left (a1 hh) (sq_nonneg t)))
  have h4 : ∫⁻ h in A, ENNReal.ofReal ((h η - T h η) ^ 2) ∂P ≤ ENNReal.ofReal (c ^ 2) * P A := h3
  have hfin : ENNReal.ofReal (c ^ 2) * P A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have m2 : AEStronglyMeasurable (fun h : HField => (h η - T h η) ^ 2) (P.restrict A) := (iY.1.pow 2).restrict
  have i2 : IntegrableOn (fun h : HField => (h η - T h η) ^ 2) A P := by
    refine ⟨m2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact h4.trans_lt (lt_top_iff_ne_top.2 hfin)
  have h5 : ∫ h in A, (h η - T h η) ^ 2 ∂P ≤ c ^ 2 * P.real A := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) m2]
    refine (ENNReal.toReal_mono hfin h4).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg c)]
    rfl
  have h6 : ∫ h in A, |h η - T h η| ∂P ≤ ∫ h in A, ((2 * c)⁻¹ * (h η - T h η) ^ 2 + c / 2) ∂P := by
    refine setIntegral_mono iY.abs.integrableOn ((i2.const_mul _).add (integrable_const _)) fun h => ?_
    have h7 := sq_nonneg (|h η - T h η| - c)
    rw [sub_sq, sq_abs] at h7
    show |h η - T h η| ≤ (2 * c)⁻¹ * (h η - T h η) ^ 2 + c / 2
    rw [← sub_nonneg]
    have e : (2 * c)⁻¹ * (h η - T h η) ^ 2 + c / 2 - |h η - T h η| =
        (2 * c)⁻¹ * ((h η - T h η) ^ 2 - 2 * |h η - T h η| * c + c ^ 2) := by field_simp; ring
    rw [e]
    exact mul_nonneg (by positivity) h7
  refine h2.trans (h6.trans ?_)
  rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, smul_eq_mul]
  have h8 : (2 * c)⁻¹ * ∫ h in A, (h η - T h η) ^ 2 ∂P ≤ (2 * c)⁻¹ * (c ^ 2 * P.real A) :=
    mul_le_mul_of_nonneg_left h5 (by positivity)
  have e : (2 * c)⁻¹ * (c ^ 2 * P.real A) = c / 2 * P.real A := by field_simp
  linarith

end IGBlueprint.Lib.N43_5Fin
