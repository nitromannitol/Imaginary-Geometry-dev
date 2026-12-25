import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N30_2AmbientCov

/-!
# IG IV, Theorem 1.7: the Markov property with a fixed window

If the field splits given `G` into a mean and a centred field in a window `V` which does not depend on the sample, then
what is left in `V` is a zero-boundary free field which is independent of `G` (`indep_of_fixed`). It is used for the
small disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A test of a smaller window has the same covariance in the larger one, as a function. -/
theorem coe_asTest {U V : Window} (hVU : V ≤ U) (φ : Test V) : (asTest U φ : ℂ → ℝ) = φ :=
  funext fun z => N4_7.asTest_apply hVU φ z

/-- **The centred field in a fixed window.** -/
theorem indep_of_fixed {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U V : Window} (hV : ZBAdmissible V) (hVU : V ≤ U)
    {Z : Ω → Fld U} (hZ : Measurable Z)
    (hc : ∀ φ : Test U, P[fun ω => cis (Z ω φ) | G] =ᵐ[P] fun _ => charGaussian 0 (greenCov (points V) φ φ)) :
    (∀ E : Set Ω, MeasurableSet[G] E → ∀ B : Set (Fld V), MeasurableSet B →
      P (E ∩ (fun ω => restrictField V (Z ω)) ⁻¹' B) = P E * (gffLaw V fun _ => 0) B) ∧
    P.map (fun ω => restrictField V (Z ω)) = gffLaw V fun _ => 0 := by
  set χ : Ω → Fld V := fun ω => restrictField V (Z ω) with hχ
  have hχm : Measurable χ := (N25_2.measurable_restrictField hVU).comp hZ
  have main : ∀ E : Set Ω, MeasurableSet[G] E → ∀ B : Set (Fld V), MeasurableSet B →
      P (E ∩ χ ⁻¹' B) = P E * (gffLaw V fun _ => 0) B := by
    intro E hE B hB
    by_cases hE0 : P E = 0
    · rw [hE0, zero_mul]
      exact measure_mono_null inter_subset_left hE0
    have hEm : MeasurableSet E := hG _ hE
    have : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hE0
    have hgff : GFF (P[|E]) χ fun _ => 0 := by
      refine N26_1Fin.gff_of_char hV (locallyIntegrable_const (0 : ℝ) |>.locallyIntegrableOn _) hχm fun φ => ?_
      have e : (fun ω => cis (χ ω φ)) = fun ω => cis (Z ω (asTest U φ)) := by
        funext ω
        rw [hχ]
        simp only [N4_7.restrictField_apply hVU]
      have hci : Integrable (fun ω => cis (Z ω (asTest U φ))) P := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
        · have h1 : Measurable fun ω => Z ω (asTest U φ) :=
            (LQGMetric.measurable_distOn_apply _).comp hZ
          exact (Complex.measurable_exp.comp
            ((Complex.measurable_ofReal.comp h1).mul_const Complex.I)).aestronglyMeasurable
        · unfold cis
          rw [Complex.norm_exp_ofReal_mul_I]
      have hint : ∫ ω in E, cis (Z ω (asTest U φ)) ∂P =
          (P.real E : ℂ) * charGaussian 0 (greenCov (points V) φ φ) := by
        rw [← setIntegral_condExp hG hci hE, setIntegral_congr_ae hEm ((hc (asTest U φ)).mono fun _ h _ => h),
          setIntegral_const, coe_asTest hVU φ, Complex.real_smul]
      have h0 : (∫ z, (0 : ℝ) * φ z) = 0 := by simp
      rw [h0, e, ProbabilityTheory.cond, integral_smul_measure, hint]
      have hr : (P E)⁻¹.toReal = (P.real E)⁻¹ := by rw [ENNReal.toReal_inv]; rfl
      have hr0 : (P.real E : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact (ENNReal.toReal_pos hE0 (measure_ne_top _ _)).ne'
      rw [hr, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ hr0]
    have hmap := N27_1.map_eq_gffLaw_of hV (locallyIntegrable_const (0 : ℝ) |>.locallyIntegrableOn _) hgff
    have h1 : P[|E] (χ ⁻¹' B) = (gffLaw V fun _ => 0) B := by
      rw [← hmap, Measure.map_apply hχm hB]
    rw [cond_apply hEm] at h1
    rw [← h1, ← mul_assoc, ENNReal.mul_inv_cancel hE0 (measure_ne_top _ _), one_mul]
  refine ⟨main, Measure.ext fun B hB => ?_⟩
  have := main univ MeasurableSet.univ B hB
  rw [univ_inter, measure_univ, one_mul] at this
  rw [Measure.map_apply hχm hB, this]

/-- A test which vanishes on a window has no variance there. -/
theorem greenCov_out {U V : Window} (hU : ZBAdmissible U) (hVU : V ≤ U) (ψ : Test U)
    (h : ∀ z ∈ points V, ψ z = 0) : greenCov (points V) ψ ψ = 0 := by
  have hVm : MeasurableSet (V : Set ℂ) := V.isOpen.measurableSet
  have e : N30_2AmbientCov.ambientRiesz V ψ = N30_2AmbientCov.ambientRiesz V (0 : Test U) := by
    have hp : (QuantumZipper.testMeasPos ψ).restrict (V : Set ℂ) =
        (QuantumZipper.testMeasPos (0 : Test U)).restrict (V : Set ℂ) := by
      unfold QuantumZipper.testMeasPos
      rw [restrict_withDensity hVm, restrict_withDensity hVm]
      refine withDensity_congr_ae ((ae_restrict_mem hVm).mono fun z hz => ?_)
      show ENNReal.ofReal (ψ z) = ENNReal.ofReal 0
      rw [h z hz]
    have hn : (QuantumZipper.testMeasNeg ψ).restrict (V : Set ℂ) =
        (QuantumZipper.testMeasNeg (0 : Test U)).restrict (V : Set ℂ) := by
      unfold QuantumZipper.testMeasNeg
      rw [restrict_withDensity hVm, restrict_withDensity hVm]
      refine withDensity_congr_ae ((ae_restrict_mem hVm).mono fun z hz => ?_)
      show ENNReal.ofReal (-ψ z) = ENNReal.ofReal (-0)
      rw [h z hz]
    unfold N30_2AmbientCov.ambientRiesz
    rw [hp, hn]
  rw [N26_1Fin.greenCov_eq hU hVU, e, ← N26_1Fin.greenCov_eq hU hVU]
  have := N26_1Fin.greenCov_smul_left hU hVU 0 (0 : Test U) (0 : Test U)
  rwa [zero_smul, zero_mul] at this

/-- **The centred field vanishes outside the window.** -/
theorem out_zero {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U V : Window} (hU : ZBAdmissible U) (hVU : V ≤ U)
    {Z : Ω → Fld U} (hZ : Measurable Z)
    (hc : ∀ φ : Test U, P[fun ω => cis (Z ω φ) | G] =ᵐ[P] fun _ => charGaussian 0 (greenCov (points V) φ φ))
    (ψ : Test U) (h : ∀ z ∈ points V, ψ z = 0) : ∀ᵐ ω ∂P, Z ω ψ = 0 := by
  have h1 : Measurable fun ω => Z ω ψ := (LQGMetric.measurable_distOn_apply _).comp hZ
  have : IsProbabilityMeasure (P.map fun ω => Z ω ψ) := (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
  have law : P.map (fun ω => Z ω ψ) = Measure.dirac 0 := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h2 : ∀ z ∈ points V, (t • ψ : Test U) z = 0 := fun z hz => by
      show t * ψ z = 0
      rw [h z hz, mul_zero]
    have h3 : ∫ ω, cis (Z ω (t • ψ)) ∂P = 1 := by
      rw [← integral_condExp hG, integral_congr_ae (hc (t • ψ)), greenCov_out hU hVU _ h2]
      simp [charGaussian]
    have h4 : (fun ω => cis (Z ω (t • ψ))) = fun ω => Complex.exp ((t : ℂ) * (Z ω ψ : ℂ) * Complex.I) := by
      funext ω
      unfold cis
      rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
    have h5 : charFun (Measure.dirac (0 : ℝ)) t = 1 := by
      rw [charFun_dirac]
      simp
    rw [h5, charFun_apply_real, integral_map h1.aemeasurable (by fun_prop), ← h3, h4]
  have := congrArg (fun μ : Measure ℝ => μ {0}ᶜ) law
  simp only [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl, mem_compl_iff,
    mem_singleton_iff, not_true_eq_false, not_false_eq_true, indicator_of_notMem] at this
  rw [Measure.map_apply h1 (measurableSet_singleton (0 : ℝ)).compl] at this
  exact ae_iff.2 this

/-- **The product representation.** A variable which is known to `G` and the centred field in the window are
independent. -/
theorem map_pair {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hG : G ≤ mΩ) {U V : Window} (hV : ZBAdmissible V) (hVU : V ≤ U)
    {Z : Ω → Fld U} (hZ : Measurable Z)
    (hc : ∀ φ : Test U, P[fun ω => cis (Z ω φ) | G] =ᵐ[P] fun _ => charGaussian 0 (greenCov (points V) φ φ))
    {S : Type} [MeasurableSpace S] {s : Ω → S} (hs : Measurable[G] s) :
    P.map (fun ω => (s ω, restrictField V (Z ω))) = (P.map s).prod (gffLaw V fun _ => 0) := by
  have hsm : Measurable s := hs.mono hG le_rfl
  have hχ : Measurable fun ω => restrictField V (Z ω) := (N25_2.measurable_restrictField hVU).comp hZ
  obtain ⟨main, hlaw⟩ := indep_of_fixed hG hV hVU hZ hc
  have : IsProbabilityMeasure (gffLaw V fun _ => 0) := by
    rw [← hlaw]
    exact (Measure.isProbabilityMeasure_map_iff hχ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map s) := (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply (hsm.prodMk hχ) (hA.prod hB), Measure.map_apply hsm hA]
  exact main (s ⁻¹' A) (hs hA) B hB

end IGBlueprint.PrintedP5
