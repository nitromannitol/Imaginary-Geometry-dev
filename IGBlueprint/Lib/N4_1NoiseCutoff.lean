import IGBlueprint.Lib.N2_2Act
import InteractingSLE.Spec.Sec7.LocalExtDCov
import IGBlueprint.Fields

/-! Ambient tests can be cut off from a lost set in the Green norm. This
uses a local Dirichlet L² bound and never needs a null trace. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology QuantumZipper QuantumZipper.K3
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1

open InteractingSLE.LocalSets InteractingSLE.LocalExt

/-- Ambient Green variance on an open subdomain is controlled by the L²
norm on the surviving part of a compact test support. -/
theorem greenCov_le_local_L2 {D K : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (hK : IsCompact K) {C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ f ∈ zeroSpace D, ∫ z in K ∩ D, f z ^ 2 ≤ C * dirichletEnergyOn D f)
    (φ : HTest) (hφ : tsupport (φ : ℂ → ℝ) ⊆ K) :
    greenCov D φ φ ≤ C * ∫ z in K ∩ D, φ z ^ 2 := by
  have hB : 0 ≤ C * ∫ z in K ∩ D, φ z ^ 2 := mul_nonneg hC (integral_nonneg fun _ => sq_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff hB).1
  rw [ofReal_zeroGFFTestCov_eq_iSup hD hDH φ]
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hf,he⟩ := hf
  rw [div_le_iff₀ he]
  have henergy : dirichletEnergyOn D f = energyC f := energy_eq_of_tsupport_subset hf.2.2
  rw [← henergy]
  have hrestrict : ∫ z, φ z * f z = ∫ z in K ∩ D, φ z * f z := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_cases hzK : z ∈ K
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hz ⟨hzK,hf.2.2 h⟩),mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) (fun h => hzK (hφ h)),zero_mul]
  rw [hrestrict]
  have hmem (g : ℂ → ℝ) (hg : Continuous g) : MemLp g 2 (volume.restrict (K ∩ D)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
      (((hg.pow 2).continuousOn.integrableOn_compact hK).mono_set inter_subset_left)
  have hcs := N2_2Ito.sq_integral_mul_le (hmem φ φ.continuous) (hmem f hf.1.continuous)
  exact hcs.trans ((mul_le_mul_of_nonneg_left (hL2 f hf) (integral_nonneg fun _ => sq_nonneg _)).trans_eq (by ring))

/-- The discarded terms of a bounded smooth approximation tend to zero in
Green variance even when the limiting discrepancy vanishes only on the
surviving open component. -/
theorem greenCov_cutoff_limit {D K : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (hK : IsCompact K) {C L : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ f ∈ zeroSpace D, ∫ z in K ∩ D, f z ^ 2 ≤ C * dirichletEnergyOn D f)
    {φ : ℕ → HTest} (hφ : ∀ n, tsupport (φ n : ℂ → ℝ) ⊆ K)
    (hb : ∀ n z, z ∈ K ∩ D → |φ n z| ≤ L)
    (hlim : ∀ z ∈ K ∩ D, Tendsto (fun n => φ n z) atTop (𝓝 0)) :
    Tendsto (fun n => greenCov D (φ n) (φ n)) atTop (𝓝 0) := by
  let μ := (volume : Measure ℂ).restrict (K ∩ D)
  haveI : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ _).trans_lt
    ((measure_mono (inter_subset_left : K ∩ D ⊆ K)).trans_lt hK.measure_lt_top)⟩
  have hAE := ae_restrict_mem (hK.isClosed.measurableSet.inter hD.measurableSet)
    (μ := (volume : Measure ℂ))
  have hInt : Tendsto (fun n => ∫ z, (φ n z)^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => L^2)
      (fun n => ((φ n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => hAE.mono fun z hz => by
        change ‖(φ n z)^2‖ ≤ L^2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (φ n z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n z hz) 2)
      (hAE.mono fun z hz => by simpa using (hlim z hz).pow 2)
    simpa using h
  refine squeeze_zero (fun n => ?_) (fun n => greenCov_le_local_L2 hD hDH hK hC hL2 _ (hφ n)) ?_
  · unfold greenCov
    rw [zeroGFFTestCov_self_eq_norm_sq hD hDH]
    positivity
  · simpa using hInt.const_mul C

end IGBlueprint.Lib.N4_1
