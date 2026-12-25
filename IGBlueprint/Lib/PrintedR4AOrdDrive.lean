import IGBlueprint.Lib.PrintedR4AExist
import InteractingSLE.Spec.Coupling.StopCharFun
import InteractingSLE.Spec.Coupling.StopFamily
import InteractingSLE.Spec.Coupling.WholeField2Hull
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Sec7.LocalExtGChart

/-!
# The ordinary SLE drive has the properties used for the singular line

Every integrated `SLE_κ(ρ)` evolution whose starting configuration is not at the continuation
threshold satisfies the hypotheses of `OrdinaryDrive`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Coupling LQGMetric

namespace IGBlueprint.PrintedIV.R4A

theorem fwdHull_zero_of_continuousOn_lifetime {w : ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < ζ}) (hw0 : w 0 = 0) (hζ : ζ ≠ 0) :
    fwdHull (fun s : ℝ => w s.toNNReal) ((0 : ℝ≥0) : ℝ) = ∅ := by
  obtain ⟨t, ht0, htζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hζ)
  have ht : 0 < (t : ℝ) := by exact_mod_cast ht0
  have hc : ContinuousOn (fun s : ℝ => w s.toNNReal) (Icc 0 (t : ℝ)) := by
    refine hw.comp continuous_real_toNNReal.continuousOn fun s hs => ?_
    have h1 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    exact lt_of_le_of_lt (by exact_mod_cast h1) htζ
  have h := InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn (W := fun s : ℝ => w s.toNNReal)
    (W' := fun _ => (0 : ℝ)) (t := 0) (t' := (t : ℝ)) hc continuousOn_const le_rfl ht
    (fun s hs => by
      have : s = 0 := le_antisymm hs.2 hs.1
      subst this
      simpa using hw0)
  rw [NNReal.coe_zero, h]
  exact QuantumZipper.RS.fwdHull_zero_eq_empty continuous_const

/-- **The ordinary drive satisfies the hypotheses.** -/
theorem ordinaryDrive_of_evolution {nL nR : ℕ} {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (z : ℂ)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ) (hκ : 0 < κ)
    (hF0 : IsOrderedForceWord xL xR)
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) :
    ∃ (a : ℝ≥0) (T : ℕ → Ω → ℝ≥0),
      OrdinaryDrive κ ρL ρR xL xR z P 𝓕 W VL VR B ζ a T (boundU κ ρL ρR) := by
  have hP : IsProbabilityMeasure P := hE.1.isProbabilityMeasure'
  have hp := hE.2.2.2.2
  have hζ0 : ∀ᵐ ω ∂P, ζ ω ≠ 0 := by
    filter_upwards [hp] with ω h h0
    exact hseed (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h0)
  have hu : ∀ ω s, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω))
      (forceJumpSet (fun i => VL i s ω - W s ω) (fun i => VR i s ω - W s ω))
      (stU κ ρL ρR W VL VR ω s) := fun ω s =>
    extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR)
      (W s ω, fun i => VL i s ω, fun i => VR i s ω)
  have hu₀ : IsBoundedHarmonicExtension (forceBoundaryData κ ρL ρR xL xR) (forceJumpSet xL xR)
      (stU₀ κ ρL ρR xL xR) := by
    have h := extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) (0, xL, xR)
    simp only [sub_zero] at h
    exact h
  have hD : CfDrive P 𝓕 W VL VR ζ := by
    refine ⟨hE.2.1, hE.2.2.1, hE.2.2.2.1, ?_⟩
    filter_upwards [hp] with ω h
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.1⟩
  have hF : CfFacts κ P 𝓕 W ζ (stU κ ρL ρR W VL VR) (stU₀ κ ρL ρR xL xR) := by
    refine ⟨hP, hE.2.1, ?_, fun ω s => (hu ω s).1, hu₀.1, ?_, ?_, ?_⟩
    · filter_upwards [hp] with ω h
      exact ⟨h.2.2.2.1, h.1⟩
    · intro ψ τ hτ hτs θ
      exact aestronglyMeasurable_cfAt_of_stoppingTime hE hκ _ hu ψ hτ hτs θ
    · intro ψ σ τ hσ hτ hle hτs S hS θ
      exact setIntegral_cfAt_eq_of_le hE hκ _ hu ψ hσ hτ hle hτs hS θ
    · intro ψ θ
      refine integral_cfAt_eq_of_stoppingTime hE hκ _ hu hu₀ ψ (τ := fun _ => 0)
        (isStoppingTime_const _ _) ?_ θ
      filter_upwards [hp, hζ0] with ω h h0
      refine ⟨by simpa using pos_iff_ne_zero.2 h0, ?_⟩
      rw [fwdHull_zero_of_continuousOn_lifetime (w := fun t => W t ω) h.2.2.2.1 h.1 h0]
      exact disjoint_empty _
  have hrc : (usualAugmentation 𝓕 P).IsRightContinuous :=
    InteractingSLE.Ito.isRightContinuous_usualAugmentation _ _
  obtain ⟨T, hT, -⟩ := InteractingSLE.WholeField.exists_isAnnouncingSeq_of_adapted (𝓖 := usualAugmentation 𝓕 P) (B := B)
    (κ := κ) (xL := xL) (xR := xR)
    (fun s hs h0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hs h0 0)
    (InteractingSLE.Ito.adaptedBefore_mono (InteractingSLE.Ito.le_usualAugmentation _ _) hE.2.1)
    (fun i => InteractingSLE.Ito.adaptedBefore_mono
      (InteractingSLE.Ito.le_usualAugmentation _ _) (hE.2.2.1 i))
    (fun i => InteractingSLE.Ito.adaptedBefore_mono
      (InteractingSLE.Ito.le_usualAugmentation _ _) (hE.2.2.2.1 i))
    hp (hE.ae_tendsto_threshold hκ) hseed
  set a : ℝ≥0 := ‖z‖₊ + ((∑ i, ‖xL i‖₊) + ∑ i, ‖xR i‖₊) with ha
  have hgauge : (∑ i, |xL i|) + ∑ i, |xR i| = (((∑ i, ‖xL i‖₊) + ∑ i, ‖xR i‖₊ : ℝ≥0) : ℝ) := by
    push_cast
    simp [Real.norm_eq_abs]
  refine ⟨a, T, hD, hF, ?_, ?_, ?_, hp, ?_, ?_⟩
  · refine ⟨fun o s y hy => abs_stateExt_le _ hy, hu₀, ?_, ?_⟩
    · filter_upwards [hp] with o h y _
      have e : (W 0 o, fun i => VL i 0 o, fun i => VR i 0 o) = (0, xL, xR) := by
        have h1 : W 0 o = 0 := h.1
        have h2 : (fun i => VL i 0 o) = xL := funext h.2.1
        have h3 : (fun i => VR i 0 o) = xR := funext h.2.2.1
        rw [h1, h2, h3]
      show stateExt κ ρL ρR (W 0 o, fun i => VL i 0 o, fun i => VR i 0 o) y
        = stateExt κ ρL ρR (0, xL, xR) y
      rw [e]
    · exact Eventually.of_forall fun o t _ => hu o t
  · refine ⟨hT, ?_, ?_, ?_⟩
    · filter_upwards [hp] with o h
      exact h.2.1
    · filter_upwards [hp] with o h
      exact h.2.2.1
    · rw [hgauge, ha]
      exact_mod_cast le_add_of_nonneg_left (zero_le (a := ‖z‖₊))
  · rw [ha, NNReal.coe_add, coe_nnnorm]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
  · filter_upwards [hE.1.1.cont] with o h
    exact h
  · filter_upwards [hp, InteractingSLE.Seal.Final.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
      (ha := hκ) (hF := hF0) (hE := hE)] with o h htr r hr
    obtain ⟨η, hη, -⟩ := htr.2
    exact mem_traceSet_of_le h.2.2.2.1 h.1 ⟨η, hη⟩ hr

end IGBlueprint.PrintedIV.R4A
