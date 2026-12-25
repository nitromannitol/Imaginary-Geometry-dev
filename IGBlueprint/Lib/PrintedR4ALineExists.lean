import IGBlueprint.Lib.PrintedR4AExist
import IGBlueprint.Lib.PrintedR4AOrdDrive
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N47_2FinSliLaw
import InteractingSLE.Spec.Theorem15Inputs

/-!
# Existence of the line of the field with a logarithmic singularity

`singular_line_exists`, as typed. If the start is at the continuation threshold the line has
lifetime zero and there is nothing to construct beyond the field. Otherwise the ordinary flow line
of the boundary data supplies the drive.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE LQGMetric

namespace IGBlueprint.PrintedIV.R4A

/-- **The singular line with its drive**, built from any ordinary drive of the flow line whose start
is below the continuation threshold. The law of the new drive, stopped before its lifetime, is
absolutely continuous with respect to that of the ordinary drive (`DriveAC`). -/
theorem singular_line_exists_of_evolution (k α β x θ : ℝ) (z : ℂ) (hk : flowing k)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {X Br : ℝ≥0 → Ω → ℝ}
    {VL : Fin (flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ} {ζ₀ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution k (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x) (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) P 𝓕 X VL VR Br ζ₀)
    (hseed : ¬ ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (h : Ω' → HField) (η : Ω' → ℝ≥0 → ℂ) (ζ : Ω' → ℝ≥0∞) (W : ℝ≥0 → Ω' → ℝ)
      (WL : Fin (flowLineNL b.value b.changes x) → ℝ≥0 → Ω' → ℝ)
      (WR : Fin (flowLineNR b.value b.changes x) → ℝ≥0 → Ω' → ℝ)
      (Z : ℕ → Ω' → C(ℝ≥0, DState (flowLineNL b.value b.changes x)
        (flowLineNR b.value b.changes x)))
      (c : ℕ → Ω' → ℝ≥0)
      (Y : ℕ → Ω → C(ℝ≥0, DState (flowLineNL b.value b.changes x)
        (flowLineNR b.value b.changes x)))
      (σ : ℕ → Ω → ℝ≥0),
      Measurable h ∧ HasLawOn P' h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularDrive k α β b x θ z P' h η ζ W WL WR ∧
      DriveAC P X VL VR ζ₀ P' W WL WR ζ Z c Y σ := by
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  obtain ⟨a, T, hO⟩ := ordinaryDrive_of_evolution (z - x) hE hk.1
    (InteractingSLE.Theorem15.isOrderedForceWord_flowLine b.value b.changes x) hseed
  exact singular_line_exists_of_drive_full k α β x θ z hk hz b hb hO

/-- **Existence**, with the coupling at every stopping time before the line cuts off `z`. -/
theorem singular_line_exists_proved (k α β x θ : ℝ) (z : ℂ) (hk : flowing k)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h ∧ HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) ∧
      SingularLine k α β b x θ z P h η ζ := by
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  by_cases hseed : ForceWord.ThresholdCondition (flowLineRhoL k b.value b.changes x θ)
      (flowLineRhoR k b.value b.changes x θ) 0 (flowLineXL b.value b.changes x)
      (flowLineXR b.value b.changes x)
  · have hex : ∃ u, IsBoundedHarmonicExtension b.value b.changes u := by
      obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
      exact ⟨u, hu⟩
    have hmean : IsBoundedHarmonicExtension b.value b.changes b.mean := Classical.epsilon_spec hex
    have hmcont : ContinuousOn (mirrorMean b α β z) H := by
      refine ContinuousOn.add ?_ (continuousOn_mirrorPart α β hz)
      exact fun w hw => (hmean.1 w hw).1.continuousAt.continuousWithinAt
    have hmloc : LocallyIntegrableOn (mirrorMean b α β z) (points hWin) :=
      hmcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
    have hG := IGBlueprint.Lib.N25_2.gff_gffLaw IGBlueprint.Lib.N27_1.RefTail.hWin_adm hmloc
    have hP : IsProbabilityMeasure (gffLaw hWin (mirrorMean b α β z)) := hG.1
    have hX : IsMeasurableKilledDriving (Ω := HField) (fun _ _ => 0)
        (fun i _ _ => flowLineXL b.value b.changes x i)
        (fun i _ _ => flowLineXR b.value b.changes x i) (fun _ => 0) := by
      intro r A _
      convert MeasurableSet.empty
      ext ω
      simp
    refine ⟨HField, inferInstance, gffLaw hWin (mirrorMean b α β z), hP, id,
      fun _ _ => (x : ℂ), fun _ => 0, measurable_id,
      ⟨aemeasurable_id, Measure.map_id⟩,
      fun ω => Exist.flowField x (θ * QuantumZipper.chiC k) ω, fun _ _ => 0,
      fun i _ _ => flowLineXL b.value b.changes x i,
      fun i _ _ => flowLineXR b.value b.changes x i,
      fun ω => Exist.isTranslateAddConst_flowField _ _ _, Exist.measurable_flowField _ _,
      ?_, hX, ?_⟩
    · refine Eventually.of_forall fun ω => ⟨?_, rfl, continuousOn_const, fun t ht => ?_⟩
      · refine ⟨rfl, fun _ => rfl, fun _ => rfl, continuousOn_const, fun _ => continuousOn_const,
          fun _ => continuousOn_const, fun t ht => (not_lt_zero ht).elim,
          fun t ht => (not_lt_zero ht).elim, fun i => ?_, fun i => ?_,
          fun t ht => (not_lt_zero ht).elim, fun _ => hseed, fun T hT hTζ => ?_⟩
        · simp
        · simp
        · have h0 : (T : ℝ≥0∞) = 0 := hTζ
          exact absurd (ENNReal.coe_eq_zero.1 h0) hT.ne'
      · exact (not_lt_zero ht).elim
    · intro τ _ hlt
      have := hP
      obtain ⟨ω, hω⟩ := hlt.exists
      exact (ENNReal.not_lt_zero hω).elim
  · have hgff := IGBlueprint.Lib.N27_4Fin.gff_law hb
    have hP : IsProbabilityMeasure b.law := (IGBlueprint.Lib.N47_2Fin.gff_of_law hb).1
    obtain ⟨η, ζ, h', 𝓕, W, VL, VR, B, -, hC, -⟩ :=
      InteractingSLE.Seal.Final.exists_isFlowLine hk.1 hk.2 (b := b.value) (jumps := b.changes) hb
        (x := x) (θ := θ) (P := b.law) (h := id) hgff
    obtain ⟨a, T, hO⟩ := ordinaryDrive_of_evolution (z - x) hC.1 hk.1
      (InteractingSLE.Theorem15.isOrderedForceWord_flowLine b.value b.changes x) hseed
    exact singular_line_exists_of_drive k α β x θ z hk hz b hb hO

end IGBlueprint.PrintedIV.R4A
