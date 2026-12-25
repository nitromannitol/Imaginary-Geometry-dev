import IGBlueprint.Lib.PrintedR4AExist

/-!
# The law of the field of a line built in the coordinates of its drive

If the field built in the coordinates of the drive is the ordinary field plus the mean at time
zero, then after moving back and taking off the constant it has the law of the field with the
mirror boundary data.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (H fwdHull fwdMap)
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

/-- The field of the line, moved back to the given coordinates, has the law of the field with the
mirror boundary data. -/
theorem law_of_qzero (k α β x θ : ℝ) (z : ℂ) (hk : 0 < k) (hz : 0 < z.im) (b : Steps)
    (hb : b.valid) {Ω : Type} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h' : Ω → DistOn upperHalfPlaneOpens} (hm : Measurable h')
    (hgff : IsZeroBoundaryGFF upperHalfPlaneOpens (fun ω => h' ω -
      smoothDist upperHalfPlaneOpens
        (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
          (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
          (InteractingSLE.flowLineXL b.value b.changes x)
          (InteractingSLE.flowLineXR b.value b.changes x))) μ) :
    HasLawOn μ (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
      (gffLaw hWin (mirrorMean b α β z)) := by
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  set c : ℝ := θ * QuantumZipper.chiC k with hc
  set m : ℂ → ℝ := mirrorMean b α β z with hmdef
  have hex : ∃ u, IsBoundedHarmonicExtension b.value b.changes u := by
    obtain ⟨u, hu, -⟩ := PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
    exact ⟨u, hu⟩
  have hmean : IsBoundedHarmonicExtension b.value b.changes b.mean := Classical.epsilon_spec hex
  have hmcont : ContinuousOn m H := by
    refine ContinuousOn.add ?_ (continuousOn_mirrorPart α β hz)
    exact fun w hw => (hmean.1 w hw).1.continuousAt.continuousWithinAt
  have hmloc : LocallyIntegrableOn m (points hWin) :=
    hmcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hmeas : Measurable fun ω => Exist.flowField (-x) (-c) (h' ω) :=
    (Exist.measurable_flowField _ _).comp hm
  have hext : IsBoundedHarmonicExtension b.value b.changes b.mean := hmean
  have hst := extension_stateExt (κ := k) (ρL := InteractingSLE.flowLineRhoL k b.value b.changes x θ)
    (ρR := InteractingSLE.flowLineRhoR k b.value b.changes x θ)
    (0, InteractingSLE.flowLineXL b.value b.changes x,
      InteractingSLE.flowLineXR b.value b.changes x)
  simp only [sub_zero] at hst
  have heq := Exist.eqOn_flowLine_harmonicExtension hk hb x θ hext hst
  have hmq : ∀ y ∈ H, qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x) (y - x) = m y + c := by
    intro y hy
    have hyx : y - (x : ℂ) ∈ H := by
      show 0 < (y - (x : ℂ)).im
      rw [sub_im, ofReal_im, sub_zero]
      exact hy
    have h1 : stateExt k (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
        (InteractingSLE.flowLineRhoR k b.value b.changes x θ)
        (0, InteractingSLE.flowLineXL b.value b.changes x,
          InteractingSLE.flowLineXR b.value b.changes x) (y - x) = b.mean y + c := by
      have h2 := heq hyx
      simp only [sub_add_cancel] at h2
      exact h2
    rw [qU₀_apply _ _ _ _ _ _ _ hzx hyx, h1, mirrorPart_sub_real, hmdef]
    show b.mean y + c + mirrorPart α β z y = b.mean y + mirrorPart α β z y + c
    ring
  have hzb : IsZeroBoundaryGFF hWin
      (fun ω => Exist.flowField (-x) (-c) (h' ω) - regular hWin m) μ := by
    have htr := InteractingSLE.Theorem14.SB.Lv.Shift.isZeroBoundaryGFF_translate hgff x
    have e : (fun ω => Exist.flowField (-x) (-c) (h' ω) - regular hWin m)
        = fun ω => Exist.flowField (-x) 0 (h' ω - smoothDist upperHalfPlaneOpens
          (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
            (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
            (InteractingSLE.flowLineXL b.value b.changes x)
            (InteractingSLE.flowLineXR b.value b.changes x))) := by
      funext ω
      ext φ
      have hqc : ContinuousOn (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
          (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
          (InteractingSLE.flowLineXL b.value b.changes x)
          (InteractingSLE.flowLineXR b.value b.changes x)) H := fun w hw =>
        (harmonicOnNhd_qU₀ hzx w hw).1.continuousAt.continuousWithinAt
      set ψ := Chart.pushTest (Exist.isConformal_shiftChart (-x)) φ with hψ
      have hψv : ∀ w, ψ w = φ (w + x) := fun w => by
        rw [hψ, Exist.pushTest_shiftChart_apply]
        congr 1
        push_cast
        ring
      have hsd : smoothDist upperHalfPlaneOpens
          (qU₀ k α β (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
            (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
            (InteractingSLE.flowLineXL b.value b.changes x)
            (InteractingSLE.flowLineXR b.value b.changes x)) ψ
          = (∫ y, m y * φ y) + c * ∫ y, φ y := by
        rw [SupercriticalConformalCovariance.GM24.smoothDist_apply
          (B := upperHalfPlaneOpens) hqc]
        have e1 : (fun w => ψ w * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) w)
            = fun w => (fun y => φ y * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) (y - x)) (w + x) := by
          funext w
          simp only [hψv, add_sub_cancel_right]
        rw [e1, integral_add_right_eq_self (fun y => φ y * qU₀ k α β
          (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
          (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
          (InteractingSLE.flowLineXL b.value b.changes x)
          (InteractingSLE.flowLineXR b.value b.changes x) (y - x)) (x : ℂ)]
        have e2 : (fun y => φ y * qU₀ k α β
              (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
              (InteractingSLE.flowLineRhoR k b.value b.changes x θ) (z - x)
              (InteractingSLE.flowLineXL b.value b.changes x)
              (InteractingSLE.flowLineXR b.value b.changes x) (y - x))
            = fun y => m y * φ y + c * φ y := by
          funext y
          by_cases hy : y ∈ H
          · rw [hmq y hy]; ring
          · have : φ y = 0 := image_eq_zero_of_notMem_tsupport
              (fun hs => hy (φ.tsupport_subset hs))
            rw [this]; ring
        have hmi : Integrable fun y => m y * φ y :=
          InteractingSLE.Coupling.MartMeans2.integrable_mul_test_of_continuousOn (S := H) hmcont φ φ.tsupport_subset
        have hφi : Integrable fun y => φ y :=
          φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
        rw [e2, integral_add hmi (hφi.const_mul c), integral_const_mul]
      rw [sub_apply, IGBlueprint.Lib.N25_2.regular_apply hmloc φ, Exist.flowField_apply, Exist.flowField_apply,
        sub_apply, ← hψ, hsd]
      ring
    rw [e]
    exact htr
  have hG : GFF μ (fun ω => Exist.flowField (-x) (-c) (h' ω)) m :=
    (IGBlueprint.Lib.N25_2.gff_iff hmloc).2 ⟨hμ, hmeas, hzb⟩
  exact ⟨hmeas.aemeasurable,
    IGBlueprint.Lib.N27_1.map_eq_gffLaw_of IGBlueprint.Lib.N27_1.RefTail.hWin_adm hmloc hG⟩

end IGBlueprint.PrintedIV.R4A
