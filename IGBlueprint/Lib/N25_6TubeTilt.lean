import IGBlueprint.Lib.N25_6TubeDirichlet
import IGBlueprint.Lib.N25_6FieldTransport
import IGBlueprint.Lib.N24_1Tilt

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE InteractingSLE.GFF LQGMetric
open SupercriticalConformalCovariance.ZBConformal

/-- The arbitrary-cap field agrees literally with the whole-field tilted chart on its middle cap. -/
theorem restrict_tilted_eq_windowField {q b C : ℝ} {o : Opening} {N : Nest} (hu : o.usable N)
    (uShift : ℂ→ℝ) (hShiftLoc : LocallyIntegrableOn uShift (points hWin))
    (hShift : ∀ z ∈ points N.middle.inside,
      -o.a.harmonic q C (o.f z) + o.word.mean q z + uShift z = o.windowTerm N q b z - o.calibration q b C)
    (x : DiskPair) :
    restrictField N.middle.inside (tiltedFieldOfShift o q C uShift (by linarith [hu.1.2.1,hu.1.2.2.1]) x) =
      pullAdd N.middle.inside o.f (fun z => o.windowTerm N q b z - o.calibration q b C) x.2 := by
  have hz_pos : 0 < o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
  have ho := N24_1.opening_full_disk o hz_pos
  have h2R_sub : points N.middle.inside ⊆ points hWin := N4_1.inside_le_hWin hu.2.1.2.1
  have hmiddle : points N.middle.inside ⊆ closure (points N.outer.inside) :=
    (N4_1.middle_subset_outer hu.2.1).trans subset_closure
  have hloc_ha : LocallyIntegrableOn (o.a.harmonic q C) (points dWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hzD => (N21_1.harmonic_harmonic o.a q C z (show z∈D by
        rwa [show points dWin=D from Metric.isOpen_ball.interior_eq] at hzD)).1.continuousAt.continuousWithinAt)
      dWin.isOpen.measurableSet
  have hloc_wm : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
    obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have hspec := Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension
      (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
    exact ContinuousOn.locallyIntegrableOn
      (fun z hzH => (hspec.1 z hzH).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hcorr_cont : ContinuousOn (fun z => o.windowTerm N q b z - o.calibration q b C)
      (points N.middle.inside) := (continuousOn_windowTerm o N hu q b).mono hmiddle |>.sub continuousOn_const
  have hf_diff : DifferentiableOn ℂ o.f (points N.middle.inside) := ho.1.mono h2R_sub
  have hf_inj : InjOn o.f (points N.middle.inside) := ho.2.injOn.mono h2R_sub
  have hf_maps : MapsTo o.f (points N.middle.inside) (points dWin) := ho.2.mapsTo.mono_left h2R_sub
  have hf_dnz : ∀ z ∈ points N.middle.inside, deriv o.f z ≠ 0 :=
    fun z hz' => QuantumZipper.CA.deriv_ne_zero_of_injOn N.middle.inside.isOpen hf_diff hf_inj hz'
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule (V := N.middle.inside) (U := dWin)
    (b := fun z => o.windowTerm N q b z - o.calibration q b C)
    hf_diff hf_inj hf_maps hcorr_cont
  -- Show `restrictField` satisfies the defining property of `o.localField`
  have hres : ∀ φ : Test N.middle.inside,
      restrictField N.middle.inside (tiltedFieldOfShift o q C uShift hz_pos x) φ =
        tiltedFieldOfShift o q C uShift hz_pos x (asTest hWin φ) :=
    fun φ => N4_7.restrictField_apply h2R_sub _ φ
  ext φ
  rw [hres φ]
  show (pulledCentered o q C hz_pos x + regular hWin (o.word.mean q) +
      regular hWin (uShift)) (asTest hWin φ) =
    pullAdd N.middle.inside o.f (fun z => o.windowTerm N q b z - o.calibration q b C) x.2 φ
  rw [hP x.2 φ]
  simp only [ContinuousLinearMap.add_apply, pulledCentered, distPullback_apply,
    ContinuousLinearMap.sub_apply]
  have hψ_eq : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) = P φ := by
    ext y
    by_cases hy : y ∈ o.f '' points N.middle.inside
    · obtain ⟨z, hzV, rfl⟩ := hy
      have hzH : z ∈ points hWin := h2R_sub hzV
      have hdnz : ‖deriv o.f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H ho.1 ho.2.injOn hzH))
      have h1 : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) (o.f z) * ‖deriv o.f z‖ ^ 2 = (asTest hWin φ) z := by
        have hfy : o.f z ∈ (dWin : Set ℂ) := ho.2.mapsTo hzH
        have hinv_z : Function.invFunOn o.f (hWin : Set ℂ) (o.f z) = z := ho.2.injOn.leftInvOn_invFunOn hzH
        have hinv_mul : ‖deriv (Function.invFunOn o.f (hWin : Set ℂ)) (o.f z)‖ ^ 2 * ‖deriv o.f z‖ ^ 2 = 1 := by
          have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul ho hzH)
          rw [norm_mul, norm_one] at hm; rw [← mul_pow, hm, one_pow]
        change SmallGammaGeodesics.CC.confPullFun (Function.invFunOn o.f (hWin : Set ℂ)) dWin (asTest hWin φ) (o.f z) *
            ‖deriv o.f z‖ ^ 2 = _
        rw [SmallGammaGeodesics.CC.confPullFun_of_mem hfy, hinv_z, mul_right_comm, hinv_mul, one_mul]
      have h2 : P φ (o.f z) * ‖deriv o.f z‖ ^ 2 = φ z := hPj φ z hzV
      have h3 : (asTest hWin φ) z = φ z := N4_7.asTest_apply h2R_sub φ z
      exact mul_right_cancel₀ hdnz (h1.trans (h3.trans h2.symm))
    · have h1 : SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ) y = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hy ?_
        -- `tsupport (SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ)) ⊆ o.f '' tsupport (asTest hWin φ) ⊆ o.f '' points (hCap (2*o.R))`
        have hsub_ts := InteractingSLE.WangWu.tsupport_confPushTest_subset ho (asTest hWin φ) hmem
        obtain ⟨z, hzts, rfl⟩ := hsub_ts
        have hts_eq : tsupport (asTest hWin φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
          congr 1; funext w; exact N4_7.asTest_apply h2R_sub φ w
        rw [hts_eq] at hzts
        exact ⟨z, φ.tsupport_subset hzts, rfl⟩
      have h2 : P φ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hy (hPs φ hmem)
      rw [h1, h2]
  change (x.2 - regular dWin (o.a.harmonic q C))
      (SupercriticalConformalCovariance.confPushTest ho (asTest hWin φ)) +
      (regular hWin (o.word.mean q)) (asTest hWin φ) +
      (regular hWin uShift) (asTest hWin φ) = _
  rw [hψ_eq, show (x.2 - regular dWin (o.a.harmonic q C)) (P φ) =
      x.2 (P φ) - (regular dWin (o.a.harmonic q C)) (P φ) from rfl, N25_2.regular_apply hloc_ha, N25_2.regular_apply hloc_wm, N25_2.regular_apply hShiftLoc]
  rw [← hψ_eq, integral_mul_confPushTest ho (asTest hWin φ) (o.a.harmonic q C)]
  have hi1 : Integrable (fun z => o.a.harmonic q C (o.f z) * (asTest hWin φ) z) := by
    have hg : ContinuousOn (o.a.harmonic q C) (points dWin) := fun y hy =>
      (N21_1.harmonic_harmonic o.a q C y (show y∈D by
        rwa [show points dWin=D from Metric.isOpen_ball.interior_eq] at hy)).1.continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun z => o.a.harmonic q C (o.f z)) (points hWin) :=
      ContinuousOn.comp hg ho.1.continuousOn ho.2.mapsTo
    exact N4_1.integrable_mul_test_locW (hcont.locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet) _
  have hi2 : Integrable (fun z => o.word.mean q z * (asTest hWin φ) z) :=
    N4_1.integrable_mul_test_locW hloc_wm _
  have hi3 : Integrable (fun z => uShift z * (asTest hWin φ) z) :=
    N4_1.integrable_mul_test_locW hShiftLoc _
  have hcomb : -(∫ z, o.a.harmonic q C (o.f z) * (asTest hWin φ) z) +
      (∫ z, o.word.mean q z * (asTest hWin φ) z) +
      (∫ z, uShift z * (asTest hWin φ) z) =
      ∫ z, (o.windowTerm N q b z - o.calibration q b C) * φ z := by
    have h12 := integral_add hi1.neg hi2
    have h123 := integral_add (hi1.neg.add hi2) hi3
    simp only [Pi.neg_apply, Pi.add_apply] at h12 h123
    rw [← integral_neg, ← h12, ← h123]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hφz : (asTest hWin φ) z = φ z := N4_7.asTest_apply h2R_sub φ z
    by_cases h0 : φ z = 0
    · simp [hφz, h0]
    · have hz2 : z ∈ points N.middle.inside := φ.tsupport_subset (subset_tsupport _ h0)
      have hsh := hShift z hz2
      simp only [hφz]
      calc
        -(o.a.harmonic q C (o.f z) * φ z) + o.word.mean q z * φ z + uShift z * φ z =
          (-o.a.harmonic q C (o.f z) + o.word.mean q z + uShift z) * φ z := by ring
        _ = _ := by rw [hsh]
  linarith

/-- One positive whole-field tilt for an arbitrary nest, with the exact
window observation and the conditional characters at every radial stop. -/
theorem exists_tube_tilt {q b C : ℝ} (hq : 0<q) {o : Opening} {N : Nest} (hu : o.usable N)
    {J : Measure DiskPair} (hDS : DiskSurvival q b C o.a J) :
    let hz : 0<o.z.im := by linarith [hu.1.2.1,hu.1.2.2.1]
    ∃ L : ℂ→ℂ,∃ χ : ℂ→ℝ,
      ContinuousOn L (closure (points N.outer.inside)) ∧ DifferentiableOn ℂ L (points N.outer.inside) ∧
      (∀ z∈closure (points N.outer.inside),Complex.exp (L z)=I*(z-o.z)) ∧
      (∀ x∈N.outer.flat,L x=Complex.log (I*((x:ℂ)-o.z))) ∧ smooth χ ∧ HasCompactSupport χ ∧
      (∀ z∈closure (points N.middle.inside),χ z=1) ∧
      (∃ ε>0,EqOn χ 1 (Metric.thickening ε (closure (points N.middle.inside)))) ∧
      tsupport χ∩QuantumZipper.H⊆points N.outer.inside ∧
      let uShift := fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z
      let h' := tiltedFieldOfShift o q C uShift hz
      LocallyIntegrableOn uShift (points hWin) ∧
      ∃ Q : Measure DiskPair,IsProbabilityMeasure Q ∧ Equivalent Q J ∧ Q.map h'=o.word.field q ∧
        (∀ x,restrictField N.middle.inside (h' x)=(o.toWindow N q b C x).2) ∧
        ∀ τ : Radial→ℝ≥0,RecordStop (J.map Prod.fst) Radial.past τ→
          let recd := fun x=>x.1.record o.a (τ x.1)
          let A := fun x : DiskPair=>QuantumZipper.H∩o.f ⁻¹' (x.1.dom (τ x.1))
          ProjectionTest Q (readSigma Q recd) h' (o.word.mean q) A ∧
          ∀ η : HTest,∀ᵐ x∂Q,tsupport (η : ℂ→ℝ)⊆A x→
            condExp (readSigma Q recd) Q (fun y=>cis (pulledCentered o q C hz y (dirTest η))) x=
              charGaussian (-∫ z,uShift z*dirTest η z) (energy QuantumZipper.H η) := by
  intro hz
  obtain ⟨L,χ,g,hLc,hLd,hLe,hLreal,hχ,hχK,hOne,hPlateau,hSupp,hEq,hLoc,hSpec⟩ := tube_dirichlet_shift o N hu q b
  let uShift := fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z
  obtain ⟨Q,hQ,hEquiv,hLaw,hCond⟩ := exists_tilted_measure_of_shift hq hu.1 hDS uShift g hLoc hSpec
  have hShift (z : ℂ) (hzM : z∈points N.middle.inside) :
      -o.a.harmonic q C (o.f z)+o.word.mean q z+uShift z=o.windowTerm N q b z-o.calibration q b C := by
    have hH : z∈QuantumZipper.H := N4_1.inside_le_hWin hu.2.1.2.1 hzM
    have hK := (N4_1.middle_subset_outer hu.2.1).trans subset_closure hzM
    have hM := opening_global_mean_eq (b:=b) (C:=C) hq hu.1 z hH
    change o.a.harmonic q C (o.f z)-((2+o.a.total)/Real.sqrt q)*Complex.arg (-I*(z-star o.z))+
      openingMeanConstant o q-o.calibration q b C=o.word.mean q z at hM
    have hΔ := hEq z hK
    have hstr : 2*(o.a.strength q-chi q)=(2+o.a.total)/Real.sqrt q := by
      unfold CircleWord.strength;ring
    replace hΔ : o.windowTerm N q b z-tubeTargetDiff (o.a.strength q) b o.z L z=
        -((2+o.a.total)/Real.sqrt q)*(lowerTargetLog o.z z).im+openingMeanConstant o q := by
      rw [hΔ,←hstr];ring
    rw [lowerTargetLog,Complex.log_im] at hΔ
    unfold uShift
    rw [hOne z (subset_closure hzM),one_mul]
    linarith
  exact ⟨L,χ,hLc,hLd,hLe,hLreal,hχ,hχK,hOne,hPlateau,hSupp,hLoc,Q,hQ,hEquiv,hLaw,
    fun x=>restrict_tilted_eq_windowField hu uShift hLoc hShift x,hCond⟩

end IGBlueprint.Lib.N25_6
