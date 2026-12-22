import IGBlueprint.Lib.N27_1_ProperPicture
import IGBlueprint.Lib.N22_1PlaneAmbientLawCountable
import IGBlueprint.Lib.N25_6GroundedFieldRestriction

/-! # Node 27.1, piece 9.04: the conditional picture of an exit from the plane -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
variable {k : ℝ} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
  {τ : PlaneRay → ℝ}

/-- Gaussian readings on the countable family determine every character. -/
theorem plane_char_of_comb {A : Window} (hA : ZBAdmissible A)
    {Q : Measure PlaneField} [IsProbabilityMeasure Q] (M : PlaneField)
    (hQ : ∀ c : CoordJ, Q.map (fun T => T (comb ⊤ c)) =
      gaussianReal (M (comb ⊤ c)) (greenCov (points A) (comb ⊤ c) (comb ⊤ c)).toNNReal)
    (φ : PlaneTest) :
    (∫ T, cis (T φ) ∂Q) = charGaussian (M φ) (greenCov (points A) φ φ) := by
  obtain ⟨ν, hν, hZ, hChar⟩ := exists_plane_ambient_zb_law hA
  haveI := hν
  haveI : IsProbabilityMeasure (ν.map (fun T => T + M)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_add_fld M).aemeasurable).2 inferInstance
  have hEq : Q = ν.map (fun T => T + M) := by
    apply fld_measure_eq_of_comb_char
    intro c
    rw [ambient_shift_char hChar]
    have hCov : 0 ≤ greenCov (points A) (comb ⊤ c) (comb ⊤ c) := by
      change 0 ≤ QuantumZipper.zeroGFFTestCov A (comb (⊤:Window) c) (comb (⊤:Window) c)
      rw [← hZ.covariance_eq' (comb (⊤:Window) c) (comb (⊤:Window) c)]
      rw [covariance_self (hZ.gaussian.hasGaussianLaw_eval (comb (⊤:Window) c)).aemeasurable]
      exact variance_nonneg _ _
    have hMeas : Measurable (fun T : PlaneField => T (comb ⊤ c)) := measurable_distOn_apply _
    rw [← integral_map hMeas.aemeasurable N21_2.continuous_cis.measurable.aestronglyMeasurable, hQ c]
    have h := charFun_gaussianReal (μ := M (comb ⊤ c))
      (v := (greenCov (points A) (comb ⊤ c) (comb ⊤ c)).toNNReal) 1
    rw [charFun_apply_real] at h
    simp at h
    rw [max_eq_left hCov] at h
    simpa [charGaussian, cis, mul_comm Complex.I] using h
  rw [hEq]
  exact ambient_shift_char hChar M φ

/-- `grounded_character_restriction` for an ambient window that need not be admissible. -/
theorem character_restriction {A : Window} (hA : ZBAdmissible A) (hAU : A ≤ U)
    {M : Fld U} {g : ℂ → ℝ} (hg : Harmonic (points A) g)
    (hRep : Represents M (points A) g) {ν : Measure (Fld U)} [IsProbabilityMeasure ν]
    (hchar : ∀ φ : Test U, (∫ f, cis (f φ) ∂ν) =
      charGaussian (M φ) (greenCov (points A) φ φ)) :
    ν.map (restrictField A) = gffLaw A g := by
  have hgm : LocallyIntegrableOn g (points A) :=
    (continuousOn_of_harmonic hg).locallyIntegrableOn A.isOpen.measurableSet
  letI : IsProbabilityMeasure (gffLaw A g) := isProbabilityMeasure_gffLaw hA hgm
  letI : IsProbabilityMeasure (ν.map (restrictField A)) :=
    (Measure.isProbabilityMeasure_map_iff
      (N25_2.measurable_restrictField hAU).aemeasurable).2 inferInstance
  apply fld_measure_eq_of_char
  intro φ
  rw [proper_gff_char hA hgm φ, integral_map (N25_2.measurable_restrictField hAU).aemeasurable
    (show Measurable (fun T : Fld A => cis (T φ)) from
      (show Measurable cis from by unfold cis; fun_prop).comp
        (measurable_distOn_apply φ)).aestronglyMeasurable]
  simp_rw [N2_3R.restrictField_apply hAU]
  rw [hchar (asTest U φ)]
  have he : (asTest U φ : ℂ → ℝ) = φ := by
    funext z
    have hex : ∃ ψ : Test U, ∀ z, ψ z = (φ : ℂ → ℝ) z :=
      ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAU⟩, fun _ => rfl⟩
    exact Classical.epsilon_spec hex z
  have hsupport : tsupport (asTest U φ) ⊆ points A := by rw [he]; exact φ.tsupport_subset
  rw [hRep _ hsupport, he]

theorem planePicture (hk : flowing k) {S : Measure (PlaneRay × PlaneField)}
    (hv : exitWindow V ⊤) (hj : AbsoluteExitLaw (Seed.flow k 0 0) V S)
    (ht : exitStop V S τ)
    (hr : ∃ M : ExitPair ⊤ → PlaneField, ∀ᵐ x ∂S,
      actualMean k (fun _ => 0) τ x (M x) ∧ ReadsFinal k ⊤ (oldObs τ x) (M x)) :
    PictureLaw k ⊤ S τ := by
  haveI : SigmaFinite S := hj.1
  have hc : ∀ᵐ x ∂S, x.1 ∈ N20_0.planeCont := by
    filter_upwards [hj.2.1] with x hx
    exact continuous_stopped_plane hx.1 hx.2.1
  obtain ⟨M, hM⟩ := hr
  obtain ⟨hs, K, hK, M₀, -, hGiven, hGauss, hBank⟩ := hj.2.2 τ ht.1 ht.2
  refine ⟨hs, K, hK, hGiven, ?_⟩
  refine ae_oldObs (U := ⊤) hc ht.1.1 ?_
  have hGauss' : ∀ᵐ x ∂S, ∀ c : CoordJ,
      (K (markedObservation τ x)).map (fun g => g (comb ⊤ c)) =
        gaussianReal (M₀ (markedObservation τ x) (comb ⊤ c))
          (greenCov (x.1.outside (τ x.1)) (comb ⊤ c) (comb ⊤ c)).toNNReal :=
    ae_all_iff.2 fun c => hGauss (comb ⊤ c)
  filter_upwards [hM, hGauss', hBank] with x hx hG hB
  have hTr : IsClosed (x.1.trace (τ x.1)) := by
    rw [← trace_oldObs (U := ⊤) (τ := τ) x]
    exact hx.2.1.2.1.isClosed
  let A : Window := cutResidual ⊤ (oldObs τ x)
  have hp : points A = x.1.outside (τ x.1) := by
    show interior (points ⊤ \ (oldObs τ x).2.trace (oldObs τ x).1) = _
    rw [trace_oldObs]
    exact ((⊤ : Window).isOpen.sdiff hTr).interior_eq.trans (compl_eq_univ_sdiff _).symm
  have hp' : points (remWin (U := ⊤) τ x) = x.1.outside (τ x.1) := by
    show interior (points ⊤ \ x.1.trace (τ x.1)) = _
    exact ((⊤ : Window).isOpen.sdiff hTr).interior_eq.trans (compl_eq_univ_sdiff _).symm
  have hmean : Represents (M x) (points A) (x.1.mean (Seed.flow k 0 0) (τ x.1)) := by
    have h := hx.1
    simp only [actualMean, if_true] at h
    rw [hp'] at h
    rwa [hp]
  have hh : Harmonic (points A) (x.1.mean (Seed.flow k 0 0) (τ x.1)) := by
    rw [hp]; exact hB.1.1
  have he := (hvalue_of_rep A.isOpen (fun _ _ => mem_univ _) hh hmean).2.2
  have hRep : Represents (M₀ (oldObs τ x)) (points A) (hvalue (M x)) := by
    refine represents_congr ?_ he.symm
    rw [hp]; exact hB.2
  haveI : IsProbabilityMeasure (K (oldObs τ x)) := hK.isProbabilityMeasure _
  refine ⟨M x, hx.2, character_restriction (U := ⊤) hx.2.2.1.2 le_top hx.2.2.2.1 hRep ?_⟩
  refine plane_char_of_comb hx.2.2.1.2 (M₀ (oldObs τ x)) fun c => ?_
  show _ = gaussianReal _ (greenCov (points A) (comb ⊤ c) (comb ⊤ c)).toNNReal
  rw [hp]
  exact hG c

end

end Items

end IGBlueprint.Lib.N27_1.Q025
