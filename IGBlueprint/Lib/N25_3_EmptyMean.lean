import IGBlueprint.Lib.N25_3_EmptyLaw
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N25_2GffLaw

/-! 25.3: the deterministic mean on the event that the window is everything. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

open IGBlueprint IGBlueprint.Lib N25_2 N21_2 LQGMetric InteractingSLE.GFF Complex

theorem EmptyMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A)
    (hg : Greenian b.U) (ht : b.U ≠ ⊤)
    (hm : Harmonic (points b.U) b.m) (ha₀ : b.gauge = .absolute) :
    let c := regular b.U b.m
    HarmonicDist c (points b.U) ∧ ∀ φ : Test b.U,
      (∫ x in {x | A x = b.U}, cis ((h x - c) φ) ∂P) =
      ∫ _ in {x | A x = b.U}, charGaussian 0 (greenCov (points b.U) φ φ) ∂P := by
  intro c
  have hloc : LocallyIntegrableOn b.m (points b.U) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hz => (hm z hz).1.continuousAt.continuousWithinAt) b.U.isOpen.measurableSet
  refine ⟨⟨b.m, hm, fun φ _ => N25_2.regular_apply hloc φ⟩, fun φ => ?_⟩
  have hlaw : b.law = gffLaw b.U b.m := if_neg ht
  obtain ⟨hP, _, hZ⟩ := (N25_2.gff_iff hloc).1 (N25_2.gff_gffLaw hg.2 hloc)
  have hφ := hZ.process.gaussian.hasGaussianLaw_eval φ
  have hi := integral_exp_I_mul_of_hasGaussianLaw hφ (hZ.process.centered φ)
  rw [← covariance_self hφ.aemeasurable, hZ.process.covariance_eq] at hi
  have hFm : Measurable fun T : Fld b.U => cis ((T - c) φ) :=
    (continuous_cis.measurable.comp (measurable_distOn_apply φ)).comp (N25_2.measurable_sub_fld c)
  have hval : (∫ T, cis ((T - c) φ) ∂b.law) = charGaussian 0 (greenCov (points b.U) φ φ) := by
    have he : (fun T : Fld b.U => cis ((T - c) φ)) =
        fun T => cexp (I * ((((id T - regular b.U b.m) φ : ℝ)) : ℂ)) := by
      funext T
      unfold cis
      rw [mul_comm]
      rfl
    rw [hlaw, he, hi]
    unfold charGaussian
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    dsimp [points]
    ring
  calc (∫ x in {x | A x = b.U}, cis ((h x - c) φ) ∂P)
      = ∫ T, cis ((T - c) φ) ∂(P.restrict {x | A x = b.U}).map h :=
        (integral_map hh.1.restrict hFm.aestronglyMeasurable).symm
    _ = (P {x | A x = b.U}).toReal • charGaussian 0 (greenCov (points b.U) φ φ) := by
        rw [EmptyLaw hb hh ha hle hc, integral_smul_measure, hval]
    _ = _ := by rw [setIntegral_const, measureReal_def]

end IGBlueprint.Lib.N25_3
