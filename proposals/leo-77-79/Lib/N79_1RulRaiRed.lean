import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N53_3FinPul
import IGBlueprint.Lib.N6_4FinCorr
import IGBlueprint.Lib.N26_1FinPlate

/-!
# The mean of a pulled field, when the law of the field is known in a smaller window

`mean_of_read`: if `h` has in `W` the free law with mean `μ`, and its pull back by `f : H → W` is free with mean `m`, then `m = μ ∘ f + b`.
The map `f` need not be onto a component of `W`. Only first moments are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The mean of the field on a test. -/
theorem test_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {X : Ω → Fld U} {m : ℂ → ℝ} (hU : ZBAdmissible U)
    (hm : ContinuousOn m (points U)) (hX : HasLawOn P X (gffLaw U m)) (φ : Test U) : ∫ ω, X ω φ ∂P = ∫ z, m z * φ z := by
  have h1 := N26_1Fin.gff_law (N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)) φ
  have h2 : Measurable fun k : Fld U => k φ := measurable_distOn_apply φ
  have h3 : ∫ ω, X ω φ ∂P = ∫ k, k φ ∂gffLaw U m := by
    rw [← hX.2, integral_map hX.1 h2.aestronglyMeasurable]
  have h4 : ∫ k, k φ ∂gffLaw U m = ∫ x, x ∂(gffLaw U m).map (fun k : Fld U => k φ) :=
    (integral_map h2.aemeasurable aestronglyMeasurable_id).symm
  rw [h3, h4]
  have h5 : (gffLaw U m).map (fun k : Fld U => k φ) = gaussianReal (∫ z, m z * φ z) (greenCov (points U) φ φ).toNNReal := h1
  rw [h5, integral_id_gaussianReal]

/-- The value on a test is integrable. -/
theorem test_int {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {X : Ω → Fld U} {m : ℂ → ℝ} (hU : ZBAdmissible U)
    (hm : ContinuousOn m (points U)) (hX : HasLawOn P X (gffLaw U m)) (φ : Test U) : Integrable (fun ω => X ω φ) P := by
  have h1 := N26_1Fin.gff_integrable (N25_2.gff_gffLaw hU (hm.locallyIntegrableOn U.isOpen.measurableSet)) φ
  have h2 : Measurable fun k : Fld U => k φ := measurable_distOn_apply φ
  have h3 : Integrable (fun k : Fld U => k φ) (P.map X) := by rw [hX.2]; exact h1
  exact (integrable_map_measure h2.aestronglyMeasurable hX.1).1 h3

/-- **The mean of the field read through `f`.** -/
theorem mean_of_read {U V W : Window} (hWU : W ≤ U) (hW : ZBAdmissible W) (hV : ZBAdmissible V) {J : Measure (Fld U)}
    [IsProbabilityMeasure J] {μ m b : ℂ → ℝ} {f : ℂ → ℂ} (hμ : ContinuousOn μ (points W)) (hm : ContinuousOn m (points V))
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V)) (hf : MapsTo f (points V) (points W))
    (hb : ContinuousOn b (points V)) (h1 : HasLawOn J (restrictField W) (gffLaw W μ))
    (h2 : HasLawOn J (pullAdd V f b) (gffLaw V m)) : EqOn m (fun z => μ (f z) + b z) (points V) := by
  have hc : ContinuousOn (fun z => μ (f z) + b z) (points V) := (hμ.comp hd.continuousOn hf).add hb
  obtain ⟨Q, hQs, hQ, hQi, -⟩ := N4_6FieldCompose.pullAdd_rule (U := U) hd hi (hf.mono_right hWU) hb
  refine N53_3Fin.reg_inj hm hc (N25_2.fld_ext fun φ => ?_)
  rw [N25_2.regular_apply (hm.locallyIntegrableOn V.isOpen.measurableSet), N25_2.regular_apply (hc.locallyIntegrableOn V.isOpen.measurableSet)]
  -- the pushed test in the smaller window
  have hs : tsupport (Q φ : ℂ → ℝ) ⊆ points W := (hQs φ).trans hf.image_subset
  let ψ : Test W := ⟨Q φ, (Q φ).contDiff, (Q φ).hasCompactSupport, hs⟩
  have hψ : ∀ h : Fld U, restrictField W h ψ = h (Q φ) := fun h => by
    rw [N2_3R.restrictField_apply hWU]
    exact congrArg h (N26_1Fin.asTest_eq (Q φ) fun z => rfl)
  have e1 : ∫ h, h (Q φ) ∂J = ∫ y, μ y * Q φ y := by
    have := test_mean hW hμ h1 ψ
    simp only [hψ] at this
    exact this
  have i1 : Integrable (fun h : Fld U => h (Q φ)) J := by
    have := test_int hW hμ h1 ψ
    simpa only [hψ] using this
  have i2 : Integrable fun z => μ (f z) * φ z := N25_2.integrable_mul_test (hμ.comp hd.continuousOn hf) φ
  rw [← test_mean hV hm h2 φ]
  simp only [hQ]
  rw [integral_add i1 (integrable_const _), integral_const, e1, hQi μ φ, probReal_univ, one_smul,
    ← integral_add i2 (N25_2.integrable_mul_test hb φ)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show μ (f z) * φ z + b z * φ z = (μ (f z) + b z) * φ z
  ring

end IGBlueprint.Lib.N79_1Rul.Rai
