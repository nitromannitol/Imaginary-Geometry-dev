import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1ProjectionRecover
import IGBlueprint.Lib.N21_3TestMean
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_5K

/-! Recovery from finite orthogonal projections for the outward record.
The safe event is determined by the observed physical curve, and the
unconditional projection law is that of the original Dirichlet field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric Complex
open scoped Classical NNReal ENNReal

namespace IGBlueprint.Lib.N42_1CutProjection

open InteractingSLE N2_2Integrand N42_1ProjectionRecover

/-- The initial field has the projection test on the whole half-plane. -/
theorem initial_projection {b : Steps} (hb : b.valid) :
    ProjectionTest b.law (⊥ : MeasurableSpace HField) id b.mean (fun _ => H) := by
  have hmean := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn hmean.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hGFF : GFF b.law id b.mean :=
    N25_2.gff_gffLaw (zbAdmissible_of_subset_H (U := hWin) subset_rfl) hmi
  haveI : IsProbabilityMeasure b.law := hGFF.1
  let M := regular hWin b.mean
  have hMH : IsHarmonicDistOn M H := ⟨b.mean,hmean.1,fun φ _ => N25_2.regular_apply hmi φ⟩
  apply projectionTest_of bot_le measurable_id hMH
  · exact ae_of_all _ fun _ => ⟨QuantumZipper.isOpen_H,subset_rfl,hMH⟩
  · intro φ
    rw [condExp_bot]
    filter_upwards with g
    have he := Exist.StagedLaw.integral_cexp_of_isZBGFFProcess hGFF.2.2 φ
    rw [show M φ = ∫ z,b.mean z*φ z from N25_2.regular_apply hmi φ]
    unfold charGaussian
    rw [he]
    change cexp (I * (↑(∫ z, b.mean z * φ z):ℂ) - ↑(1/2 * greenCov H φ φ)) = _
    congr 1
    push_cast
    ring

/-- Compactly supported probes avoid a record's trace by a measurable
condition on the record alone. -/
theorem measurable_safe {Y : Type} [MeasurableSpace Y] {Z : HField → Y}
    {q : Y → Curve} (hq : Measurable q) {n : ℕ} (v : Fin n → HTest) :
    MeasurableSet[observed Z] {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace} := by
  have he : {g | ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace} =
      ⋂ i : Fin n, (q ∘ Z) ⁻¹' {c | Disjoint c.finiteTrace (tsupport (v i : ℂ → ℝ))} := by
    ext g
    simp only [mem_setOf_eq,mem_iInter,mem_preimage,Function.comp_apply]
    constructor
    · intro h i
      exact Set.disjoint_left.2 fun z htr hz => (h i hz).2 htr
    · intro h i z hz
      exact ⟨(v i).tsupport_subset hz,fun htr => Set.disjoint_left.1 (h i) htr hz⟩
  rw [he]
  exact MeasurableSet.iInter fun i => (hq.comp (comap_measurable Z))
    (N4_1.measurableSet_disjoint_finiteTrace (isClosed_tsupport (v i : ℂ → ℝ)))

/-- An actual observed Gaussian law with harmonic conditional mean
yields the marked recovery asserted in the frozen cut law. -/
theorem recovers_of_greenGiven {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {Y : Type} [MeasurableSpace Y] [MeasurableEq Y] {Z : HField → Y} (hZ : Measurable Z)
    {q : Y → Curve} (hq : Measurable q) {M : HField → HField}
    (hG : GreenGiven b.law (readSigma b.law Z) id M (fun g => H \ (q (Z g)).finiteTrace))
    (hM : ∀ᵐ g ∂b.law, HarmonicDist (M g) (H \ (q (Z g)).finiteTrace))
    {n : ℕ} (v : Fin n → HTest) (hv : OrthonormalTests v) :
    Recovers b.law (remainder v b.mean)
      (fun g => if ∀ i, tsupport (v i : ℂ → ℝ) ⊆ H \ (q (Z g)).finiteTrace then some (Z g) else none) := by
  have hmean := N42_1WordField.steps_mean_spec hb
  have hmi : LocallyIntegrableOn b.mean (points hWin) :=
    ContinuousOn.locallyIntegrableOn hmean.1.continuousOn QuantumZipper.isOpen_H.measurableSet
  have hMH : IsHarmonicDistOn (regular hWin b.mean) H :=
    ⟨b.mean,hmean.1,fun φ _ => N25_2.regular_apply hmi φ⟩
  have hPT : ProjectionTest b.law (observed Z) id b.mean (fun g => H \ (q (Z g)).finiteTrace) := by
    apply projectionTest_of hZ.comap_le measurable_id hMH
    · filter_upwards [hM] with g hg
      exact ⟨QuantumZipper.isOpen_H.sdiff (N4_5K.isClosed_finiteTrace _),sdiff_subset,hg⟩
    · intro φ
      have hfun : (fun g : HField => cexp (I*(g φ:ℂ))) = fun g => cis (g φ) := by
        funext g
        unfold cis
        rw [mul_comm]
      change b.law[fun g : HField => cexp (I * (g φ:ℂ)) | observed Z] =ᵐ[b.law] _
      rw [hfun]
      have hi : Integrable (fun g : HField => cis (g φ)) b.law :=
        (integrable_const (1:ℝ)).mono'
          (((show Continuous cis from by unfold cis; fun_prop).measurable.comp
            (measurable_distOn_apply φ)).aestronglyMeasurable) (ae_of_all _ fun _ => (norm_cis _).le)
      exact (N21_3.condExp_read_eq_observed hZ hi).symm.trans (hG.2.2 φ)
  exact recovers_of_projection hZ hPT (initial_projection hb) hv (measurable_safe hq v)

end IGBlueprint.Lib.N42_1CutProjection

#print axioms IGBlueprint.Lib.N42_1CutProjection.initial_projection
#print axioms IGBlueprint.Lib.N42_1CutProjection.measurable_safe
#print axioms IGBlueprint.Lib.N42_1CutProjection.recovers_of_greenGiven
