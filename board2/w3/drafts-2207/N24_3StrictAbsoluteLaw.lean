import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N24_3StrictAbsoluteStopped

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N21_1Pair N25_2 LQGMetric

theorem exists_strict_absolute_law_with_lift (p : Seed) (hp : p.good)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
      (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
      let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
      J.map Prod.snd=(P.prod volume).map (model 1 h) ∧ SigmaFinite J ∧
      (∀ᵐ x∂J,∀ t,x.1.canonicalTo t) ∧
      ∀ τ : PlaneRay→ℝ,StrictPlaneRecordStop (J.map Prod.fst) PlaneRay.absolute τ →
        let H := markedObservation τ
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given J H Prod.snd K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  obtain ⟨Q,hQ,F,hF,hRay,hCuts,hRed,hAnchor,hBanks,hData⟩ := exists_strict_absolute_entrance_data p hp
  letI := hQ
  have hJoin := absolute_entrance_join_eq p hp hRay hAnchor hRed hBanks (fun θ hθ=>hData θ (strictPlaneRecordStop_of_recordStop hθ))
  obtain ⟨hMarg,hFin,hGeom⟩ := absolute_entrance_marginal p hp hCuts hAnchor hF hRed hh
  refine ⟨Q,hQ,F,hF,hJoin,hRed,hMarg,hFin,hGeom,?_⟩
  intro τ hτ
  let I := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  let J := ENNReal.ofReal p.r • I
  have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
  have hIJ : I≪J := by
    intro A hA
    change ENNReal.ofReal p.r * I A=0 at hA
    exact (mul_eq_zero.1 hA).resolve_left hpos
  have hτ' : StrictPlaneRecordStop (I.map Prod.fst) PlaneRay.absolute τ :=
    strictPlaneRecordStop_mono_ac (hIJ.map measurable_fst) hτ
  obtain ⟨K,hK,M,hM,hG,hChar,hRep⟩ := strict_absolute_stopped_given p hp hF hRay hBanks hData hτ'
  letI := hK
  refine ⟨K,hK,M,hM,given_smul hG _,?_,?_⟩
  · intro φ
    exact Measure.smul_absolutelyContinuous.ae_le (hChar φ)
  · exact Measure.smul_absolutelyContinuous.ae_le hRep

end IGBlueprint.Lib.N24_3
