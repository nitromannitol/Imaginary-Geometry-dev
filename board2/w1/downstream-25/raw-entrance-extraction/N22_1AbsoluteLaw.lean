import IGBlueprint.Lib.N22_1AbsoluteStopped
import IGBlueprint.Lib.N22_1EntranceJoinLaw
import IGBlueprint.Lib.N21_1PairConditionalRestart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_1Pair N25_2 LQGMetric

/-- Full absolute intensity from the specified existing entrance
assembly and its normalized conditional Gaussian fields. -/
theorem absolute_law_from_entrance_data (p : Seed) (hp : p.good)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    (Q : Measure EntranceSample) [IsProbabilityMeasure Q]
    (F : EntranceSample→PlaneField) (hF : Measurable F)
    (hRay : Q.map (fun x=>(entranceJoin p x).1)=p.rayLaw)
    (hCuts : ∀ n,(Q.map (sequenceCut n ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    (hRed : ∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2)
    (hAnchor : Q.map Prod.snd=(wpField p.r).map (anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor))
    (hBanks : ∀ᵐ x∂Q,∀ t,(entranceJoin p x).1.hasBanks p t)
    (hData : ∀ (τ : PlaneRay→ℝ),RecordStop p.rayLaw PlaneRay.past τ →
        let e := fun x : EntranceSample=>(entranceJoin p x).1
        let t := τ ∘ e
        let H := fun x=> (e x).record p.ρ (t x)
        let G := fun x=>shift (F x) (-((e x).index (t x):ℝ)*p.r)
        ∃ K : Kernel CutRec PlaneField,∃ _ : IsMarkovKernel K,
          Given Q H G K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂Q,(K (H x)).map (fun g=>g φ)=gaussianReal (kernelMean ⊤ K (H x) φ)
            (greenCov ((e x).outside (t x)) φ φ).toNNReal) ∧
          (∀ᵐ x∂Q,Represents (kernelMean ⊤ K (H x)) ((e x).outside (t x))
            (fun z=>(e x).mean p (t x) z+(-((e x).index (t x)):ℤ)*p.r))) :
    Q.map (entranceJoin p)=entrance p ∧
      let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
      J.map Prod.snd=(P.prod volume).map (model 1 h) ∧ SigmaFinite J ∧
      (∀ᵐ x∂J,∀ t,x.1.canonicalTo t) ∧
      ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
        let H := markedObservation τ
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given J H Prod.snd K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  have hJoin := absolute_entrance_join_eq p hp hRay hAnchor hRed hBanks hData
  obtain ⟨hMarg,hFin,hGeom⟩ := absolute_entrance_marginal p hp hCuts hAnchor hF hRed hh
  refine ⟨hJoin,hMarg,hFin,hGeom,?_⟩
  intro τ hτ
  let I := (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
  let J := ENNReal.ofReal p.r • I
  have hpos : ENNReal.ofReal p.r≠0 := ENNReal.ofReal_ne_zero_iff.2 (seed_r_pos hp)
  have hIJ : I≪J := by
    intro A hA
    change ENNReal.ofReal p.r * I A=0 at hA
    exact (mul_eq_zero.1 hA).resolve_left hpos
  have hτ' : RecordStop (I.map Prod.fst) PlaneRay.absolute τ :=
    recordStop_mono_ac (hIJ.map measurable_fst) hτ
  obtain ⟨K,hK,M,hM,hG,hChar,hRep⟩ := absolute_stopped_given p hp hF hRay hBanks hData hτ'
  letI := hK
  refine ⟨K,hK,M,hM,given_smul hG _,?_,?_⟩
  · intro φ
    exact Measure.smul_absolutelyContinuous.ae_le (hChar φ)
  · exact Measure.smul_absolutelyContinuous.ae_le hRep

/-- One unpinned entrance intensity, with its actual standard Borel
sampling assembly, has the exact entrance quotient, whole-plane field
marginal, and all absolute stopped conditional Gaussian laws. -/
theorem exists_absolute_law_with_lift (p : Seed) (hp : p.good)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
      (∀ᵐ x∂Q,reduceField p.r (F x)=reduceField p.r x.2) ∧
      let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
      J.map Prod.snd=(P.prod volume).map (model 1 h) ∧ SigmaFinite J ∧
      (∀ᵐ x∂J,∀ t,x.1.canonicalTo t) ∧
      ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
        let H := markedObservation τ
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given J H Prod.snd K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  obtain ⟨Q,hQ,F,hF,hRay,hCuts,hRed,hAnchor,hBanks,hData⟩ := exists_absolute_entrance_data p hp
  letI := hQ
  obtain ⟨hJoin,hMarg,hFin,hGeom,hGiven⟩ :=
    absolute_law_from_entrance_data p hp hh Q F hF hRay hCuts hRed hAnchor hBanks hData
  exact ⟨Q,hQ,F,hF,hJoin,hRed,hMarg,hFin,hGeom,hGiven⟩

/-- One unpinned entrance intensity, with its actual standard Borel
sampling assembly, has the exact entrance quotient, whole-plane field
marginal, and all absolute stopped conditional Gaussian laws. -/
theorem exists_absolute_law (p : Seed) (hp : p.good)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P) :
    ∃ Q : Measure EntranceSample,∃ _ : IsProbabilityMeasure Q,∃ F : EntranceSample→PlaneField,
      Measurable F ∧ Q.map (entranceJoin p)=entrance p ∧
      let J := ENNReal.ofReal p.r • (Q.prod (Measure.count : Measure ℤ)).map (absoluteSampler p F)
      J.map Prod.snd=(P.prod volume).map (model 1 h) ∧ SigmaFinite J ∧
      (∀ᵐ x∂J,∀ t,x.1.canonicalTo t) ∧
      ∀ τ : PlaneRay→ℝ,RecordStop (J.map Prod.fst) PlaneRay.absolute τ →
        let H := markedObservation τ
        ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,∃ M : MarkedHistory→PlaneField,
          Measurable M ∧ Given J H Prod.snd K ∧
          (∀ φ : PlaneTest,∀ᵐ x∂J,(K (H x)).map (fun g=>g φ)=gaussianReal (M (H x) φ)
            (greenCov (x.1.outside (τ x.1)) φ φ).toNNReal) ∧
          ∀ᵐ x∂J,x.1.hasBanks p (τ x.1) ∧ Represents (M (H x)) (x.1.outside (τ x.1)) (x.1.mean p (τ x.1)) := by
  obtain ⟨Q,hQ,F,hF,hJoin,_,hMarg,hFin,hGeom,hGiven⟩ := exists_absolute_law_with_lift p hp hh
  exact ⟨Q,hQ,F,hF,hJoin,hMarg,hFin,hGeom,hGiven⟩

end IGBlueprint.Lib.N22_1
