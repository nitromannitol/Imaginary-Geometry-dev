import IGBlueprint.Lib.N25_6AbsoluteMarkedRead
import IGBlueprint.Lib.N25_6RawReadMeas
import IGBlueprint.Lib.N22_1MarkedFiber

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N22_1 LQGMetric

/-- On a finite earlier-anchor component, the real field and radial
future have exactly their full marked restart law. All source
measurability is proved via the actual continuous path codes. -/
theorem anchored_raw_fiber {Q : Measure N21_2.EntranceSample} [IsProbabilityMeasure Q]
    (p : Seed) (a : ℝ) (i : ℤ) {F : N21_2.EntranceSample→PlaneField} (hF : Measurable F)
    (τ : PlaneRay→ℝ) (K : Kernel CutRec RawDiskPair) [IsMarkovKernel K]
    (hData : ∀ θ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past θ →
      let e := fun x : N21_2.EntranceSample=>(entranceJoin p x).1
      let t := θ∘e
      Given Q (fun x=>(e x).record p.ρ (t x))
        (fun x=>((e x).inward (t x),rawDiskField p (e x) (t x)
          (shift (F x) (-((e x).index (t x):ℝ)*p.r)))) K)
    (hStop : RecordStop p.rayLaw PlaneRay.past (fun e=>max a (τ (anchoredRay a i e))))
    (hτJ : AEMeasurable τ ((Q.map (anchoredSampler p a i F)).map Prod.fst))
    (hGen : ∀ᵐ x∂Q,(entranceJoin p x).1.generated) :
    let J := Q.map (anchoredSampler p a i F)
    let J' := J.restrict {z|a<τ z.1}
    Given J' (markedObservation τ) (fun x=>absoluteDiskRead p (τ x.1) x)
      (rawMarkedKernel p K) := by
  intro J J'
  let e (x : N21_2.EntranceSample) := (entranceJoin p x).1
  let θ (f : PlaneRay) := max a (τ (anchoredRay a i f))
  let t := θ∘e
  let R := anchoredSampler p a i F
  have hR := measurable_anchoredSampler p a i hF
  have he (x : N21_2.EntranceSample) : e x∈planeCont := decodePlane_cont (x.1 0).1
  have hCont : ∀ᵐ x∂Q,(R x).1∈planeCont := ae_of_all _ fun x=>liftRay_cont (he x) _
  have ht : ∀ᵐ x∂Q,a≤t x := ae_of_all _ fun _=>le_max_left _ _
  let H₁ (z : PlaneRay×PlaneField) := (max a (τ z.1),z.1.absolute (max a (τ z.1)))
  let G₁ (z : PlaneRay×PlaneField) := absoluteDiskRead p (max a (τ z.1)) z
  have hGiven := raw_marked_given_of_cut p a i (ae_of_all _ he) ht K (hData θ hStop)
  have hGiven' : Given Q (H₁∘R) (G₁∘R) (rawMarkedKernel p K) := by
    apply RMk.given_congr hGiven (ae_of_all _ fun _=>rfl)
    filter_upwards [hGen] with x hx
    exact (absoluteDiskRead_anchored p (he x) hx a i (t x) (F x)).symm
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  letI : StandardBorelSpace N21_2.EntranceSample := StandardBorelSpace.prod
  have hGm : AEMeasurable G₁ J := by
    apply aemeasurable_radial_field_of_source hR hCont hGiven'.2.1
    filter_upwards [hCont] with x hx
    exact absoluteDiskRead_cont p (max a (τ (R x).1)) (R x) hx
  have htJ : AEMeasurable (fun z : PlaneRay×PlaneField=>max a (τ z.1)) J :=
    aemeasurable_const.max (hτJ.comp_measurable measurable_fst)
  have hCJ : ∀ᵐ z∂J,z.1∈planeCont :=
    (ae_map_iff hR.aemeasurable (measurableSet_planeCont.preimage measurable_fst)).2 hCont
  have hHm : AEMeasurable H₁ J := htJ.prodMk (aemeasurable_absolute measurable_fst hCJ htJ)
  have hGivenJ : Given J H₁ G₁ (rawMarkedKernel p K) :=
    given_pushforward hR.aemeasurable hHm hGm hGiven'
  let B : Set MarkedHistory := {z|a<z.1}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_fst
  have hT : {z : PlaneRay×PlaneField|a<τ z.1}=H₁ ⁻¹' B := by
    ext z
    change (a<τ z.1)↔a< max a (τ z.1)
    simp
  have hRes : Given J' H₁ G₁ (rawMarkedKernel p K) := by
    change Given (J.restrict {z : PlaneRay×PlaneField|a<τ z.1}) H₁ G₁ (rawMarkedKernel p K)
    rw [hT]
    exact given_restrict_record hGivenJ hB
  have htJ' : AEMeasurable (fun z : PlaneRay×PlaneField=>τ z.1) J :=
    hτJ.comp_measurable measurable_fst
  have hs : ∀ᵐ z∂J',a<τ z.1 :=
    ae_restrict_mem₀ (htJ'.nullMeasurableSet_preimage (measurableSet_lt measurable_const measurable_id))
  apply RMk.given_congr hRes
  · filter_upwards [hs] with z hz
    simp [H₁,markedObservation,max_eq_right hz.le]
  · filter_upwards [hs] with z hz
    simp [G₁,max_eq_right hz.le]

end IGBlueprint.Lib.N25_6
