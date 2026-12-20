import IGBlueprint.Lib.N21_2PlaneJoinMap
import IGBlueprint.Lib.N21_2AeDescendPred

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_1Pair LQGMetric

theorem ae_entranceJoin (p : Seed) (hp : p.good) {Q : Measure EntranceSample} [IsProbabilityMeasure Q]
    (hQ : (Q.map (sequenceCut 0 ∘ Prod.fst)).map Prod.fst=p.rayLaw)
    {P : PlanePair p→Prop} (h : ∀ᵐ x∂Q,P (entranceJoin p x)) :
    ∀ᵐ x∂Q.map (entranceJoin p),P x := by
  let I := entranceJoin p
  let J := Q.map I
  have hIm := measurable_entranceJoin p
  have hf : J.map Prod.fst=p.rayLaw := by
    rw [show J=Q.map I from rfl,Measure.map_map measurable_fst hIm]
    change Q.map (Prod.fst ∘ sequenceCut 0 ∘ (Prod.fst : EntranceSample→EntranceSequence))=p.rayLaw
    rw [← Measure.map_map measurable_fst ((measurable_sequenceCut 0).comp measurable_fst)]
    exact hQ
  have hAE : ∀ᵐ x∂J,x.1.generated ∧ Continuous x.1.X ∧ x.1.normalized :=
    ae_of_ae_map measurable_fst.aemeasurable (hf.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1)
  let A := anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor
  let C := PlaneCode×PlaneField
  let E (x : PlanePair p) : C := (encodePlane x.1,A x.2)
  let D (x : C) : PlanePair p := (decodePlane x.1,reduceField p.r x.2)
  have hEm : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk ((measurable_anchorLift _ _).comp measurable_snd)
  have hDE : ∀ᵐ x∂J,D (E x)=x := by
    filter_upwards [hAE] with x hx
    exact Prod.ext (decodePlane_encode ⟨N20_0.continuous_of_generated hx.1,hx.2.1⟩) (reduce_anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor x.2)
  letI : StandardBorelSpace (PlaneCode×DiskField) := StandardBorelSpace.prod
  letI : ∀ n : ℕ,MeasurableSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : ∀ n : ℕ,StandardBorelSpace (PlaneCode×DiskField) := fun _=>inferInstance
  letI : StandardBorelSpace EntranceSequence := @StandardBorelSpace.pi_countable ℕ inferInstance (fun _=>PlaneCode×DiskField) (fun _=>inferInstance) (fun _=>StandardBorelSpace.prod)
  letI : Nonempty EntranceSequence := ⟨fun _=>(default,0)⟩
  have hh : ∀ᵐ x∂Q,P (D (E (I x))) := by
    filter_upwards [h,ae_of_ae_map hIm.aemeasurable hDE] with x hx he
    rwa [he]
  have hC := ae_map_pred_standard (P:=Q) (p:=fun c=>P (D c)) (hEm.comp hIm) hh
  rw [← Measure.map_map hEm hIm] at hC
  filter_upwards [ae_of_ae_map hEm.aemeasurable hC,hDE] with x hx he
  rwa [he] at hx

end IGBlueprint.Lib.N21_2
