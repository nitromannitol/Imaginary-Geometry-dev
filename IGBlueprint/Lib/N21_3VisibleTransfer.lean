import IGBlueprint.Lib.N21_3VisibleRecord
import IGBlueprint.Lib.N21_2EntranceAe

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem visible_ray_law_eq {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) :
    J.map (visibleRay p ∘ Prod.fst)=K.map (visibleRay p ∘ Prod.fst) := by
  by_cases hr : p.ρ=0
  · simpa [visibleRay,hr,Function.comp_def] using (actual_ray_law_eq hp hJ hK).2
  · simpa [visibleRay,hr,Function.comp_def] using (actual_ray_law_eq hp hJ hK).1 hr

theorem ae_visible_ray {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) {P : PlaneRay→Prop}
    (h : ∀ᵐ x∂J,P (visibleRay p x.1)) :
    ∀ᵐ c∂J.map (encodePlane ∘ visibleRay p ∘ Prod.fst), P (decodePlane c) := by
  haveI := hJ.1
  let E (x : PlanePair p) : PlaneCode×PlaneField :=
    (encodePlane x.1,anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor x.2)
  let D (z : PlaneCode×PlaneField) : PlanePair p := (decodePlane z.1,reduceField p.r z.2)
  have hEm : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk
    ((measurable_anchorLift _ _).comp measurable_snd)
  have hDm : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk
    ((measurable_reduce p.r).comp measurable_snd)
  have hDE : D ∘ E =ᵐ[J] id := by
    filter_upwards [hJ.2.2.1] with x hx
    exact Prod.ext (decodePlane_encode (admissible_cont hx))
      (reduce_anchorLift (seed_r_pos hp) mass_entrancePlaneAnchor x.2)
  have hmap : (J.map E).map D=J := by
    rw [Measure.map_map hDm hEm,Measure.map_congr hDE,Measure.map_id]
  have hEh : ∀ᵐ z∂J.map E,P (visibleRay p (D z).1) :=
    ae_of_ae_map hDm.aemeasurable (hmap.symm ▸ h)
  letI : StandardBorelSpace (PlaneCode×PlaneField) := StandardBorelSpace.prod
  haveI : IsProbabilityMeasure (J.map E) := (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance
  let F (z : PlaneCode×PlaneField) := encodePlane (visibleRay p (D z).1)
  have hF : Measurable F := measurable_encodePlane.comp ((measurable_visibleRay p).comp (measurable_fst.comp hDm))
  have hEh' : ∀ᵐ z∂J.map E,P (decodePlane (F z)) := by
    filter_upwards [hEh] with z hz
    have hc := decodePlane_cont z.1
    have hv : visibleRay p (D z).1 ∈ N20_0.planeCont := by
      by_cases hr : p.ρ=0
      · simp only [visibleRay,if_pos hr,PlaneRay.forget]
        exact ⟨hc.1,continuous_const⟩
      · simpa [D,visibleRay,hr] using hc
    rw [show decodePlane (F z)=visibleRay p (D z).1 from decodePlane_encode hv]
    exact hz
  have hh := ae_map_pred_standard (P:=J.map E) (p:=fun c=>P (decodePlane c)) hF hEh'
  have hFmap : (J.map E).map F=J.map (encodePlane ∘ visibleRay p ∘ Prod.fst) := by
    rw [show F=(encodePlane ∘ visibleRay p ∘ Prod.fst) ∘ D from rfl,← Measure.map_map
      (measurable_encodePlane.comp ((measurable_visibleRay p).comp measurable_fst)) hDm,hmap]
  rwa [hFmap] at hh

theorem ae_visible_transfer {p : Seed} (hp : p.good) {J K : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (hK : PlanePrescription p K) {P : PlaneRay→Prop}
    (h : ∀ᵐ x∂K,P (visibleRay p x.1)) :
    ∀ᵐ x∂J,P (visibleRay p x.1) := by
  have hm := (measurable_visibleRay p).comp (measurable_fst : Measurable (Prod.fst : PlanePair p→PlaneRay))
  have he := congrArg (Measure.map encodePlane) (visible_ray_law_eq hp hJ hK)
  rw [Measure.map_map measurable_encodePlane hm,Measure.map_map measurable_encodePlane hm] at he
  have hh := ae_of_ae_map (measurable_encodePlane.comp hm).aemeasurable (he.symm ▸ ae_visible_ray hp hK h)
  filter_upwards [hh,hJ.2.2.1] with x hx ha
  have hc := admissible_cont ha
  have hv : visibleRay p x.1∈N20_0.planeCont := by
    by_cases hr : p.ρ=0
    · simp only [visibleRay,if_pos hr,PlaneRay.forget]
      exact ⟨hc.1,continuous_const⟩
    · simpa [visibleRay,hr] using hc
  exact (decodePlane_encode hv) ▸ hx

end IGBlueprint.Lib.N21_3
