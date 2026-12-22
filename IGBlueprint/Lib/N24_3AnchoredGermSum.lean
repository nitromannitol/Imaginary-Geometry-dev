import IGBlueprint.Lib.N24_3AnchoredGerm
import IGBlueprint.Lib.N22_1AeMapSourceSigma

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1
open QuantumZipper.GermZeroOne

/-- Descend actual fixed-index exit geometry through the standard Borel
source code, including index recovery precisely on the survival event. -/
theorem anchored_exit_geometry (p : Seed) (hp : p.good) (s : ℝ) (i : ℤ)
    (V : Window) (hV0 : 0∈points V) (hVb : Bornology.IsBounded (points V)) :
    ∀ᵐ z∂p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V),
      z∈planeCont ∧ z.stoppedAt V ∧ (s< z.exitTime V→ z.index s=i) := by
  let R (e : PlaneRay) := (anchoredRay s i e).exitRay V
  have hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  have hc : ∀ᵐ e∂p.rayLaw,e∈planeCont := hPL.2.1.mono fun e h=>⟨continuous_of_generated h.1,h.2.1⟩
  let Q := p.rayLaw.map encodePlane
  haveI : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff measurable_encodePlane.aemeasurable).2 inferInstance
  have hQD : Q.map decodePlane=p.rayLaw := by
    change (p.rayLaw.map encodePlane).map decodePlane=p.rayLaw
    rw [Measure.map_map measurable_decodePlane measurable_encodePlane,Function.comp_def,
      Measure.map_congr (hc.mono fun e he=>decodePlane_encode he),Measure.map_id']
  have hm : AEMeasurable R p.rayLaw := by
    have ha := aemeasurable_anchoredRay hc s i
    let A := ha.mk (anchoredRay s i)
    have hAc : ∀ᵐ e∂p.rayLaw,A e∈planeCont := by
      filter_upwards [hc,ha.ae_eq_mk] with e he hEq
      show ha.mk (anchoredRay s i) e∈planeCont
      rw [←hEq]; exact liftRay_cont he _
    exact ((aemeasurable_exitRay ha.measurable_mk hAc V).congr
      (ha.ae_eq_mk.mono fun e he=>by simp [R,←he]))
  have hGeo : ∀ᵐ e∂p.rayLaw,R e∈planeCont ∧ (R e).stoppedAt V ∧
      (s<(R e).exitTime V→(R e).index s=i) := by
    filter_upwards [hc,hPL.2.1] with e he hg
    let a := anchoredRay s i e
    have ha : a∈planeCont := liftRay_cont he _
    have hhit : ∃ t,a.η t∉points V := by
      exact (generated_has_exit hg.1 hV0 hVb : ∃ t,e.η t∉points V)
    obtain ⟨hT,hS⟩ := exitRay_stopped_of_hit hV0 ha.1.2 (hg.1 0).1 hhit
    refine ⟨⟨⟨ha.1.1.comp (continuous_const.min continuous_id),ha.1.2.comp (continuous_const.min continuous_id)⟩,
      ha.2.comp (continuous_const.min continuous_id)⟩,hS,?_⟩
    intro ht
    change (a.absolute (a.exitTime V)).index s=i
    have hts : s< a.exitTime V := hT ▸ ht
    have heq : (a.absolute (a.exitTime V)).index s=a.index s := by
      simp [PlaneRay.index,PlaneRay.absolute,min_eq_right hts.le]
    rw [heq]
    change (anchoredRay s i e).index s=i
    rw [anchoredRay,liftRay_index]
    omega
  letI : StandardBorelSpace RealPathCode := StandardBorelSpace.prod
  letI : StandardBorelSpace PlaneCode := StandardBorelSpace.prod
  have hGQ := ae_of_ae_map measurable_decodePlane.aemeasurable (hQD.symm ▸ hGeo)
  have h := ae_map_continuous_ray_sigmaFinite
    (A:=fun e=>e∈planeCont ∧ e.stoppedAt V ∧ (s<e.exitTime V→e.index s=i))
    ((hQD.symm ▸ hm).comp_aemeasurable measurable_decodePlane.aemeasurable)
    (hGQ.mono fun _ h=>h.1) hGQ
  have e1 : (Q.map decodePlane).map R=Q.map (fun x=>R (decodePlane x)) :=
    AEMeasurable.map_map_of_aemeasurable (hQD.symm ▸ hm) measurable_decodePlane.aemeasurable
  rw [←e1,hQD] at h
  exact h

/-- Right continuity of the completed stopped absolute filtration under
any measure dominated by the actual anchored entrance intensity. -/
theorem source_exit_right_germ_of_ac (p : Seed) (hp : p.good) (V : Window)
    (hV0 : 0∈points V) (hVb : Bornology.IsBounded (points V))
    {P : Measure PlaneRay}
    (hAc : ∀ s : ℝ,P≪Measure.sum (fun i : ℤ=>p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)))
    (s : ℝ) (A : Set PlaneRay)
    (hA : ∀ n,Known P (observed (fun e=>e.absolute (s+epsSeq n))) A) :
    Known P (observed (fun e=>e.absolute s)) A := by
  let ν (i : ℤ) := p.rayLaw.map (fun e=>(anchoredRay s i e).exitRay V)
  have hG (i : ℤ) := anchored_exit_geometry p hp s i V hV0 hVb
  exact absolute_right_germ_anchor_sum (hAc s) s V
    (fun i=>(hG i).mono fun _ h=>h.1)
    (fun i=>(hG i).mono fun _ h=>h.2.1)
    (fun i=>(hG i).mono fun _ h=>h.2.2)
    (fun i=>anchored_exit_right_germ p hp s i V hV0 hVb) hA

end IGBlueprint.Lib.N24_3
