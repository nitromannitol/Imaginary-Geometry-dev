import IGBlueprint.Lib.N22_1PlaneModel
import IGBlueprint.Lib.N22_1UnpinLift
import IGBlueprint.Lib.N22_1UnpinPhase
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N25_2 LQGMetric

/-- Absolute plane intensity is independent of the chosen unit-mass
section of the period quotient; summing with weight `r` restores the
Lebesgue distribution of the unpinned real constant. -/
theorem unpinned_eq_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0<r) {φ : PlaneTest} (hφ : mass φ=1) :
    ENNReal.ofReal r • Measure.sum (fun n : ℤ => (wpField r).map (fun g=>shift (anchorLift hr hφ g) ((n:ℝ)*r))) =
      (P.prod volume).map (model 1 h) := by
  let U := volume.restrict (Icc (0:ℝ) 1)
  haveI : IsProbabilityMeasure U := isProb_unif
  have hF := measurable_model r hh.measurable
  have hG := measurable_model 1 hh.measurable
  rw [wpField_eq_model hh hr,sum_lift_translates hr hφ hF]
  have hN (n : ℤ) : (P.prod U).map (fun x=>shift (model r h x) ((n:ℝ)*r))=
      (P.prod (U.map (fun u=>r*u+(n:ℝ)*r))).map (model 1 h) := by
    have hm : Measurable (fun u : ℝ=>r*u+(n:ℝ)*r) := (measurable_id.const_mul _).add_const _
    have hprod : P.prod (U.map (fun u=>r*u+(n:ℝ)*r))=(P.prod U).map (Prod.map id (fun u=>r*u+(n:ℝ)*r)) := by
      rw [←Measure.map_prod_map _ _ measurable_id hm,Measure.map_id]
    rw [hprod,Measure.map_map hG (measurable_id.prodMap hm)]
    congr 1
    funext x
    apply field_ext
    intro ψ
    simp only [shift_apply,model,GFFInv.addConst_apply,Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,one_mul]
    unfold mass
    ring
  change ENNReal.ofReal r • Measure.sum (fun n : ℤ=>(P.prod U).map (fun x=>shift (model r h x) ((n:ℝ)*r)))=(P.prod volume).map (model 1 h)
  simp only [hN]
  rw [←Measure.map_sum hG.aemeasurable,←Measure.prod_sum_right,←Measure.map_smul _ hG.aemeasurable,
    ←Measure.prod_smul_right,volume_sum_period_translates hr]

/-- Reading any unit-mass test of the unpinned plane field gives Lebesgue
intensity; the absolute plane measure is therefore sigma-finite. -/
theorem unpinned_mass_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : Measurable h) {φ : PlaneTest} (hφ : mass φ=1) :
    ((P.prod volume).map (model 1 h)).map (fun g=>g φ)=volume := by
  have hM := measurable_model 1 hh
  rw [Measure.map_map (measurable_distOn_apply φ) hM]
  have hEval : (fun g : PlaneField=>g φ) ∘ model 1 h =fun x : Ω×ℝ=>h x.1 φ+x.2 := by
    funext x
    simp only [Function.comp_apply,model,GFFInv.addConst_apply,one_mul]
    change h x.1 φ+mass φ*x.2=_
    rw [hφ,one_mul]
  rw [hEval]
  have hm : Measurable (fun x : Ω×ℝ=>h x.1 φ+x.2) := ((measurable_distOn_apply φ).comp (hh.comp measurable_fst)).add measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS,Measure.prod_apply (hm hS)]
  have hev (ω : Ω) : volume (Prod.mk ω ⁻¹' ((fun x : Ω×ℝ=>h x.1 φ+x.2) ⁻¹' S))=volume S := by
    have he := congrArg (fun Q : Measure ℝ=>Q S) (measurePreserving_add_left volume (h ω φ)).map_eq
    have hm' : Measurable (fun x : ℝ=>h ω φ+x) := measurable_const.add measurable_id
    rw [Measure.map_apply hm' hS] at he
    exact he
  simp_rw [hev]
  simp

theorem sigmaFinite_unpinned_model {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld ⊤} (hh : Measurable h) {φ : PlaneTest} (hφ : mass φ=1) :
    SigmaFinite ((P.prod volume).map (model 1 h)) := by
  apply SigmaFinite.of_map _ (measurable_distOn_apply φ).aemeasurable
  rw [unpinned_mass_one hh hφ]
  infer_instance

end IGBlueprint.Lib.N22_1
