import IGBlueprint.Lib.N28_2VariableOpeningRead
import IGBlueprint.Lib.N28_2RetainedOpeningRead
import IGBlueprint.Lib.N29_2ExteriorCorrection
import Mathlib.MeasureTheory.Function.FactorsThrough
import LQGMetric.Field.StandardBorelDistOn

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 PlaneTurn

/-- The measurable causal exterior chart of the original trace extends
to all ambient ray codes, with its exact pullback on every history
that has an actual generated extension through the recorded cut.
No measurability of that history class is assumed. -/
theorem exists_measurable_record_exterior (p : Seed) (s : ℝ) :
    ∃ T : PlaneRay×PlaneField→Fld punctured,Measurable T ∧
      ∀ e H,(∃ g : PlaneRay,g.generated ∧ EqOn e.η g.η (Iic s)) → T (e,H)=N29_1.cutExteriorField p e s H := by
  obtain ⟨F,G,hF,hG,hcausal,he⟩ := N29_2.exists_measurable_exteriorCorrection_from_trace p s
  let S := {e : PlaneRay // ∃ g : PlaneRay,g.generated ∧ EqOn e.η g.η (Iic s)}
  let f := fun e : S=>F e.1.η
  let b := fun e : S=>G e.1.η
  have htrace (e : S) {g : PlaneRay} (hg : EqOn e.1.η g.η (Iic s)) : e.1.trace s=g.trace s := by
    unfold PlaneRay.trace
    rw [hg.image_eq]
  have hEq (e : S) : EqOn (f e) (localCoord (e.1.inv s)) (points punctured) ∧
      EqOn (b e) (fun w=>-e.1.chartTerm p s (localCoord (e.1.inv s) w)) (points punctured) := by
    obtain ⟨g,hg,hh⟩ := e.2
    obtain ⟨hF',hG'⟩ := hcausal e.1.η g.η hh
    have ht := htrace e hh
    have hI : e.1.inv s=g.inv s := by unfold PlaneRay.inv;rw [ht]
    have hD : e.1.exterior s=g.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [ht]
    have hJ : e.1.jCoord s=g.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hI]
    have hL : e.1.extLog s=g.extLog s := by unfold PlaneRay.extLog;rw [hD]
    have hC : e.1.chartTerm p s=g.chartTerm p s := by funext w;simp [PlaneRay.chartTerm,hJ,hL]
    simpa [f,b,hF',hG',hI,hC] using he g hg
  have hGeo (e : S) : DifferentiableOn ℂ (localCoord (e.1.inv s)) (points punctured) ∧
      InjOn (localCoord (e.1.inv s)) (points punctured) ∧
      ContinuousOn (fun w=>-e.1.chartTerm p s (localCoord (e.1.inv s) w)) (points punctured) := by
    obtain ⟨g,hg,hh⟩ := e.2
    have ht := htrace e hh
    have hI : e.1.inv s=g.inv s := by unfold PlaneRay.inv;rw [ht]
    have hD : e.1.exterior s=g.exterior s := by unfold PlaneRay.exterior PlaneRay.domain;rw [ht]
    have hJ : e.1.jCoord s=g.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hI]
    have hL : e.1.extLog s=g.extLog s := by unfold PlaneRay.extLog;rw [hD]
    have hC : e.1.chartTerm p s=g.chartTerm p s := by funext w;simp [PlaneRay.chartTerm,hJ,hL]
    have hf := (N24_5Ray.atTip_of_generated hg s).1
    have H := isConformalBijection_chart hf
    rw [hI,hC,points_punctured]
    refine ⟨H.1,H.2.injOn,((continuousOn_chartTerm hf p).comp H.1.continuousOn ?_).neg⟩
    rw [←exterior_eq hf];exact fun u hu=>⟨u,hu,rfl⟩
  have hη : Measurable (fun e : S=>e.1.η) := ((Measurable.of_eval fun t=>N24_5.measurable_rayη t)).comp measurable_subtype_coe
  have hfM (u : ℂ) : Measurable (fun e=>f e u) := (measurable_pi_apply u).comp (hF.comp hη)
  have hbM (u : ℂ) : Measurable (fun e=>b e u) := (measurable_pi_apply u).comp (hG.comp hη)
  have hPull := N29_2.measurable_pullAdd_chartFamily (U:=⊤) (V:=punctured) f b
    (fun e=>(hGeo e).1.congr (hEq e).1) (fun e=>(hGeo e).2.1.congr (hEq e).1.symm)
    (fun _ _ _=>trivial) (fun u _=>hfM u) (fun e=>(hGeo e).2.2.congr (hEq e).2) (fun u _=>hbM u)
  let A := {y : PlaneRay×PlaneField // ∃ g : PlaneRay,g.generated ∧ EqOn y.1.η g.η (Iic s)}
  let G' := fun y : A=>pullAdd punctured (f ⟨y.1.1,y.2⟩) (b ⟨y.1.1,y.2⟩) y.1.2
  have hG' : Measurable G' := hPull.comp ((measurable_snd.comp measurable_subtype_coe).prodMk
    ((measurable_fst.comp measurable_subtype_coe).subtype_mk))
  obtain ⟨T,hT,heT⟩ := hG'.exists_eq_measurable_comp (f:=(Subtype.val : A→PlaneRay×PlaneField))
  refine ⟨T,hT,fun e H hg=>?_⟩
  have he := congrFun heT (⟨(e,H),hg⟩ : A)
  change G' ⟨(e,H),hg⟩=T (e,H) at he
  rw [←he]
  unfold G' N29_1.cutExteriorField
  exact N4_6FieldRead.pullAdd_congr_on (hEq ⟨e,hg⟩).1 (hEq ⟨e,hg⟩).2

end IGBlueprint.Lib.N28_2
