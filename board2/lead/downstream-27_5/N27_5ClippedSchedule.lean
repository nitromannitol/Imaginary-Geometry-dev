import IGBlueprint.Lib.N27_5ProperRecords
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N42_1RecordOperations

/-! Fixed rational ordinary gate cuts are requested on each compact
exit level using the literal clipped time. This produces an adapted
all-disclosure schedule on the original proper reference field,
including samples exiting the level before the chosen clock. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N27_5ClippedSchedule
open N22_1 N20_0 N42_1ListCode N42_1RecordOperations N27_5ProperRecords

variable {n : ℕ} [NeZero n]

def clipTime (U : Window) (z : Fin n→ℂ) (γ : Fin n→Ray)
    (q : Fin n→ℝ) (N : Fin n→ℕ) (i : Fin n) : ℝ :=
  min (q i) (Ray.endTime (around U (z i)) (γ i) (N i))

def schedule (U : Window) (z : Fin n→ℂ) (γ : Fin n→Ray)
    (q : Fin n→ℝ) (N : Fin n→ℕ) : Schedule n n :=
  fun i=>⟨i,.cut (clipTime U z γ q N i),true⟩

theorem measurable_cut : Measurable RayCut.cut := by
  apply measurable_comap_iff.2
  exact N21_3.measurable_some_comp (N21_3.measurable_some_comp measurable_id)

theorem measurable_request (i : Fin n) : Measurable (fun t : ℝ=>(⟨i,.cut t,true⟩ : Request n)) := by
  apply measurable_comap_iff.2
  exact measurable_const.prodMk (measurable_cut.prodMk measurable_const)

/-- On an actual stopped coordinate, the event that the exit
capacity has passed is exactly the outside test at that time. -/
theorem exitTime_le_iff {V : Window} {e : PlaneRay} (he : e.stoppedAt V) (t : ℝ) :
    e.exitTime V≤t ↔ e.η t∉points V := by
  constructor
  · intro ht
    have hClip := congrArg (fun r : PlaneRay=>r.η t) he.2.2
    change e.η (min (e.exitTime V) t)=e.η t at hClip
    rw [min_eq_left ht] at hClip
    exact hClip ▸ he.1
  · intro h
    exact le_of_not_gt fun hlt=>h (he.2.1 t hlt)

/-- The proper experiment's clipped fixed clock has an adapted
schedule, with a genuine positive request for each label. -/
theorem adapted_clipped_schedule {Ω : Type} [MeasurableSpace Ω]
    (U : Window) (hU : U≠⊤) (P : Measure Ω) (z : Fin n→ℂ)
    (γ : Ω→Fin n→Ray) (hγ : Measurable γ)
    (hCont : ∀ᵐ ω∂P,∀ i l,γ ω i l∈planeCont)
    (hCons : ∀ᵐ ω∂P,∀ i,Ray.consistent (exhauster (around U (z i))) (γ ω i))
    (q : Fin n→ℝ) (N : Fin n→ℕ) :
    let s := fun ω=>schedule U z (γ ω) q N
    Schedule.adapted U z P γ s .all ∧ ∀ ω,Schedule.positive (s ω) := by
  let s (ω : Ω) := schedule U z (γ ω) q N
  let τ (i : Fin n) (ω : Ω) := clipTime U z (γ ω) q N i
  have hR (i : Fin n) (l : ℕ) : Measurable (fun ω=>γ ω i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hγ)
  have hτ (i : Fin n) : AEMeasurable (τ i) P :=
    aemeasurable_const.min (aemeasurable_exitTime (hR i (N i))
      (hCont.mono fun ω hw=>hw i (N i)) (exhauster (around U (z i)) (N i)))
  have hs : AEMeasurable s P := aemeasurable_pi_iff.2 fun i=>
    (measurable_request i).comp_aemeasurable (hτ i)
  let entry (i : Fin n) (ω : Ω) : Fin n×RayCut×Bool×Ray :=
    (i,.cut (τ i ω),true,fun l=>(γ ω i l).absolute (τ i ω))
  have hEntry (i : Fin n) : AEMeasurable (entry i) P :=
    aemeasurable_const.prodMk ((measurable_cut.comp_aemeasurable (hτ i)).prodMk
      (aemeasurable_const.prodMk (aemeasurable_pi_iff.2 fun l=>
        aemeasurable_absolute (hR i l) (hCont.mono fun ω hw=>hw i l) (hτ i))))
  have hReport (ω : Ω) : Schedule.record U z (γ ω) (s ω) .all=
      List.ofFn (fun i=>entry i ω) := by
    rw [Schedule.record,proper_report_absolute hU,List.map_ofFn]
    congr 1
  have hFull : AEMeasurable (fun ω=>Schedule.record U z (γ ω) (s ω) .all) P :=
    (measurable_ofFn.comp_aemeasurable (aemeasurable_pi_iff.2 hEntry)).congr (ae_of_all _ fun ω=>(hReport ω).symm)
  refine ⟨⟨hs,fun i=>?_⟩,fun ω=>⟨0,by simp [s,schedule]⟩⟩
  let old (ω : Ω) := Request.report U z (γ ω) ((List.ofFn (s ω)).take i) .all
  let now (ω : Ω) (t : RayCut) := Request.report U z (γ ω)
    ((List.ofFn (s ω)).take i ++ [⟨i,t,true⟩]) .all
  have hOldEq (ω : Ω) : old ω=(Schedule.record U z (γ ω) (s ω) .all).take i := by
    unfold old Schedule.record
    rw [proper_report_absolute hU,proper_report_absolute hU,List.map_take]
  have hOld : AEMeasurable old P :=
    ((measurable_take default i).comp_aemeasurable hFull).congr (ae_of_all _ fun ω=>(hOldEq ω).symm)
  have hNow (ω : Ω) : now ω (.cut (τ i ω))=old ω ++ [entry i ω] := by
    unfold now old
    rw [proper_report_absolute hU,proper_report_absolute hU,List.map_append]
    simp [entry,RayCut.sample]
  have hNowMeas : AEMeasurable (fun ω=>now ω (.cut (τ i ω))) P :=
    (measurable_snoc.comp_aemeasurable (hOld.prodMk (hEntry i))).congr
      (ae_of_all _ fun ω=>(hNow ω).symm)
  refine ⟨ae_of_all _ fun ω=>⟨N i,min_le_right _ _⟩,
    ⟨hOld,fun _=>(i,false),measurable_const,ae_of_all _ fun _=>rfl⟩,
    ⟨hNowMeas,fun _=>true,measurable_const,ae_of_all _ fun _=>rfl⟩,?_⟩
  intro t
  let read (r : Reports n) : ℂ := ((r.getD i default).2.2.2 (N i)).η t
  have hRead : Measurable read := (measurable_pi_apply t).comp
    (measurable_planeη.comp ((measurable_pi_apply (N i)).comp
      (measurable_snd.snd.snd.comp (measurable_getD default i))))
  let V := exhauster (around U (z i)) (N i)
  let B : Set (Reports n) := {r | q i≤t ∨ read r∉points V}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_const).union (hRead V.isOpen.measurableSet).compl
  have hGet (ω : Ω) : (now ω (.cut t)).getD i default=
      (i,.cut t,true,fun l=>(γ ω i l).absolute t) := by
    unfold now
    rw [proper_report_absolute hU,List.map_append]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,
      List.length_take,Nat.min_eq_left i.2.le,RayCut.sample]
  refine ⟨(fun ω=>now ω (.cut t)) ⁻¹' B,⟨B,hB,rfl⟩,?_⟩
  filter_upwards [hCons] with ω hω
  have hReadEq : read (now ω (.cut t))=(γ ω i (N i)).η t := by
    unfold read
    rw [hGet]
    change (γ ω i (N i)).η (min t t)=_
    rw [min_self]
  change (q i≤t ∨ read (now ω (.cut t))∉points V) ↔ τ i ω≤t
  rw [hReadEq,←exitTime_le_iff (hω i (N i)).1]
  exact min_le_iff.symm

end IGBlueprint.Lib.N27_5ClippedSchedule

#print axioms IGBlueprint.Lib.N27_5ClippedSchedule.exitTime_le_iff
#print axioms IGBlueprint.Lib.N27_5ClippedSchedule.adapted_clipped_schedule
