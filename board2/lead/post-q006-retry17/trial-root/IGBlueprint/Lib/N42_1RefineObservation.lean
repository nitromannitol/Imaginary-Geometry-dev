import IGBlueprint.Lib.N42_1AdvanceTransfer
import IGBlueprint.Lib.N42_1PriorAt
import IGBlueprint.Lib.N42_1Replay
import IGBlueprint.Lib.N42_1PriorFiber

/-! The next record is a jointly Borel function of the original field
and preceding code. Its ready branch is exactly the retained-event
observation of the turned replayed field. Both observations read one
another on the fixed prior fiber. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RefineObservation
open N42_1OutwardCode N42_1Iteration N42_1Replay N42_1RecordReplay
open N42_1RecordUpdate N42_1EventRead N42_1AdvanceFlow N42_1AdvanceMix
open N42_1AdvanceFiber N42_1AdvanceField N42_1PriorFiber N21_2

def replayState (k : ℝ) (b : Steps) (p : RecordCode×HField) : State :=
  (p.1,replay k b (p.1.1,p.2))

theorem measurable_replayState (k : ℝ) (b : Steps) : Measurable (replayState k b) :=
  measurable_fst.prodMk ((measurable_replay k b).comp (measurable_fst.fst.prodMk measurable_snd))

def refineRecord (k : ℝ) (b : Steps) (u : BoundaryPlan) (p : RecordCode×HField) : RecordCode :=
  (step k u (replayState k b p)).1

theorem measurable_refine (k : ℝ) (b : Steps) (u : BoundaryPlan) (hu : u.valid) : Measurable (refineRecord k b u) :=
  ((measurable_step k u hu).comp (measurable_replayState k b)).fst

def normalized (k : ℝ) (b : Steps) (p : RecordCode×HField) : HField :=
  shift (replay k b (p.1.1,p.2)) (p.1.2.2.1*chi k)

theorem measurable_normalized (k : ℝ) (b : Steps) : Measurable (normalized k b) :=
  N25_2.measurable_shiftMap.comp (((measurable_replay k b).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    (measurable_fst.snd.snd.fst.mul_const (chi k)))

theorem refine_atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    refineRecord k b u ((atStage k b u g n).1,g)=(atStage k b u g (n+1)).1 := by
  have hS : replayState k b ((atStage k b u g n).1,g)=atStage k b u g n := by
    apply Prod.ext rfl
    exact (N42_1Replay.atStage_replay k b u g n).symm
  unfold refineRecord
  rw [hS]
  unfold atStage
  rw [Function.iterate_succ_apply']

theorem refine_ended {k : ℝ} {b : Steps} {u : BoundaryPlan} {r : RecordCode} (he : ended u r) :
    ∀ g : HField,refineRecord k b u (r,g)=r := by
  intro g
  unfold refineRecord step
  rw [show (replayState k b (r,g)).1=r from rfl,if_pos he]
  rfl

/-- The ready branch reads the actual closed event of the full turned
replay; it is not a fresh randomized experiment. -/
theorem refine_flow {k : ℝ} {b : Steps} {u : BoundaryPlan} {r : RecordCode} {i : BoundaryTurn}
    (he : ¬ended u r) (hidx : u[r.2.1]?=some i) (hw : (turnWord k i r).ready) (g : HField) :
    refineRecord k b u (r,g)=update k (r,embed i
      (N42_1SampleClosed.event k (turnWord k i r) (i.test (decodeLog r.1))
        (shift (replay k b (r.1,g)) (i.θ*chi k)))) := by
  let H := replay k b (r.1,g)
  let G := shift H (i.θ*chi k)
  have hShift : shift G (-(i.θ*chi k))=H := by
    rw [show G=shift H (i.θ*chi k) from rfl,N21_2.shift_shift_window,add_neg_cancel,N21_2.shift_zero_window]
  unfold refineRecord step
  rw [show (replayState k b (r,g)).1=r from rfl,if_neg he]
  unfold atIndex
  rw [hidx]
  change update k (r,event k i (r,H))=_
  unfold event
  rw [if_pos ((ready_eq hw.1).2 hw),embed_sampled,hShift]

theorem refine_walk {k : ℝ} {b : Steps} {u : BoundaryPlan} {r : RecordCode} {i : BoundaryTurn}
    (he : ¬ended u r) (hidx : u[r.2.1]?=some i) (ho : (turnWord k i r).ordered)
    (hn : ¬(turnWord k i r).ready) (g : HField) :
    refineRecord k b u (r,g)=update k (r,walkEvent k i r) := by
  unfold refineRecord step
  rw [show (replayState k b (r,g)).1=r from rfl,if_neg he]
  unfold atIndex
  rw [hidx]
  change update k (r,event k i (replayState k b (r,g)))=_
  unfold event
  rw [if_neg (fun h=>hn ((ready_eq ho).1 h))]

/-- Injective measurable recoding of an observation retains the same
actual conditional field distribution, even when the inverse is defined
only on the observation's image. -/
theorem condDistrib_recode {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure HField} [IsProbabilityMeasure P] {E : HField→A} (hE : Measurable E)
    {f : A→B} {g : B→A} (hf : Measurable f) (hg : Measurable g) (he : ∀ x,g (f x)=x) :
    ∀ᵐ y∂P,condDistrib id (f∘E) P (f (E y))=condDistrib id E P (E y) := by
  let K := condDistrib id E P
  let L := K.comap g hg
  haveI : IsMarkovKernel L := Kernel.IsMarkovKernel.comap _ _
  have hK := given_condDistrib hE.aemeasurable (measurable_id.aemeasurable (μ:=P))
  have hG : Given P (f∘E) id L := (N14_4.given_comp_iff hf hg he).2 hK
  have hNew := given_condDistrib (hf.comp hE).aemeasurable (measurable_id.aemeasurable (μ:=P))
  filter_upwards [given_kernel_unique hNew hG] with y hy
  rw [hy,Kernel.comap_apply,he]

end IGBlueprint.Lib.N42_1RefineObservation

#print axioms IGBlueprint.Lib.N42_1RefineObservation.refine_atStage
#print axioms IGBlueprint.Lib.N42_1RefineObservation.refine_flow
#print axioms IGBlueprint.Lib.N42_1RefineObservation.refine_walk
#print axioms IGBlueprint.Lib.N42_1RefineObservation.condDistrib_recode
