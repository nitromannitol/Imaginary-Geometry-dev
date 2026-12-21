import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N42_1StoppedRecord
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Exist.StagedLawStep
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N21_1DiskJointStop
import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N42_1CutProjection
import IGBlueprint.Lib.N20_0Given


/-! A Borel reconstruction of the next outward record from the previous
record and the retained event, using only the disclosed stopped stage. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordUpdate

open N42_1OutwardCode N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Core := Curve × Word × C(K,Sph)
abbrev Input := RecordCode × EventCode

def previous (r : RecordCode) : Core :=
  (r.2.2.2.1,decodeWord r.2.2.2.2.1,r.2.2.2.2.2.2)

theorem measurable_previous : Measurable previous :=
  measurable_snd.snd.snd.fst.prodMk ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk
    measurable_snd.snd.snd.snd.snd.snd)

def turn (k : ℝ) (p : Input) : Word :=
  let d := (p.2.1-p.1.2.2.1)*chi k/lam k
  ⟨(0,-d)::(previous p.1).2.1.left,(0,d)::(previous p.1).2.1.right⟩

theorem measurable_turn (k : ℝ) : Measurable (turn k) :=
  (N42_1WordReads.measurable_add_zero_labels).comp
    (((measurable_snd.fst.sub measurable_fst.snd.snd.fst).mul_const (chi k) |>.div_const (lam k)).prodMk
      (measurable_previous.comp measurable_fst).snd.fst)

def stage (e : EventCode) : Stage := N42_1StageCode.decode e.2.1.2

theorem measurable_stage : Measurable stage := N42_1StageCode.measurable_decode.comp measurable_snd.fst.snd

def duration (p : Input) : ℝ≥0∞ := p.2.2.2.2.1

theorem measurable_duration : Measurable duration := measurable_snd.snd.snd.snd.fst

def time (p : Input) : ℝ≥0 := (duration p).toNNReal

theorem measurable_time : Measurable time := ENNReal.measurable_toNNReal.comp measurable_duration

def side (e : EventCode) : Side := if e.2.2.1=1 then .left else .right

theorem measurable_side : Measurable side := (measurable_from_nat (f := fun n => if n=1 then Side.left else Side.right)).comp measurable_snd.snd.fst

def distance (p : Input) : ℝ := (side p.2).sign*(duration p).toReal

theorem measurable_distance : Measurable distance :=
  ((measurable_from_top : Measurable Side.sign).comp (measurable_side.comp measurable_snd)).mul
    (ENNReal.measurable_toReal.comp measurable_duration)

/-- The new curve in the previous half-plane chart. -/
def piece (p : Input) : Curve :=
  if p.2.2.1.1 then
    if duration p = ⊤ then Curve.ofRaw (PathMeasurable.raw (stage p.2))
    else N42_1StageCurve.segment (stage p.2) (time p)
  else if duration p = ⊤ then alongRay (side p.2)
    else Curve.ofRaw (rawLine (distance p))

/-- The four coordinates needed for a new curve piece have a small
product type, independent of the size of the retained history. -/
abbrev PieceData := Bool × Stage × ℝ≥0∞ × Side

def pieceData (p : Input) : PieceData :=
  (p.2.2.1.1,stage p.2,duration p,side p.2)

theorem measurable_pieceData : Measurable pieceData :=
  measurable_snd.snd.fst.fst.prodMk ((measurable_stage.comp measurable_snd).prodMk
    (measurable_duration.prodMk (measurable_side.comp measurable_snd)))

def pieceFrom (p : PieceData) : Curve :=
  if p.1 then
    if p.2.2.1=⊤ then Curve.ofRaw (PathMeasurable.raw p.2.1)
    else N42_1StageCurve.segment p.2.1 p.2.2.1.toNNReal
  else if p.2.2.1=⊤ then alongRay p.2.2.2
    else Curve.ofRaw (rawLine (p.2.2.2.sign*p.2.2.1.toReal))

theorem measurable_pieceFrom : Measurable pieceFrom := by
  have hkind : Measurable (fun p : PieceData => p.1) := measurable_fst
  have ha : Measurable (fun p : PieceData => p.2.1) := measurable_snd.fst
  have ht : Measurable (fun p : PieceData => p.2.2.1) := measurable_snd.snd.fst
  have hs : Measurable (fun p : PieceData => p.2.2.2) := measurable_snd.snd.snd
  have hseg : Measurable (fun p : PieceData => (p.2.1,p.2.2.1.toNNReal)) :=
    ha.prodMk (ENNReal.measurable_toNNReal.comp ht)
  have hline : Measurable (fun p : PieceData => p.2.2.2.sign*p.2.2.1.toReal) :=
    ((measurable_from_top : Measurable Side.sign).comp hs).mul
      (ENNReal.measurable_toReal.comp ht)
  have hE : MeasurableSet {p : PieceData | p.2.2.1=⊤} := ht (measurableSet_singleton ⊤)
  have hB : MeasurableSet {p : PieceData | p.1=true} := hkind (measurableSet_singleton true)
  have hRaw : Measurable (Curve.ofRaw : RawCurve→Curve) := CurveBorel.continuous_ofRaw.measurable
  have hP : Measurable (fun p : PieceData => Curve.ofRaw (PathMeasurable.raw p.2.1)) :=
    PathMeasurable.measurable_path'.comp ha
  have hSeg : Measurable (fun p : Stage × ℝ≥0 => N42_1StageCurve.segment p.1 p.2) :=
    N42_1StageCurve.measurable_segment
  have hS : Measurable (fun p : PieceData => N42_1StageCurve.segment p.2.1 p.2.2.1.toNNReal) :=
    hSeg.comp hseg
  have hR : Measurable (fun p : PieceData => alongRay p.2.2.2) :=
    (measurable_from_top : Measurable alongRay).comp hs
  have hL : Measurable (fun p : PieceData => Curve.ofRaw (rawLine (p.2.2.2.sign*p.2.2.1.toReal))) :=
    hRaw.comp (measurable_rawLine.comp hline)
  have hFlow : Measurable (fun p : PieceData => if p.2.2.1=⊤ then
      Curve.ofRaw (PathMeasurable.raw p.2.1) else N42_1StageCurve.segment p.2.1 p.2.2.1.toNNReal) :=
    Measurable.ite hE hP hS
  have hWalk : Measurable (fun p : PieceData => if p.2.2.1=⊤ then alongRay p.2.2.2
      else Curve.ofRaw (rawLine (p.2.2.2.sign*p.2.2.1.toReal))) :=
    Measurable.ite hE hR hL
  unfold pieceFrom
  exact Measurable.ite hB hFlow hWalk

theorem measurable_piece : Measurable piece := by
  change Measurable (pieceFrom ∘ pieceData)
  exact measurable_pieceFrom.comp measurable_pieceData

/-- Only finite durations change the active chart and current force word. -/
def nextWord (k : ℝ) (p : Input) : Word :=
  if duration p=⊤ then (previous p.1).2.1
  else if p.2.2.1.1 then N42_1WordReads.rewordC (stage p.2) (turn k p) (time p)
  else N42_1RootCode.root k (turn k p) (distance p)

/-- The prior word, turned word and retained stage suffice for the
new word calculation. -/
abbrev NextWordData := ℝ≥0∞ × Bool × Word × Word × Stage × ℝ

def nextWordData (k : ℝ) (p : Input) : NextWordData :=
  (duration p,p.2.2.1.1,(previous p.1).2.1,turn k p,stage p.2,distance p)

theorem measurable_nextWordData (k : ℝ) : Measurable (nextWordData k) :=
  measurable_duration.prodMk (measurable_snd.snd.fst.fst.prodMk
    (((measurable_previous.comp measurable_fst).snd.fst).prodMk
      ((measurable_turn k).prodMk ((measurable_stage.comp measurable_snd).prodMk measurable_distance))))

def wordFrom (k : ℝ) (p : NextWordData) : Word :=
  if p.1=⊤ then p.2.2.1
  else if p.2.1 then N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal
  else N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2

theorem measurable_wordFrom (k : ℝ) : Measurable (wordFrom k) := by
  have ht : Measurable (fun p : NextWordData => p.1) := measurable_fst
  have hkind : Measurable (fun p : NextWordData => p.2.1) := measurable_snd.fst
  have hw : Measurable (fun p : NextWordData => p.2.2.1) := measurable_snd.snd.fst
  have hturn : Measurable (fun p : NextWordData => p.2.2.2.1) := measurable_snd.snd.snd.fst
  have ha : Measurable (fun p : NextWordData => p.2.2.2.2.1) := measurable_snd.snd.snd.snd.fst
  have hd : Measurable (fun p : NextWordData => p.2.2.2.2.2) := measurable_snd.snd.snd.snd.snd
  have hread : Measurable (fun p : NextWordData => ((p.2.2.2.2.1,p.1.toNNReal),p.2.2.2.1)) :=
    (ha.prodMk (ENNReal.measurable_toNNReal.comp ht)).prodMk hturn
  have hroot : Measurable (fun p : NextWordData => (p.2.2.2.1,p.2.2.2.2.2)) := hturn.prodMk hd
  have hE : MeasurableSet {p : NextWordData | p.1=⊤} := ht (measurableSet_singleton ⊤)
  have hB : MeasurableSet {p : NextWordData | p.2.1=true} := hkind (measurableSet_singleton true)
  have hR : Measurable (fun p : (Stage × ℝ≥0) × Word => N42_1WordReads.rewordC p.1.1 p.2 p.1.2) :=
    N42_1WordReads.measurable_rewordC
  have hC : Measurable (fun p : NextWordData => N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal) :=
    hR.comp hread
  have hNew : Measurable (fun p : Word × ℝ => N42_1RootCode.root k p.1 p.2) :=
    N42_1RootCode.measurable_root k
  have hN : Measurable (fun p : NextWordData => N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2) :=
    hNew.comp hroot
  have hFinite : Measurable (fun p : NextWordData => if p.2.1 then
      N42_1WordReads.rewordC p.2.2.2.2.1 p.2.2.2.1 p.1.toNNReal else
      N42_1RootCode.root k p.2.2.2.1 p.2.2.2.2.2) := Measurable.ite hB hC hN
  unfold wordFrom
  exact Measurable.ite hE hw hFinite

theorem measurable_nextWord (k : ℝ) : Measurable (nextWord k) := by
  change Measurable (wordFrom k ∘ nextWordData k)
  exact (measurable_wordFrom k).comp (measurable_nextWordData k)

def nextChart (p : Input) : C(K,Sph) :=
  let F := (previous p.1).2.2
  if duration p = ⊤ then F else
    compCode (F,if p.2.2.1.1 then N42_1StageChartCode.chartCode (stage p.2) (time p)
      else translateCode (distance p))

theorem measurable_nextChart : Measurable nextChart := by
  have hF := (measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))).snd.snd
  apply Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) hF
  apply measurable_compCode.comp
  apply hF.prodMk
  apply Measurable.ite (measurable_snd.snd.fst.fst (measurableSet_singleton true))
  · exact N42_1StageChartCode.measurable_chartCode.comp ((measurable_stage.comp measurable_snd).prodMk measurable_time)
  · exact measurable_translateCode.comp measurable_distance

def append (p : Input) : LogCode :=
  N42_1ListCode.code (encodeEvent defaultEvent) (N42_1ListCode.decode p.1.1 ++ [p.2])

theorem measurable_append : Measurable append :=
  (N42_1ListCode.measurable_code _).comp (measurable_snoc.comp
    ((N42_1ListCode.measurable_decode.comp measurable_fst.fst).prodMk measurable_snd))

def update (k : ℝ) (p : Input) : RecordCode :=
  (append p,if p.2.2.2.2.2.2 then p.1.2.1+1 else p.1.2.1,p.2.1,
    N1_1J.joinC ((previous p.1).1,mapCurve (previous p.1).2.2 (piece p)),
    encodeWord (nextWord k p),decide (duration p=⊤),nextChart p)

theorem measurable_update (k : ℝ) : Measurable (update k) := by
  refine measurable_append.prodMk ?_
  refine (Measurable.ite (measurable_snd.snd.snd.snd.snd.snd (measurableSet_singleton true))
    (measurable_fst.snd.fst.add_const 1) measurable_fst.snd.fst).prodMk ?_
  refine measurable_snd.fst.prodMk ?_
  have h := measurable_previous.comp (measurable_fst : Measurable (Prod.fst : Input → RecordCode))
  refine (N1_1J.measurable_joinC.comp (h.fst.prodMk
    (measurable_mapCurve.comp (h.snd.snd.prodMk measurable_piece)))).prodMk ?_
  refine (measurable_encodeWord.comp (measurable_nextWord k)).prodMk ?_
  refine (show Measurable (fun p => decide (duration p=⊤)) from ?_).prodMk measurable_nextChart
  have he : (fun p : Input => decide (duration p=⊤)) = fun p => if duration p=⊤ then true else false := by
    funext p
    by_cases hp : duration p=⊤ <;> simp [hp]
  rw [he]
  exact Measurable.ite (measurable_duration (measurableSet_singleton ⊤)) measurable_const measurable_const

/-- The preceding log can be read from the new log, together with the
last newly disclosed event. -/
theorem decode_append (p : Input) : N42_1ListCode.decode (append p) = N42_1ListCode.decode p.1.1 ++ [p.2] :=
  N42_1ListCode.decode_code _ _

end IGBlueprint.Lib.N42_1RecordUpdate

#print axioms IGBlueprint.Lib.N42_1RecordUpdate.measurable_update
#print axioms IGBlueprint.Lib.N42_1RecordUpdate.decode_append



/-! The same retained driver chart and actual unshifted field are used
for the next launch. Infinite completion keeps the field unchanged. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FieldUpdate

open N42_1RecordUpdate InteractingSLE InteractingSLE.Exist.StagedLaw QuantumZipper

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- Active-field update is jointly Borel in the recorded stop and prior
field. The full completion has no further active component. -/
def field (k : ℝ) (p : Input × HField) : HField :=
  if duration p.1=⊤ then p.2
  else if p.1.2.2.1.1 then
    recField k (recOf (time p.1:ℝ≥0∞) (N42_1StageChartCode.driver (stage p.1.2))) p.2
  else InteractingSLE.Exist.flowField (distance p.1) 0 p.2

/-- The retained duration, event kind, stage, advance distance and
field determine the update independently of the earlier code. -/
abbrev FieldData := ℝ≥0∞ × Bool × Stage × ℝ × HField

def fieldData (p : Input × HField) : FieldData :=
  (duration p.1,p.1.2.2.1.1,stage p.1.2,distance p.1,p.2)

theorem measurable_fieldData : Measurable fieldData :=
  (measurable_duration.comp measurable_fst).prodMk (measurable_fst.snd.snd.fst.fst.prodMk
    ((measurable_stage.comp measurable_fst.snd).prodMk
      ((measurable_distance.comp measurable_fst).prodMk measurable_snd)))

def fieldFrom (k : ℝ) (p : FieldData) : HField :=
  if p.1=⊤ then p.2.2.2.2
  else if p.2.1 then
    recField k (recOf (p.1.toNNReal:ℝ≥0∞) (N42_1StageChartCode.driver p.2.2.1)) p.2.2.2.2
  else InteractingSLE.Exist.flowField p.2.2.2.1 0 p.2.2.2.2

theorem measurable_fieldFrom (k : ℝ) : Measurable (fieldFrom k) := by
  have ht : Measurable (fun p : FieldData => p.1) := measurable_fst
  have hkind : Measurable (fun p : FieldData => p.2.1) := measurable_snd.fst
  have ha : Measurable (fun p : FieldData => p.2.2.1) := measurable_snd.snd.fst
  have hh : Measurable (fun p : FieldData => p.2.2.2.2) := measurable_snd.snd.snd.snd
  have hd : Measurable (fun p : FieldData => (p.2.2.2.1,p.2.2.2.2)) := measurable_snd.snd.snd
  have hr : Measurable (fun p : FieldData => recOf (p.1.toNNReal:ℝ≥0∞)
      (N42_1StageChartCode.driver p.2.2.1)) :=
    InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint
      (N42_1StageChartCode.measurable_driver.comp ha)
      (fun p => InteractingSLE.Theorem14.StagedReg.isRegularDriver_regularize ⊤ _)
      (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_toNNReal.comp ht))
  unfold fieldFrom
  exact Measurable.ite (ht (measurableSet_singleton ⊤)) hh
    (Measurable.ite (hkind (measurableSet_singleton true))
      (measurable_recField_comp k hr hh) (measurable_flowField_uncurry.comp hd))

theorem measurable_field (k : ℝ) : Measurable (field k) := by
  change Measurable (fieldFrom k ∘ fieldData)
  exact (measurable_fieldFrom k).comp measurable_fieldData

/-- A closed chart code uses only the driver prefix, so the recorded
field is the same original field pulled back at the retained time. -/
theorem field_of_stopped {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0)
    (t : ℝ≥0) (k : ℝ) (h : HField) :
    recField k (recOf (t:ℝ≥0∞) (N42_1StageChartCode.driver (RootData.stopped a t))) h = a.active k h t := by
  let b := RootData.stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  rw [N42_1StageChartCode.driver_eq hWb h0b]
  let R := recOf (t:ℝ≥0∞) (b.W,⊤)
  have ht : rtime R = (t:ℝ) := by dsimp [R]; rw [rtime_recOf_coe]; simp
  have hp : EqOn b.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := by
    intro s hs
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have hh := Theorem14.GW2TipSystem.Gm.rdrv_recOfDriver (q₀ := t) hWb h0b s.toNNReal
    rw [min_eq_left hs',Theorem14.GW2TipSystem.Gm.recOfDriver_eq_recOf] at hh
    rw [Real.coe_toNNReal _ hs.1] at hh
    simpa [R,Drive.realDriver] using hh.symm
  have hEq : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) :=
    (N42_1StoppedRecord.realDriver_eqOn a t).symm.trans hp
  have hc := hW.comp continuous_real_toNNReal
  have hz : a.toDrive.realDriver 0=0 := by simpa [Drive.realDriver] using h0
  have hu : EqOn (a.unzip t) (fwdMapInv (rdrv R) (rtime R)) H := by
    intro z hz'
    rw [ht]
    exact LP.fwdMapInv_eq_of_eqOn_Icc hc (continuous_rdrv R) hz (rdrv_zero R) t.coe_nonneg hEq hz'
  have hlog (z : ℂ) : logDerivFwd a.toDrive.realDriver t z = logDerivFwd (rdrv R) (rtime R) z := by
    rw [ht]
    unfold logDerivFwd
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Ito.fwdMap_congr_of_eqOn_of_le hEq hs.2]
  have hfields : a.active k h t = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
      (fun z => chi k * (logDerivFwd (rdrv R) (rtime R) (fwdMapInv (rdrv R) (rtime R) z)).im) h := by
    unfold Stage.active
    apply N4_6FieldRead.pullAdd_congr_on h hu
    intro z hz'
    dsimp only
    rw [hu hz',hlog]
  rw [hfields]
  change recField k R h = pullAdd hWin (fwdMapInv (rdrv R) (rtime R))
    (fun z => chi k * N37_3.logTerm (rdrv R) (rtime R) z) h
  rw [N37_3.pullAdd_eq_chartTransport (continuous_rdrv R) (rdrv_zero R) (rtime_nonneg R)]
  unfold recField
  simp only [recChart_eq]
  rfl

end IGBlueprint.Lib.N42_1FieldUpdate

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.measurable_field

#print axioms IGBlueprint.Lib.N42_1FieldUpdate.field_of_stopped



/-! The next event is Borel in the previous disclosed record and the
actual unshifted active field. The stage is regularized on exceptional
samples and unchanged whenever all its coordinates are continuous. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1EventRead

open N42_1OutwardCode N42_1RecordUpdate

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev State := RecordCode × HField

/-- A measurable event has a measurable Boolean indicator. -/
theorem measurable_decision {A : Type} [MeasurableSpace A] {p : A → Prop} [DecidablePred p]
    (hp : MeasurableSet {a | p a}) : Measurable fun a => decide (p a) := by
  have he : (fun a => decide (p a)) = fun a => if p a then true else false := by
    funext a
    by_cases ha : p a <;> simp [ha]
  rw [he]
  exact Measurable.ite hp measurable_const measurable_const

def turnWord (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Word :=
  let δ := (i.θ-r.2.2.1)*chi k/lam k
  ⟨(0,-δ)::(previous r).2.1.left,(0,δ)::(previous r).2.1.right⟩

theorem measurable_turnWord (k : ℝ) (i : BoundaryTurn) : Measurable (turnWord k i) :=
  N42_1WordReads.measurable_add_zero_labels.comp
    ((((measurable_const.sub measurable_snd.snd.fst).mul_const (chi k)).div_const (lam k)).prodMk
      measurable_previous.snd.fst)

/-- On each ordered word this is the literal continuation decision. -/
def ready (w : Word) : Prop := -2 < w.cum .left 0 ∧ -2 < w.cum .right 0

theorem measurableSet_ready : MeasurableSet {w | ready w} :=
  (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .left).comp
    (measurable_const.prodMk measurable_id))).inter
    (measurableSet_lt measurable_const ((N42_1WordReads.measurable_cum .right).comp
      (measurable_const.prodMk measurable_id)))

theorem ready_eq {w : Word} (hw : w.ordered) : ready w ↔ w.ready := by
  unfold ready Word.ready
  rw [N15_1.threshold_iff_cum]
  simp [hw,not_le]

/-- Use the actual sampler, with a Borel all-sample continuous version. -/
def launch (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  N42_1StageCode.decode (N42_1StageCode.encode (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))

theorem measurable_launch (k : ℝ) (i : BoundaryTurn) : Measurable (launch k i) :=
  N42_1StageCode.measurable_decode.comp (N42_1StageCode.measurable_encode.comp
    (N42_1Sampler.sampler_sampleStage.1.comp (measurable_const.prodMk
      (((measurable_turnWord k i).comp measurable_fst).prodMk
        ((N25_2.measurable_add_fld _).comp measurable_snd)))))

theorem launch_cont (k : ℝ) (i : BoundaryTurn) (p : State) : N37_3Kl.AllCont (launch k i p) := by
  obtain ⟨hW,hV,hη⟩ := N42_1StageCode.continuous_decode (N42_1StageCode.encode
    (sampleStage (k,turnWord k i p.1,shift p.2 (i.θ*chi k))))
  exact ⟨⟨hW,hV⟩,hη⟩

def testTime (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ :=
  i.test (decodeLog p.1.1) (launch k i p)

theorem measurable_testTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (testTime k i) :=
  hi.1.comp ((measurable_decodeLog.comp measurable_fst.fst).prodMk (measurable_launch k i))

def cap (k : ℝ) (i : BoundaryTurn) (p : State) : ℝ≥0∞ := min (testTime k i p) (launch k i p).life

theorem measurable_cap (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (cap k i) :=
  (measurable_testTime k i hi).min (PathMeasurable.measurable_life.comp (measurable_launch k i))

def retained (k : ℝ) (i : BoundaryTurn) (p : State) : Stage :=
  if cap k i p=⊤ then launch k i p else RootData.stopped (launch k i p) (cap k i p).toNNReal

theorem measurable_retained (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (retained k i) :=
  Measurable.ite (measurable_cap k i hi (measurableSet_singleton ⊤)) (measurable_launch k i)
    (N37_3Kl.measurable_stopped_at (measurable_launch k i) (launch_cont k i)
      (ENNReal.measurable_toNNReal.comp (measurable_cap k i hi)))

def flowEvent (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  (i.θ,(true,N42_1StageCode.encode (retained k i p)),0,cap k i p,
    decide ((launch k i p).life ≤ testTime k i p),decide (testTime k i p ≤ (launch k i p).life))

theorem measurable_flowEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (flowEvent k i) := by
  have hl := PathMeasurable.measurable_life.comp (measurable_launch k i)
  have ht := measurable_testTime k i hi
  exact measurable_const.prodMk ((measurable_const.prodMk (N42_1StageCode.measurable_encode.comp
    (measurable_retained k i hi))).prodMk (measurable_const.prodMk ((measurable_cap k i hi).prodMk
    ((measurable_decision (measurableSet_le hl ht)).prodMk (measurable_decision (measurableSet_le ht hl))))))

/-- The literal inactive side is selected from the disclosed cumulatives. -/
def forward (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : Side := Outward.forward (turnWord k i r) i.atTie

theorem measurable_forward (k : ℝ) (i : BoundaryTurn) : Measurable (forward k i) := by
  unfold forward Outward.forward
  exact Measurable.ite (measurableSet_le ((N42_1WordReads.measurable_cum i.atTie).comp
    (measurable_const.prodMk (measurable_turnWord k i))) measurable_const) measurable_const measurable_const

def length (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ :=
  Outward.lengthToVertex (turnWord k i r) (forward k i r)

theorem measurable_length (k : ℝ) (i : BoundaryTurn) : Measurable (length k i) := by
  have he : length k i = fun r => if forward k i r=.left then Outward.lengthToVertex (turnWord k i r) .left
      else Outward.lengthToVertex (turnWord k i r) .right := by
    funext r
    cases hs : forward k i r <;> simp [length,hs]
  rw [he]
  exact Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial))
    ((N42_1WordReads.measurable_forward_distance .left).comp (measurable_turnWord k i))
    ((N42_1WordReads.measurable_forward_distance .right).comp (measurable_turnWord k i))

def walkTime (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : ℝ≥0∞ := i.walk (decodeLog r.1) (forward k i r)

theorem measurable_walkTime (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkTime k i) :=
  hi.2.1.comp ((measurable_decodeLog.comp measurable_fst).prodMk (measurable_forward k i))

def walkEvent (k : ℝ) (i : BoundaryTurn) (r : RecordCode) : EventCode :=
  (i.θ,(false,N42_1StageCode.encode default),if forward k i r=.left then 1 else 2,
    min (walkTime k i r) (length k i r),decide (length k i r ≤ walkTime k i r),
    decide (walkTime k i r ≤ length k i r))

theorem measurable_walkEvent (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (walkEvent k i) := by
  have hl := measurable_length k i
  have ht := measurable_walkTime k i hi
  exact measurable_const.prodMk (measurable_const.prodMk
    ((Measurable.ite ((measurable_forward k i) (show MeasurableSet ({Side.left} : Set Side) from trivial)) measurable_const measurable_const).prodMk
      ((ht.min hl).prodMk ((measurable_decision (measurableSet_le hl ht)).prodMk
        (measurable_decision (measurableSet_le ht hl))))))

def event (k : ℝ) (i : BoundaryTurn) (p : State) : EventCode :=
  if ready (turnWord k i p.1) then flowEvent k i p else walkEvent k i p.1

theorem measurable_event (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (event k i) :=
  Measurable.ite (((measurable_turnWord k i).comp measurable_fst) measurableSet_ready)
    (measurable_flowEvent k i hi) ((measurable_walkEvent k i hi).comp measurable_fst)

end IGBlueprint.Lib.N42_1EventRead

#print axioms IGBlueprint.Lib.N42_1EventRead.measurable_event
#print axioms IGBlueprint.Lib.N42_1EventRead.ready_eq



/-! Exact agreement of the Borel code with the literal outward record,
including the masked chart and the whole directed path. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1RecordAgreement

open N42_1RecordUpdate N42_1OutwardCode N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- The code keeps the actual history and the continuous closed chart. -/
def Matches (r : RecordCode) (c : Outward) : Prop :=
  r.1=encodeLog c.log ∧ r.2.1=c.index ∧ r.2.2.1=c.state.last ∧
    r.2.2.2.1=c.state.past ∧ r.2.2.2.2.1=encodeWord c.state.w ∧
    r.2.2.2.2.2.1=c.state.done ∧ ∀ z : K, r.2.2.2.2.2.2 z = c.state.chart z

/-- On a literal continuous history this code decodes the entire
observable frozen record, including the masked chart. -/
theorem info_eq {r : RecordCode} {c : Outward} (h : Matches r c)
    (hc : ∀ e ∈ c.log, continuousEvent e) : decodeInfo r = c.info := by
  obtain ⟨hl,hi,ht,hp,hw,hd,hF⟩ := h
  unfold decodeInfo Outward.info Cursor.record
  rw [hl,decode_encodeLog _ hc,hi,ht,hp,hw,decode_encodeWord,hd]
  congr 1
  funext z
  by_cases hz : z ∈ closure half
  · rw [eval,dif_pos hz,if_pos hz]
    exact hF ⟨z,hz⟩
  · simp [eval,hz]

/-- The prior chart evaluated on its domain has its original values. -/
theorem map_piece_eq {r : RecordCode} {c : Outward} (h : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) {q : Curve} (hq : q.trace ⊆ closure half) :
    mapCurve (previous r).2.2 q = q.map c.state.chart :=
  mapCurve_eq hc h.2.2.2.2.2.2 hq

/-- If the literal new path is obtained by a matching directed join,
the code's path coordinate is exactly that join. -/
theorem joined_eq {r : RecordCode} {c : Outward} (hr : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) {e : EventCode} {q : Curve}
    (he : piece (r,e)=q) (hq : q.trace ⊆ closure half)
    (hjoin : c.state.past.finish = (q.map c.state.chart).start) :
    (update 0 (r,e)).2.2.2.1 = c.state.past.join (q.map c.state.chart) := by
  change N1_1J.joinC ((previous r).1,mapCurve (previous r).2.2 (piece (r,e))) = _
  rw [he,map_piece_eq hr hc hq,show (previous r).1=c.state.past from hr.2.2.2.1,
    N1_1J.joinC_eq_join hjoin]

/-- Appending the already observed new event retains exactly the full log. -/
theorem appended_eq {r : RecordCode} {c : Outward} (hr : Matches r c) (e : WordEvent) :
    append (r,encodeEvent e)=encodeLog (c.log ++ [e]) := by
  unfold append encodeLog
  rw [hr.1]
  unfold encodeLog
  rw [N42_1ListCode.decode_code,List.map_append,List.map_cons,List.map_nil]

/-- An actual literal push satisfies the same record update as the Borel
transition whenever the finite/infinite piece, word, and chart have the
literal geometric readings. -/
theorem matches_push {r : RecordCode} {c : Outward} (hr : Matches r c) (k : ℝ)
    (d : SwitchState) (i : BoundaryTurn) (a : Option Stage) (side : Option Side) (τ L : ℝ≥0∞)
    (hc : ContinuousOn c.state.chart (closure half))
    (q : Curve) (hq : q.trace ⊆ closure half) (hj : c.state.past.finish = (q.map c.state.chart).start)
    (hd : d.past = c.state.past.join (q.map c.state.chart))
    (hθ : d.last=i.θ)
    (he : let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
      piece (r,encodeEvent e) = q ∧ nextWord k (r,encodeEvent e)=d.w ∧
        ∀ z : K, nextChart (r,encodeEvent e) z = d.chart z) :
    let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
    Matches (update k (r,encodeEvent e)) (c.push d i a side τ L) := by
  let e : WordEvent := ⟨i.θ,a,side,min τ L,decide (L≤τ),decide (τ≤L)⟩
  obtain ⟨he,hw,hF⟩ := he
  refine ⟨appended_eq hr e,?_,?_,?_,?_,?_,hF⟩
  · change (if e.used then r.2.1+1 else r.2.1) = if τ≤L then c.index+1 else c.index
    rw [hr.2.1]
    simp [e]
  · exact hθ.symm
  · change (update 0 (r,encodeEvent e)).2.2.2.1 = d.past
    rw [joined_eq hr hc he hq hj,hd]
  · exact congrArg encodeWord hw
  · rfl

end IGBlueprint.Lib.N42_1RecordAgreement

#print axioms IGBlueprint.Lib.N42_1RecordAgreement.info_eq
#print axioms IGBlueprint.Lib.N42_1RecordAgreement.matches_push



/-! A Borel finite outward iteration. Its state carries the entire
record and the same actual unshifted field for the next launch. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 2000000
noncomputable section

open Set MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Iteration

open N42_1OutwardCode N42_1RecordUpdate N42_1EventRead N42_1RecordOperations N42_1RecordAgreement
open N42_1ChartRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- Initial record is deterministic, including the initial closed chart. -/
def initialRecord (k : ℝ) (b : Steps) : RecordCode :=
  (encodeLog [],0,0,Curve.const (realPt 0),encodeWord (b.word k 0 0),false,translateCode 0)

def initial (k : ℝ) (b : Steps) (h : HField) : State := (initialRecord k b,h)

theorem measurable_initial (k : ℝ) (b : Steps) : Measurable (initial k b) :=
  measurable_const.prodMk measurable_id

theorem initial_matches (k : ℝ) (b : Steps) (h : HField) : Matches (initialRecord k b) (Outward.initial k b h) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun z=>?_⟩
  rfl

/-- The literal stopping condition is determined by the disclosed code. -/
def ended (u : BoundaryPlan) (r : RecordCode) : Prop := r.2.2.2.2.2.1=true ∨ u.length≤r.2.1

theorem measurableSet_ended (u : BoundaryPlan) : MeasurableSet {r | ended u r} :=
  (measurable_snd.snd.snd.snd.snd.fst (measurableSet_singleton true)).union
    (measurableSet_le measurable_const measurable_snd.fst)

theorem ended_iff {u : BoundaryPlan} {r : RecordCode} {c : Outward} (hr : Matches r c) :
    ended u r ↔ c.ended u := by
  unfold ended Outward.ended
  rw [hr.2.1,hr.2.2.2.2.2.1]

/-- Apply one observed instruction to the prior code and field. -/
def execute (k : ℝ) (i : BoundaryTurn) (p : State) : State :=
  let e := event k i p
  (update k (p.1,e),N42_1FieldUpdate.field k ((p.1,e),p.2))

theorem measurable_execute (k : ℝ) (i : BoundaryTurn) (hi : i.valid) : Measurable (execute k i) := by
  have h := measurable_fst.prodMk (measurable_event k i hi)
  exact ((measurable_update k).comp h).prodMk ((N42_1FieldUpdate.measurable_field k).comp (h.prodMk measurable_snd))

/-- The instruction indexed by a disclosed finite count is Borel. -/
def atIndex (k : ℝ) (u : BoundaryPlan) (p : State) (n : ℕ) : State :=
  match u[n]? with
  | none => p
  | some i => execute k i p

theorem measurable_atIndex (k : ℝ) (u : BoundaryPlan) (hu : u.valid) :
    Measurable fun p : State × ℕ => atIndex k u p.1 p.2 := by
  apply measurable_from_prod_countable_left
  intro n
  unfold atIndex
  cases h : u[n]? with
  | none => exact measurable_id
  | some i => exact measurable_execute k i (hu.2.1 i (List.mem_of_getElem? h))

/-- After the last instruction or infinite completion the record stays fixed. -/
def step (k : ℝ) (u : BoundaryPlan) (p : State) : State :=
  if ended u p.1 then p else atIndex k u p p.1.2.1

theorem measurable_step (k : ℝ) (u : BoundaryPlan) (hu : u.valid) : Measurable (step k u) :=
  Measurable.ite (measurable_fst (measurableSet_ended u)) measurable_id
    ((measurable_atIndex k u hu).comp (measurable_id.prodMk measurable_fst.snd.fst))

def atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) (n : ℕ) : State :=
  (step k u)^[n] (initial k b h)

theorem measurable_atStage (k : ℝ) (b : Steps) (u : BoundaryPlan) (hu : u.valid) (n : ℕ) :
    Measurable fun h => atStage k b u h n :=
  ((measurable_step k u hu).iterate n).comp (measurable_initial k b)

end IGBlueprint.Lib.N42_1Iteration

#print axioms IGBlueprint.Lib.N42_1Iteration.measurable_atStage
#print axioms IGBlueprint.Lib.N42_1Iteration.initial_matches



/-! The earlier Borel record can be recovered from the newly accumulated
record by replaying the original finite list of disclosed events. This
provides the inverse observation for each genuine new instruction. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1RecordReplay

open N42_1OutwardCode N42_1RecordUpdate N42_1Iteration N42_1RecordOperations N42_1ChartRead N42_1EventRead
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev EL := List EventCode

def replayN (k : ℝ) (b : Steps) : ℕ → EL→RecordCode
  | 0,_ => initialRecord k b
  | n+1,l => update k (replayN k b n l,l.getD n (encodeEvent defaultEvent))

theorem measurable_replayN (k : ℝ) (b : Steps) (n : ℕ) : Measurable (replayN k b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_update k).comp (ih.prodMk (N42_1ListCode.measurable_getD (encodeEvent defaultEvent) n))

theorem replayN_eq (k : ℝ) (b : Steps) (l : EL) {n : ℕ} (hn : n≤l.length) :
    replayN k b n l = (l.take n).foldl (fun r e=>update k (r,e)) (initialRecord k b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n<l.length := hn
    rw [replayN,ih hlt.le,List.take_add_one,List.foldl_append]
    simp [List.getD_eq_getElem?_getD,hlt]

/-- Borel evaluation of the literal finite record fold. -/
def replayList (k : ℝ) (b : Steps) (l : EL) : RecordCode :=
  l.foldl (fun r e=>update k (r,e)) (initialRecord k b)

theorem measurable_replayList (k : ℝ) (b : Steps) : Measurable (replayList k b) := by
  have he : replayList k b = fun l=>replayN k b l.length l := by
    funext l
    rw [replayN_eq k b l le_rfl,List.take_length]
    rfl
  rw [he]
  exact (measurable_from_prod_countable_left (measurable_replayN k b)).comp
    (measurable_id.prodMk N42_1ListCode.measurable_length)

/-- Every actual coded finite state is exactly the replay of its log. -/
theorem step_replay {k : ℝ} {b : Steps} {u : BoundaryPlan} {p : State}
    (hp : p.1=replayList k b (N42_1ListCode.decode p.1.1)) :
    (step k u p).1=replayList k b (N42_1ListCode.decode (step k u p).1.1) := by
  unfold step
  split_ifs
  · exact hp
  · unfold atIndex
    split
    · exact hp
    · rename_i i hi
      unfold execute
      dsimp only
      change update k (p.1,event k i p)=replayList k b (N42_1ListCode.decode (append (p.1,event k i p)))
      rw [decode_append,replayList,List.foldl_append,←replayList,←hp]
      rfl

theorem atStage_replay (k : ℝ) (b : Steps) (u : BoundaryPlan) (g : HField) (n : ℕ) :
    (atStage k b u g n).1=replayList k b (N42_1ListCode.decode (atStage k b u g n).1.1) := by
  induction n with
  | zero =>
    change initialRecord k b=replayList k b (N42_1ListCode.decode (encodeLog []))
    simp [replayList,encodeLog,N42_1ListCode.decode_code]
  | succ n ih =>
    unfold atStage at *
    rw [Function.iterate_succ_apply']
    exact step_replay ih

/-- Reading the last event and the entire preceding finite record is
Borel, including a total default on empty logs. -/
theorem measurable_dropLast : Measurable (List.dropLast : EL→EL) := by
  apply measurable_comap_iff.2
  refine measurable_pi_iff.2 fun i=>?_
  simp only [Function.comp_apply,List.getElem?_dropLast]
  have hlen : Measurable (fun l : EL=>l.length-1) :=
    (measurable_from_nat : Measurable fun n : ℕ=>n-1).comp N42_1ListCode.measurable_length
  exact Measurable.ite (measurableSet_lt measurable_const hlen) (N42_1ListCode.measurable_get i) measurable_const

def lastEvent (l : EL) : EventCode := l.getLast?.getD (encodeEvent defaultEvent)

theorem measurable_lastEvent : Measurable lastEvent := by
  have hlen : Measurable (fun l : EL=>l.length-1) :=
    (measurable_from_nat : Measurable fun n : ℕ=>n-1).comp N42_1ListCode.measurable_length
  have he : lastEvent=fun l=>l.getD (l.length-1) (encodeEvent defaultEvent) := by
    funext l
    rw [lastEvent,List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD]
  rw [he]
  exact (measurable_from_prod_countable_left (N42_1ListCode.measurable_getD (encodeEvent defaultEvent))).comp
    (measurable_id.prodMk hlen)

def priorAndEvent (k : ℝ) (b : Steps) (r : RecordCode) : Input :=
  let l := N42_1ListCode.decode r.1
  (replayList k b l.dropLast,lastEvent l)

theorem measurable_priorAndEvent (k : ℝ) (b : Steps) : Measurable (priorAndEvent k b) :=
  ((measurable_replayList k b).comp (measurable_dropLast.comp (N42_1ListCode.measurable_decode.comp measurable_fst))).prodMk
    (measurable_lastEvent.comp (N42_1ListCode.measurable_decode.comp measurable_fst))

/-- The inverse observation recovers both the whole prior record and
the exact new event from a genuine appended record. -/
theorem priorAndEvent_update {k : ℝ} {b : Steps} {r : RecordCode} {e : EventCode}
    (hr : r=replayList k b (N42_1ListCode.decode r.1)) :
    priorAndEvent k b (update k (r,e))=(r,e) := by
  unfold priorAndEvent
  change (replayList k b (N42_1ListCode.decode (append (r,e))).dropLast,
    lastEvent (N42_1ListCode.decode (append (r,e))))=(r,e)
  rw [decode_append,List.dropLast_concat,←hr]
  simp [lastEvent]

end IGBlueprint.Lib.N42_1RecordReplay

#print axioms IGBlueprint.Lib.N42_1RecordReplay.measurable_replayList
#print axioms IGBlueprint.Lib.N42_1RecordReplay.atStage_replay
#print axioms IGBlueprint.Lib.N42_1RecordReplay.priorAndEvent_update



/-! The closed chart, record code and literal outward information are
mutually Borel readings on the actual continuous history. This permits
conditional laws under the standard Borel code to be stated with exactly
the frozen information sigma field. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N42_1InfoCode

open N42_1OutwardCode N42_1ChartRead N42_1RecordAgreement
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Info := WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)

/-- The continuous restriction to the disclosed closed half-plane can
be recovered even from a total arbitrary pointwise sphere map. -/
theorem exists_maskedChart : ∃ F : SphereMap → C(K,Sph),Measurable F ∧
    ∀ f : SphereMap,ContinuousOn f (closure half) → ∀ z : K,F f z=f z := by
  obtain ⟨F,hF,he⟩ := N4_6ChartCode.exists_continuous_code
    (F:=fun (f : SphereMap) (z : K)=>f z) (fun z=>measurable_pi_apply (z:Sph))
  exact ⟨F,hF,fun f hf z=>he f (continuousOn_iff_continuous_restrict.1 hf) z⟩

def maskedChart : SphereMap → C(K,Sph) := Classical.choose exists_maskedChart

theorem measurable_maskedChart : Measurable maskedChart := (Classical.choose_spec exists_maskedChart).1

/-- The inverse Borel reading of the original outward information. -/
def encodeInfo (a : Info) : RecordCode :=
  (encodeLog a.1,a.2.1,a.2.2.1,a.2.2.2.1,encodeWord a.2.2.2.2.1,a.2.2.2.2.2.1,
    maskedChart a.2.2.2.2.2.2)

theorem measurable_encodeInfo : Measurable encodeInfo :=
  (measurable_encodeLog.comp measurable_fst).prodMk (measurable_snd.fst.prodMk
    (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.fst.prodMk
      ((measurable_encodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk
        (measurable_snd.snd.snd.snd.snd.fst.prodMk
          (measurable_maskedChart.comp measurable_snd.snd.snd.snd.snd.snd))))))

/-- On the actual cursor, this Borel reader reproduces the exact code. -/
theorem encodeInfo_eq {r : RecordCode} {c : Outward} (hr : Matches r c)
    (hc : ContinuousOn c.state.chart (closure half)) : encodeInfo c.info = r := by
  obtain ⟨hlog,hi,hθ,hp,hw,hd,hF⟩ := hr
  let f : SphereMap := fun z=>if z∈closure half then c.state.chart z else pole
  have hf : ContinuousOn f (closure half) := hc.congr fun z hz=>by simp [f,hz]
  have he : maskedChart f = r.2.2.2.2.2.2 := by
    ext z
    rw [(Classical.choose_spec exists_maskedChart).2 f hf z,hF z]
    simp [f,z.2]
  change (encodeLog c.log,c.index,c.state.last,c.state.past,encodeWord c.state.w,c.state.done,maskedChart f)=r
  rw [he,←hlog,←hi,←hθ,←hp,←hw,←hd]

/-- A measurable transformation of a record only reduces the completed
observation sigma field, without requiring a measurable literal record. -/
theorem readSigma_comp_le {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) (F : Ω→X) {g : X→Y} (hg : Measurable g) :
    readSigma P (g∘F) ≤ readSigma P F := by
  apply MeasurableSpace.generateFrom_le
  rintro S ⟨hS,B,hB,hSB⟩
  obtain ⟨T,hT,rfl⟩ := hB
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨hS,F ⁻¹' (g ⁻¹' T),⟨g ⁻¹' T,hg hT,rfl⟩,hSB⟩

/-- The actual full information and its Borel code induce precisely the
same completed observation at every almost-sure continuous stage. -/
theorem readSigma_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {R : Ω→RecordCode} {c : Ω→Outward}
    (hm : ∀ᵐ ω ∂P,Matches (R ω) (c ω) ∧ ContinuousOn (c ω).state.chart (closure half) ∧
      ∀ e∈(c ω).log,continuousEvent e) :
    readSigma P R = readSigma P (Outward.info∘c) := by
  have h1 : decodeInfo∘R=ᵐ[P] Outward.info∘c := hm.mono fun ω h=>info_eq h.1 h.2.2
  have h2 : encodeInfo∘(Outward.info∘c)=ᵐ[P] R := hm.mono fun ω h=>encodeInfo_eq h.1 h.2.1
  apply le_antisymm
  · rw [←N21_1Pair.disk_readSigma_congr h2]
    exact readSigma_comp_le P _ measurable_encodeInfo
  · rw [←N21_1Pair.disk_readSigma_congr h1]
    exact readSigma_comp_le P _ measurable_decodeInfo

/-- The safe/unsafe option observation transports through the exact
literal-information reader, retaining the same unsafe outcome. -/
theorem recover_safe_info {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {x : Ω→X} {R : Ω→RecordCode} {c : Ω→Outward} {S : Ω→Prop}
    (h : Recovers P x (fun ω=>if S ω then some (R ω) else none))
    (hm : ∀ᵐ ω ∂P,Matches (R ω) (c ω) ∧ ∀ e∈(c ω).log,continuousEvent e) :
    Recovers P x (fun ω=>if S ω then some ((c ω).info) else none) := by
  let F : Option RecordCode → Option Info := Option.map decodeInfo
  have hF : Measurable F := by
    let r0 : RecordCode := (encodeLog [],0,0,Curve.const pole,encodeWord ⟨[],[]⟩,false,ContinuousMap.const K pole)
    have he : F = fun o=>if o.isSome then some (decodeInfo (o.getD r0)) else none := by
      funext o
      cases o <;> rfl
    rw [he]
    exact Measurable.ite (measurable_isSome (measurableSet_singleton true))
      (N21_3.measurable_some_comp (measurable_decodeInfo.comp (N21_1Pair.measurable_option_getD r0))) measurable_const
  obtain ⟨hx,f,hf,he⟩ := h
  refine ⟨hx,F∘f,hF.comp hf,?_⟩
  filter_upwards [he,hm] with ω hEq hM
  change F (f (x ω)) = _
  rw [hEq]
  by_cases hs : S ω <;> simp [F,hs,info_eq hM.1 hM.2]

end IGBlueprint.Lib.N42_1InfoCode

#print axioms IGBlueprint.Lib.N42_1InfoCode.encodeInfo_eq
#print axioms IGBlueprint.Lib.N42_1InfoCode.readSigma_eq
#print axioms IGBlueprint.Lib.N42_1InfoCode.recover_safe_info



/-! A full conditional Gaussian law under a Borel outward code gives the
literal frozen cut law, including its safe-event observation. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N42_1CutLawOfCode

open N42_1OutwardCode N42_1ChartRead N42_1RecordAgreement N42_1InfoCode
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

/-- A mutually readable observation on the actual probability space can
replace the conditioning data, with its actual kernel on that support. -/
theorem given_read_ae {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {F : Ω→X} {G : Ω→Z}
    {K : X→Measure Z} (h : Given P F G K) {r : X→Y} {s : Y→X}
    (hr : Measurable r) (hs : Measurable s) (he : s∘(r∘F)=ᵐ[P] F) :
    Given P (r∘F) G (K∘s) := by
  have hm : AEMeasurable (r∘F) P := hr.comp_aemeasurable h.1
  have hmap : (P.map (r∘F)).map s=P.map F := by
    rw [AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hm]
    exact Measure.map_congr he
  refine ⟨hm,h.2.1,?_,?_,fun A B hA hB=>?_⟩
  · have hk := h.2.2.1
    rw [←hmap] at hk
    exact hk.comp_aemeasurable hs.aemeasurable
  · have hp := h.2.2.2.1
    rw [←hmap] at hp
    exact ae_of_ae_map hs.aemeasurable hp
  · have hAB := h.2.2.2.2 (r ⁻¹' A) B (hr hA) hB
    change P {ω | (r∘F) ω∈A ∧ G ω∈B} = _ at hAB
    rw [hAB]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with ω hω
    change K (F ω) B=K (s (r (F ω))) B
    rw [show s (r (F ω))=F ω from hω]

/-- The retained code, physical chart and literal cursor all describe the
same event and field at the cut. -/
theorem cutLaw_of_code (k : ℝ) {b : Steps} (hb : b.valid) [IsProbabilityMeasure b.law]
    {f : HField→Outward} {R : HField→RecordCode} (hRm : Measurable R)
    (hMatch : ∀ᵐ g ∂b.law,Matches (R g) (f g) ∧ ContinuousOn (f g).state.chart (closure half) ∧
      ∀ e∈(f g).log,continuousEvent e)
    (hGiven : Given (b.law.restrict {g | (R g).2.2.2.2.2.1=false}) R
      (fun g=>shift (f g).state.h ((f g).state.last*chi k))
      (fun r=>(decodeWord r.2.2.2.2.1).field k))
    {M : HField→HField}
    (hG : GreenGiven b.law (readSigma b.law R) id M (fun g=>H \ (R g).2.2.2.1.finiteTrace))
    (hH : ∀ᵐ g ∂b.law,HarmonicDist (M g) (H \ (R g).2.2.2.1.finiteTrace)) :
    Outward.cutLaw k b f := by
  let P := b.law
  let Z := Outward.info∘f
  let A (g : HField) := H \ (R g).2.2.2.1.finiteTrace
  let E : Set HField := {g | (R g).2.2.2.2.2.1=false}
  have hZ : decodeInfo∘R=ᵐ[P] Z := hMatch.mono fun g hg=>info_eq hg.1 hg.2.2
  have hA : A=ᵐ[P] (fun g=>H \ (f g).state.past.finiteTrace) := hMatch.mono fun g hg=>by rw [A,hg.1.2.2.2.1]
  have hE : E=ᵐ[P] {g | (f g).state.done=false} := hMatch.mono fun g hg=>by simp only [E,mem_setOf_eq,hg.1.2.2.2.2.2.1]
  have hQ := Measure.restrict_congr_set hE
  have hσ := readSigma_eq hMatch
  refine ⟨⟨measurable_id.aemeasurable,decodeInfo∘R,measurable_decodeInfo.comp hRm,hZ⟩,?_,⟨M,?_,?_⟩,?_⟩
  · let Q := P.restrict E
    let read (r : RecordCode) : Info × Word × ℝ := (decodeInfo r,decodeWord r.2.2.2.2.1,r.2.2.1)
    let back (y : Info × Word × ℝ) : RecordCode := encodeInfo y.1
    let Y (g : HField) := (Z g,(f g).state.w,(f g).state.last)
    have hread : Measurable read := measurable_decodeInfo.prodMk
      ((measurable_decodeWord.comp measurable_snd.snd.snd.snd.fst).prodMk measurable_snd.snd.fst)
    have hback : Measurable back := measurable_encodeInfo.comp measurable_fst
    have hy : read∘R=ᵐ[Q] Y := ae_restrict_of_ae (hMatch.mono fun g hg=>by
      change (decodeInfo (R g),decodeWord (R g).2.2.2.2.1,(R g).2.2.1)=_
      rw [info_eq hg.1 hg.2.2,hg.1.2.2.2.2.1,decode_encodeWord,hg.1.2.2.1])
    have hback' : back∘(read∘R)=ᵐ[Q] R := ae_restrict_of_ae (hMatch.mono fun g hg=>by
      change encodeInfo (decodeInfo (R g))=R g
      rw [info_eq hg.1 hg.2.2,encodeInfo_eq hg.1 hg.2.1])
    have hRead := RMk.given_congr (given_read_ae hGiven hread hback hback') hy (EventuallyEq.rfl)
    have hW : ∀ᵐ y ∂Q.map Y, decodeWord (back y).2.2.2.2.1=y.2.1 := by
      have hm : MeasurableSet {y : Info × Word × ℝ | decodeWord (back y).2.2.2.2.1=y.2.1} := by
        have he : {y : Info × Word × ℝ | decodeWord (back y).2.2.2.2.1=y.2.1} =
            {y : Info × Word × ℝ | encodeWord (decodeWord (back y).2.2.2.2.1)=encodeWord y.2.1} := by
          ext y
          constructor
          · exact fun h=>congrArg encodeWord h
          · intro h
            simpa only [decode_encodeWord] using congrArg decodeWord h
        rw [he]
        exact measurableSet_eq_fun (measurable_encodeWord.comp (measurable_decodeWord.comp hback.snd.snd.snd.snd.fst))
          (measurable_encodeWord.comp measurable_snd.fst)
      exact (ae_map_iff hRead.1 hm).2 (ae_restrict_of_ae (hMatch.mono fun g hg=>by
        change decodeWord (encodeInfo (f g).info).2.2.2.2.1=(f g).state.w
        rw [encodeInfo_eq hg.1 hg.2.1,hg.1.2.2.2.2.1,decode_encodeWord]))
    have hRead' := N20_0.given_kernel_congr hRead (hW.mono fun y hy=>congrArg (fun w : Word=>w.field k) hy)
    rw [←hQ]
    exact hRead'
  · rw [←hσ]
    exact ⟨hG.1,hG.2.1,fun φ=>(hG.2.2 φ).trans (hA.mono fun g hg=>by rw [hg])⟩
  · filter_upwards [hH,hA] with g hg ha
    simpa only [←ha] using hg
  · intro n v hv
    letI : StandardBorelSpace RecordCode := standardBorelSpace_record
    have hrec := N42_1CutProjection.recovers_of_greenGiven hb hRm
      (measurable_snd.snd.snd.fst : Measurable fun r : RecordCode=>r.2.2.2.1) hG hH v hv
    have hrec' := recover_safe_info hrec (hMatch.mono fun g hg=>⟨hg.1,hg.2.2⟩)
    obtain ⟨hm,g,hg,he⟩ := hrec'
    refine ⟨hm,g,hg,?_⟩
    filter_upwards [he,hA] with x hx ha
    exact hx.trans (by rw [←ha];rfl)

end IGBlueprint.Lib.N42_1CutLawOfCode

#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.given_read_ae
#print axioms IGBlueprint.Lib.N42_1CutLawOfCode.cutLaw_of_code
