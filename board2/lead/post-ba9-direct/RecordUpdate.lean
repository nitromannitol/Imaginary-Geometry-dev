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
