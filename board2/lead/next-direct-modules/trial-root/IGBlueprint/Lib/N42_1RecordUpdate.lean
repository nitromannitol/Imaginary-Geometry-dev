import IGBlueprint.Lib.N42_1OutwardCode
import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N14_1Between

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

set_option maxHeartbeats 12000000 in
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

set_option maxHeartbeats 12000000 in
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
