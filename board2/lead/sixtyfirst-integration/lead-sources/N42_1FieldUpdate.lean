import IGBlueprint.Lib.N42_1RecordUpdate
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N42_1StoppedRecord
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6PullCongr
import InteractingSLE.Spec.Exist.StagedLawStep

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
