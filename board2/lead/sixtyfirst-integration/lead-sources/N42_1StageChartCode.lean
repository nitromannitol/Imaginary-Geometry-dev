import IGBlueprint.Lib.N42_1ChartRead
import IGBlueprint.Lib.N42_1ClosedChart
import IGBlueprint.Lib.N42_1Origin
import InteractingSLE.Spec.Supplement.GW2GmBack
import InteractingSLE.Spec.Supplement.GW2ScheduleCanon
import InteractingSLE.Spec.Supplement.StagedRegularize

/-! A Borel code of the actual finite-stage inverse chart. The reader
uses only the closed driver prefix (on every actual regular sample). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StageChartCode

open InteractingSLE.Exist.StagedLaw InteractingSLE InteractingSLE.Theorem14.StagedReg
open InteractingSLE.Theorem14.GW2TipSystem QuantumZipper
open N42_1ChartRead

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Normalize a driver's representative on every stage code. For a
continuous driver starting at zero this leaves every value intact. -/
def driver (a : Stage) : (ℝ≥0 → ℝ) × ℝ≥0∞ :=
  regularize ⊤ (a.W,⊤)

theorem measurable_driver : Measurable driver :=
  (measurable_regularize ⊤).comp
    ((measurable_pi_iff.2 N4_1Stage.measurable_W_at).prodMk measurable_const)

theorem driver_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) : driver a = (a.W,⊤) := by
  apply Prod.ext
  · funext t
    exact regularize_eq_of_le (t := ⊤) hW0 hW.continuousOn (by simp)
  · exact regularize_snd _ _

/-- A jointly Borel read of the chart at a finite observed time. -/
def chartCode (a : Stage) (t : ℝ≥0) : C(K,Sph) :=
  recordCode (recOf (t:ℝ≥0∞) (driver a))

theorem measurable_chartCode : Measurable fun p : Stage × ℝ≥0 => chartCode p.1 p.2 :=
  measurable_recordCode.comp
    (InteractingSLE.Theorem14.GW2Schedule.measurable_recOf_joint (measurable_driver.comp measurable_fst)
      (fun p => isRegularDriver_regularize ⊤ _) (measurable_coe_nnreal_ennreal.comp measurable_snd))

/-- Every continuous driver with zero initial value has the same actual
inverse Loewner chart at a finite time as its record. The equality
includes the terminal point whenever the chart extends continuously. -/
theorem chartCode_eq {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) (t : ℝ≥0)
    (hc : ContinuousOn (a.zipChart t) (closure half))
    (he : ∀ z ∈ H, a.zipChart t (pt z) = pt (a.unzip t z)) (z : K) :
    chartCode a t z = a.zipChart t z := by
  let R := recOf (t:ℝ≥0∞) (driver a)
  have htime : rtime R = (t:ℝ) := by
    dsimp [R]
    rw [driver_eq hW hW0,rtime_recOf_coe]
    simp
  have hEq : EqOn a.toDrive.realDriver (rdrv R) (Icc 0 (t:ℝ)) := by
    intro s hs
    have hs' : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h := Gm.rdrv_recOfDriver (q₀ := t) hW hW0 s.toNNReal
    rw [min_eq_left hs',Gm.recOfDriver_eq_recOf] at h
    rw [Real.coe_toNNReal _ hs.1] at h
    simpa [R,driver_eq hW hW0,Drive.realDriver] using h.symm
  have hwc := hW.comp continuous_real_toNNReal
  have hwzero : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  apply recordCode_eq R (a.zipChart t) hc _ z
  intro x hx
  rw [he x hx,recChart_eq]
  change pt (a.unzip t x) = pt (fwdMapInv (rdrv R) (rtime R) x)
  rw [htime]
  exact congrArg pt (LP.fwdMapInv_eq_of_eqOn_Icc hwc (continuous_rdrv R) hwzero (rdrv_zero R)
    t.coe_nonneg hEq hx)

end IGBlueprint.Lib.N42_1StageChartCode

#print axioms IGBlueprint.Lib.N42_1StageChartCode.measurable_chartCode
#print axioms IGBlueprint.Lib.N42_1StageChartCode.chartCode_eq
