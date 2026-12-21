import IGBlueprint.Lib.N42_1StageChartCode
import IGBlueprint.Lib.N42_1StageCurve
import IGBlueprint.Lib.N42_1WordReads
import IGBlueprint.Lib.N37_3Kill

/-! A retained finite stage has exactly the same chart, force labels
and directed initial segment as the original sample at its recorded stop. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1StoppedRecord

open RootData N42_1ChartRead InteractingSLE

/-- Closed regularity of the actually retained stage. -/
theorem continuous_stopped {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hη : Continuous a.η) (t : ℝ≥0) :
    Continuous (stopped a t).W ∧ (∀ s i, Continuous ((stopped a t).V s i)) ∧ Continuous (stopped a t).η := by
  refine ⟨hW.comp (continuous_const.min continuous_id),fun s i => (hV s i).comp
    (continuous_const.min continuous_id),hη.comp (continuous_const.min continuous_id)⟩

/-- The literal closed stage has the original driver through the stop. -/
theorem realDriver_eqOn (a : Stage) (t : ℝ≥0) :
    EqOn (stopped a t).toDrive.realDriver a.toDrive.realDriver (Icc 0 (t:ℝ)) := by
  intro r hr
  change a.W (min t r.toNNReal) = a.W r.toNNReal
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]

/-- The Borel chart of the stopped prefix reads the original selected
closed chart, including its terminal boundary values. -/
theorem chartCode_stopped_eq {a : Stage} (hW : Continuous a.W) (h0 : a.W 0=0) (t : ℝ≥0)
    (hc : ContinuousOn (a.zipChart t) (closure half))
    (he : ∀ z∈H, a.zipChart t (pt z)=pt (a.unzip t z)) (z : K) :
    N42_1StageChartCode.chartCode (stopped a t) t z = a.zipChart t z := by
  let b := stopped a t
  have hWb : Continuous b.W := hW.comp (continuous_const.min continuous_id)
  have h0b : b.W 0=0 := by simp [b,RootData.stopped,Drive.stopW,h0]
  have hWa := hW.comp continuous_real_toNNReal
  have hWb' := hWb.comp continuous_real_toNNReal
  have heq : EqOn (b.unzip t) (a.unzip t) H := by
    intro x hx
    exact LP.fwdMapInv_eq_of_eqOn_Icc hWb' hWa (by simpa [Drive.realDriver] using h0b)
      (by simpa [Drive.realDriver] using h0) t.coe_nonneg (realDriver_eqOn a t) hx
  have hbc : ∃ f : SphereMap, ContinuousOn f (closure half) ∧ ∀ x ∈ H, f (pt x) = pt (b.unzip t x) :=
    ⟨a.zipChart t,hc,fun x hx => (he x hx).trans (congrArg pt (heq hx)).symm⟩
  have hb : ContinuousOn (b.zipChart t) (closure half) ∧ ∀ x ∈ H, b.zipChart t (pt x) = pt (b.unzip t x) :=
    Classical.epsilon_spec hbc
  have hsame : EqOn (b.zipChart t) (a.zipChart t) (closure half) := by
    refine EqOn.of_subset_closure (s := half) ?_ hb.1 hc subset_closure le_rfl
    rintro _ ⟨x,hx,rfl⟩
    rw [hb.2 x hx,he x hx,heq hx]
  rw [N42_1StageChartCode.chartCode_eq hWb h0b t hb.1 hb.2]
  exact hsame z.2

/-- Rewording at the retained finite lifetime gives the original labels. -/
theorem reword_stopped_eq {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (w : Word) (t : ℝ≥0) : N42_1WordReads.rewordC (stopped a t) w t = a.reword w t := by
  have hw : Continuous (stopped a t).W := hW.comp (continuous_const.min continuous_id)
  have hv (s : Side) (i : ℕ) : Continuous ((stopped a t).V s i) := (hV s i).comp (continuous_const.min continuous_id)
  unfold N42_1WordReads.rewordC Stage.reword
  simp_rw [StageLaw.reg_eq hw,StageLaw.reg_eq (hv _ _)]
  simp [RootData.stopped,Drive.stopW,Drive.left,Drive.right]

/-- The Borel segment of the retained prefix equals the original segment. -/
theorem segment_stopped_eq {a : Stage} (hη : Continuous a.η) (t : ℝ≥0) :
    N42_1StageCurve.segment (stopped a t) t = a.segment t := by
  rw [N42_1StageCurve.segment_eq (RootData.stopped a t) t (show Continuous (RootData.stopped a t).η from
    hη.comp (continuous_const.min continuous_id))]
  unfold Stage.segment
  apply N1_2.ofFun_congr
  intro s hs
  change pt (a.η (min t ((t:ℝ)*s).toNNReal)) = pt (a.η ((t:ℝ)*s).toNNReal)
  rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hs.2))]

end IGBlueprint.Lib.N42_1StoppedRecord

#print axioms IGBlueprint.Lib.N42_1StoppedRecord.chartCode_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.reword_stopped_eq
#print axioms IGBlueprint.Lib.N42_1StoppedRecord.segment_stopped_eq
